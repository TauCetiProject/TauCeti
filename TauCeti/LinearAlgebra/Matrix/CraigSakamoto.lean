/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Separation.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# The Craig–Sakamoto–Matusita determinant identity

For real symmetric matrices `A` and `B`, the determinant identity

`det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)`

holds for all `(s, t)` in a neighbourhood of `(0, 0)` if and only if `A * B = 0` — in which case
it holds for all `s` and `t`. More generally, this holds for Hermitian matrices over any
star-ordered commutative domain `R` whenever the identity holds on `U × V` for infinite parameter
sets `U, V ⊆ R`, and in particular on a neighbourhood of `(0, 0)` in any `T1` topology where `0` is
not isolated (including real symmetric matrices over `ℝ`, rational symmetric matrices over `ℚ`, and
complex Hermitian matrices over `ℂ` under `ComplexOrder`).

The reverse direction is purely algebraic and holds over any commutative ring without symmetry:
`(1 - s • A) * (1 - t • B) = 1 - s • A - t • B + (s * t) • (A * B) = 1 - s • A - t • B`.
For the forward direction, vanishing of the bivariate determinant difference on `U × V` forces the
polynomial identity `det ((1 - Y • B) - X • A) = det (1 - Y • B) * det (1 - X • A)` in `R[Y][X]`.
Passing to the formal power series ring `R⟦Y⟧`, the matrix `1 - Y • B` has unit determinant and
inverse `S = (1 - Y • B)⁻¹ = 1 + Y • B + Y² • B² + Y³ • (B³ * S)`, giving
`(S * A).charpolyRev = A.charpolyRev`. By Newton's identities
(`Matrix.trace_pow_eq_of_charpolyRev_eq`), `tr ((S * A) ^ 2) = tr (A ^ 2)` in `R⟦Y⟧`, and
extracting the `Y²` coefficient yields the trace identity
`2 * tr (A² * B²) + tr ((A * B)²) = 0`. For `G = A * B` (with `Gᴴ = B * A` by Hermitian symmetry),
twice this trace equals `2 * tr (G * Gᴴ) + tr ((G + Gᴴ) * (G + Gᴴ)ᴴ)`, a sum of nonnegative traces
of positive-semidefinite matrices, forcing `tr (G * Gᴴ) = 0` and hence `G = 0`.

## Main results

* `Matrix.det_one_sub_smul_sub_smul_of_mul_eq_zero`: over any commutative ring, `A * B = 0`
  implies `det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)` for all `s`, `t`.
* `Matrix.two_mul_trace_sq_mul_sq_add_trace_sq_eq_zero_iff`: for Hermitian matrices `A`, `B` over
  a commutative star-ordered ring with a proper star,
  `2 * tr (A² * B²) + tr ((A * B)²) = 0 ↔ A * B = 0`.
* `Matrix.forall_mem_det_eq_mul_det_iff_mul_eq_zero`: the Craig–Sakamoto–Matusita theorem on
  infinite parameter sets `U, V ⊆ R` over a star-ordered commutative domain `R`.
* `Matrix.eventually_det_eq_mul_det_iff_mul_eq_zero`: the local Craig–Sakamoto–Matusita theorem on
  a neighbourhood of `(0, 0)`.

## References

* J. Ogawa and I. Olkin, *A tale of two countries: the Craig–Sakamoto–Matusita theorem*,
  J. Statist. Plann. Inference 138 (2008), 3419–3428.
-/

public section

open Filter Matrix Polynomial Topology

namespace Matrix

/-- Expanding `tr (((1 + t • B + t² • B² + t³ • U) * A) ^ 2)` through order `t²` over any
commutative semiring. -/
private theorem trace_sq_neumann_expand {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B U : Matrix ι ι R) (t : R) :
    ∃ r : R,
      (((1 + t • B + t ^ 2 • B ^ 2 + t ^ 3 • U) * A) ^ 2).trace =
        (A ^ 2).trace + t * (2 * (A ^ 2 * B).trace) +
          t ^ 2 * (2 * (A ^ 2 * B ^ 2).trace + ((A * B) ^ 2).trace) +
          t ^ 3 * r := by
  have h1 : (A * (B * A)).trace = (A ^ 2 * B).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (A * B) A, ← Matrix.mul_assoc, sq]
  have h2 : ((B * A) * A).trace = (A ^ 2 * B).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm B (A * A), sq]
  have h3 : (A * (B ^ 2 * A)).trace = (A ^ 2 * B ^ 2).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm (A * B ^ 2) A, ← Matrix.mul_assoc, ← sq]
  have h4 : ((B ^ 2 * A) * A).trace = (A ^ 2 * B ^ 2).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm (B ^ 2) (A * A), ← sq]
  have h5 : ((B * A) * (B * A)).trace = ((A * B) ^ 2).trace := by
    rw [show (B * A) * (B * A) = B * (A * B * A) by simp [Matrix.mul_assoc],
      trace_mul_comm B (A * B * A), sq]
    simp only [Matrix.mul_assoc]
  have hAA : (A * A).trace = (A ^ 2).trace := by rw [← sq]
  refine ⟨(A * (U * A)).trace + (U * A * A).trace +
      (B * A * (B ^ 2 * A)).trace + (B ^ 2 * A * (B * A)).trace +
      t * ((B * A * (U * A)).trace + (U * A * (B * A)).trace + (B ^ 2 * A * (B ^ 2 * A)).trace) +
      t ^ 2 * ((B ^ 2 * A * (U * A)).trace + (U * A * (B ^ 2 * A)).trace) +
      t ^ 3 * (U * A * (U * A)).trace, ?_⟩
  conv_lhs => rw [sq]
  simp only [add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul,
    smul_eq_mul, h1, h2, h3, h4, h5, hAA]
  ring

section CommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Over any commutative ring, if `A * B = 0`, then
`det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)` for all `s` and `t`. -/
theorem det_one_sub_smul_sub_smul_of_mul_eq_zero {A B : Matrix ι ι R} (hAB : A * B = 0)
    (s t : R) :
    (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det := by
  rw [← det_mul]
  congr 1
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hAB,
    smul_zero, sub_zero]

/-- Mapping the bivariate determinant identity
`det ((1 - Y • B) - X • A) = det (1 - Y • B) * det (1 - X • A)` from `R[Y][X]` to `R⟦Y⟧[X]` shows
that `det (1 - Y • B)` is a unit in `R⟦Y⟧` and `((1 - Y • B)⁻¹ * A).charpolyRev = A.charpolyRev`. -/
private theorem charpolyRev_inv_one_sub_X_smul_mul_eq {A B : Matrix ι ι R}
    (h : ((1 - (Polynomial.X : R[X]) • B.map C).map C -
        (Polynomial.X : R[X][X]) • (A.map C).map C).det =
      C B.charpolyRev * (A.map C).charpolyRev) :
    let A' : Matrix ι ι (PowerSeries R) := A.map PowerSeries.C
    let M : Matrix ι ι (PowerSeries R) := 1 - (PowerSeries.X : PowerSeries R) • B.map PowerSeries.C
    IsUnit M.det ∧ (M⁻¹ * A').charpolyRev = A'.charpolyRev := by
  intro A' M
  let ιPS : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have hMdet : ιPS B.charpolyRev = M.det := by
    rw [Matrix.charpolyRev, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [M, ιPS, hij] <;> ring
  have hmap : (M.map C - (Polynomial.X : (PowerSeries R)[X]) • A'.map C).det =
      C M.det * A'.charpolyRev := by
    have h1 := congrArg (Polynomial.mapRingHom ιPS) h
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_mul] at h1
    have hLHS : ((1 - (Polynomial.X : R[X]) • B.map C).map C -
          (Polynomial.X : R[X][X]) • (A.map C).map C).map (Polynomial.mapRingHom ιPS) =
        M.map C - (Polynomial.X : (PowerSeries R)[X]) • A'.map C := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [M, A', ιPS, hij] <;> ring
    have hArev : (Polynomial.mapRingHom ιPS) (A.map C).charpolyRev = A'.charpolyRev := by
      change ((A.map C).charpolyRev).map ιPS = A'.charpolyRev
      rw [← charpolyRev_map]
      congr 1
      exact Matrix.ext fun i j ↦ by simp [A', ιPS]
    rw [hLHS, hArev] at h1
    simpa [hMdet] using h1
  have hu : IsUnit M.det := by
    rw [← hMdet, PowerSeries.isUnit_iff_constantCoeff]
    simp [ιPS]
  refine ⟨hu, ?_⟩
  have hmul : M.map C * (1 - (Polynomial.X : (PowerSeries R)[X]) • (M⁻¹ * A').map C) =
      M.map C - (Polynomial.X : (PowerSeries R)[X]) • A'.map C := by
    rw [mul_sub, mul_one, mul_smul_comm, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv M hu, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, show (M.map C).det = C M.det from (RingHom.map_det C M).symm, hmap] at hdet
  exact (hu.map C).mul_left_cancel hdet

/-- Passing from the bivariate polynomial determinant identity
`det ((1 - Y • B) - X • A) = det (1 - Y • B) * det (1 - X • A)` in `R[Y][X]` to the formal power
series ring `R⟦Y⟧` yields `2 * tr (A² * B²) + tr ((A * B)²) = 0` over any commutative ring. -/
private theorem two_mul_trace_sq_mul_sq_add_trace_sq_eq_zero_of_det_poly_eq {A B : Matrix ι ι R}
    (h : ((1 - (Polynomial.X : R[X]) • B.map C).map C -
        (Polynomial.X : R[X][X]) • (A.map C).map C).det =
      C B.charpolyRev * (A.map C).charpolyRev) :
    2 * (A ^ 2 * B ^ 2).trace + ((A * B) ^ 2).trace = 0 := by
  set A' : Matrix ι ι (PowerSeries R) := A.map PowerSeries.C
  set B' : Matrix ι ι (PowerSeries R) := B.map PowerSeries.C
  set T : PowerSeries R := PowerSeries.X
  set M : Matrix ι ι (PowerSeries R) := 1 - T • B'
  obtain ⟨hu, hrev⟩ := charpolyRev_inv_one_sub_X_smul_mul_eq h
  have htr : ((M⁻¹ * A') ^ 2).trace = (A' ^ 2).trace :=
    trace_pow_eq_of_charpolyRev_eq hrev two_pos
  have hS : M⁻¹ = 1 + T • B' + T ^ 2 • B' ^ 2 + T ^ 3 • (B' ^ 3 * M⁻¹) := by
    have hgeom : (1 + T • B' + T ^ 2 • B' ^ 2) * M = 1 - T ^ 3 • B' ^ 3 := by
      simp [M, add_mul, mul_sub, smul_smul, pow_succ, mul_assoc]
      abel
    have h' := congrArg (· * M⁻¹) hgeom
    rw [Matrix.mul_assoc, mul_nonsing_inv M hu, Matrix.mul_one, sub_mul, one_mul,
      smul_mul_assoc, eq_sub_iff_add_eq] at h'
    exact h'.symm
  obtain ⟨r, hr⟩ := trace_sq_neumann_expand A' B' (B' ^ 3 * M⁻¹) T
  rw [← hS, htr] at hr
  have hzero : T * (2 * (A' ^ 2 * B').trace) +
      T ^ 2 * (2 * (A' ^ 2 * B' ^ 2).trace + ((A' * B') ^ 2).trace) + T ^ 3 * r = 0 := by
    linear_combination -hr
  have htr1 : 2 * (A' ^ 2 * B').trace = PowerSeries.C (2 * (A ^ 2 * B).trace) := by
    simp [A', B', ← Matrix.map_pow, ← Matrix.map_mul, ← AddMonoidHom.map_trace, map_ofNat]
  have htr2 : 2 * (A' ^ 2 * B' ^ 2).trace + ((A' * B') ^ 2).trace =
      PowerSeries.C (2 * (A ^ 2 * B ^ 2).trace + ((A * B) ^ 2).trace) := by
    simp [A', B', ← Matrix.map_pow, ← Matrix.map_mul, ← AddMonoidHom.map_trace, map_ofNat]
  rw [htr1, htr2] at hzero
  have hc2 := congrArg (PowerSeries.coeff 2) hzero
  simpa [T, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul'] using hc2

/-- Over a commutative domain, if `det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)`
for all `s ∈ U` and `t ∈ V` with `U` and `V` infinite, then the corresponding bivariate polynomial
identity holds in `R[Y][X]`. -/
private theorem det_poly_eq_of_infinite [IsDomain R] {A B : Matrix ι ι R} {U V : Set R}
    (hU : U.Infinite) (hV : V.Infinite)
    (hdet : ∀ s ∈ U, ∀ t ∈ V, (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det) :
    ((1 - (Polynomial.X : R[X]) • B.map C).map C -
        (Polynomial.X : R[X][X]) • (A.map C).map C).det =
      C B.charpolyRev * (A.map C).charpolyRev := by
  set P : R[X][X] := ((1 - (Polynomial.X : R[X]) • B.map C).map C -
    (Polynomial.X : R[X][X]) • (A.map C).map C).det
  set Q : R[X][X] := C B.charpolyRev * (A.map C).charpolyRev
  have hmap_eq (t : R) (ht : t ∈ V) : P.map (evalRingHom t) = Q.map (evalRingHom t) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hU.mono fun s hs ↦ ?_)
    have hP : (P.map (evalRingHom t)).eval s = (1 - s • A - t • B).det := by
      let ψ : R[X][X] →+* R := (evalRingHom s).comp (Polynomial.mapRingHom (evalRingHom t))
      change ψ P = (1 - s • A - t • B).det
      rw [RingHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j <;> simp [ψ, hij] <;> ring
    have hQ : (Q.map (evalRingHom t)).eval s = (1 - s • A).det * (1 - t • B).det := by
      have hA : ((A.map C).charpolyRev).map (evalRingHom t) = A.charpolyRev := by
        rw [← charpolyRev_map]
        congr 1; ext i j; simp
      simp only [Q, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom, hA, eval_mul, eval_C,
        eval_charpolyRev_eq_det_one_sub_smul, mul_comm]
    exact hP.trans ((hdet s hs t ht).trans hQ.symm)
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦
    Polynomial.eq_of_infinite_eval_eq _ _ (hV.mono fun t ht ↦ ?_)
  have hk := congrArg (fun p : R[X] ↦ p.coeff k) (hmap_eq t ht)
  simpa only [Set.mem_ofPred_eq, Polynomial.coeff_map, coe_evalRingHom] using hk

end CommRing

section StarOrderedRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R] [StarRing R]
  [StarOrderedRing R]

/-- For Hermitian matrices `A` and `B` over a commutative star-ordered ring with a proper star
(in particular real symmetric matrices over `ℝ` or complex Hermitian matrices over `ℂ` under
`ComplexOrder`), `2 * tr (A² * B²) + tr ((A * B)²) = 0` if and only if `A * B = 0`. -/
theorem two_mul_trace_sq_mul_sq_add_trace_sq_eq_zero_iff [IsProperStar R] {A B : Matrix ι ι R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    2 * (A ^ 2 * B ^ 2).trace + ((A * B) ^ 2).trace = 0 ↔ A * B = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hAB ↦ ?_⟩
  · set G : Matrix ι ι R := A * B
    have hGH : Gᴴ = B * A := by simp [G, conjTranspose_mul, hA.eq, hB.eq]
    have h1 : (A ^ 2 * B ^ 2).trace = (G * Gᴴ).trace := by
      calc (A ^ 2 * B ^ 2).trace = (A * (A * B * B)).trace := by simp [sq, Matrix.mul_assoc]
        _ = (A * B * B * A).trace := trace_mul_comm _ _
        _ = (G * Gᴴ).trace := by simp [G, hGH, Matrix.mul_assoc]
    have h2 : ((A * B) ^ 2).trace = (G * G).trace := by rw [sq]
    have hGH2 : (Gᴴ * Gᴴ).trace = (G * G).trace := by
      calc (Gᴴ * Gᴴ).trace = (B * (A * B * A)).trace := by simp [hGH, Matrix.mul_assoc]
        _ = (G * G).trace := by rw [trace_mul_comm]; simp [G, Matrix.mul_assoc]
    have hdecomp : 2 * (2 * (G * Gᴴ).trace + (G * G).trace) =
        (G * Gᴴ).trace + ((G * Gᴴ).trace + ((G + Gᴴ) * (G + Gᴴ)ᴴ).trace) := by
      have hexp : ((G + Gᴴ) * (G + Gᴴ)ᴴ).trace =
          (G * Gᴴ).trace + (G * G).trace + (Gᴴ * Gᴴ).trace + (Gᴴ * G).trace := by
        simp only [conjTranspose_add, conjTranspose_conjTranspose, mul_add, add_mul, trace_add]
        abel
      rw [hexp, hGH2, trace_mul_comm Gᴴ G]
      ring
    have hnn1 : 0 ≤ (G * Gᴴ).trace := (posSemidef_self_mul_conjTranspose G).trace_nonneg
    have hnn2 : 0 ≤ ((G + Gᴴ) * (G + Gᴴ)ᴴ).trace :=
      (posSemidef_self_mul_conjTranspose (G + Gᴴ)).trace_nonneg
    have hsum : (G * Gᴴ).trace + ((G * Gᴴ).trace + ((G + Gᴴ) * (G + Gᴴ)ᴴ).trace) = 0 := by
      rw [← hdecomp, ← h1, ← h2, h0, mul_zero]
    have hGGH : (G * Gᴴ).trace = 0 :=
      ((add_eq_zero_iff_of_nonneg_left hnn1 (add_nonneg hnn1 hnn2)).mp hsum).left
    exact trace_mul_conjTranspose_self_eq_zero_iff.mp hGGH
  · rw [sq, sq, show A * A * (B * B) = A * (A * B) * B by simp [Matrix.mul_assoc], hAB]
    simp

/-- **The Craig–Sakamoto–Matusita theorem on infinite parameter sets.** For Hermitian matrices `A`
and `B` over a star-ordered commutative domain `R`, if `U` and `V` are infinite subsets of `R`,
then `det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)` holds for all `s ∈ U` and
`t ∈ V` if and only if `A * B = 0`. -/
theorem forall_mem_det_eq_mul_det_iff_mul_eq_zero [IsDomain R] {A B : Matrix ι ι R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {U V : Set R} (hU : U.Infinite) (hV : V.Infinite) :
    (∀ s ∈ U, ∀ t ∈ V, (1 - s • A - t • B).det = (1 - s • A).det * (1 - t • B).det) ↔
      A * B = 0 :=
  ⟨fun hdet ↦ (two_mul_trace_sq_mul_sq_add_trace_sq_eq_zero_iff hA hB).mp
      (two_mul_trace_sq_mul_sq_add_trace_sq_eq_zero_of_det_poly_eq
        (det_poly_eq_of_infinite hU hV hdet)),
    fun hAB s _ t _ ↦ det_one_sub_smul_sub_smul_of_mul_eq_zero hAB s t⟩

/-- **The Craig–Sakamoto–Matusita theorem.** For Hermitian matrices `A` and `B` over a star-ordered
commutative domain `R` with a `T1` topology in which `0` is not isolated (in particular real
symmetric matrices over `ℝ`, or complex Hermitian matrices over `ℂ` under `ComplexOrder`), the
determinant identity `det (1 - s • A - t • B) = det (1 - s • A) * det (1 - t • B)` holds on a
neighbourhood of `(0, 0)` if and only if `A * B = 0`. -/
theorem eventually_det_eq_mul_det_iff_mul_eq_zero [IsDomain R] [TopologicalSpace R] [T1Space R]
    [(𝓝[≠] (0 : R)).NeBot] {A B : Matrix ι ι R} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∀ᶠ st : R × R in 𝓝 (0, 0),
        (1 - st.1 • A - st.2 • B).det = (1 - st.1 • A).det * (1 - st.2 • B).det) ↔
      A * B = 0 := by
  refine ⟨fun hdet ↦ ?_, fun hAB ↦ Eventually.of_forall fun st ↦
    det_one_sub_smul_sub_smul_of_mul_eq_zero hAB st.1 st.2⟩
  rw [nhds_prod_eq] at hdet
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp hdet
  exact (forall_mem_det_eq_mul_det_iff_mul_eq_zero hA hB (infinite_of_mem_nhds (0 : R) hU)
    (infinite_of_mem_nhds (0 : R) hV)).mp fun s hs t ht ↦ hUV hs ht

end StarOrderedRing

end Matrix
