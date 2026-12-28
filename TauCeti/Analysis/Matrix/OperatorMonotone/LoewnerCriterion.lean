/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.DaleckiiKrein
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Loewner's criterion for matrix monotonicity

For `f` differentiable on an open interval `I`, Loewner's criterion characterizes matrix
monotonicity of order `n` by a finite-dimensional positivity condition: `f` is matrix monotone of
order `n` on `I` if and only if, for every choice of `n` points `x i` of `I`, the Loewner matrix
`[dslope f (x i) (x j)]` of first divided differences is positive semidefinite
(`TauCeti.isMatrixMonotoneOn_iff_posSemidef_loewnerMatrix`). The points may repeat; where
`x i = x j` the entry is the derivative `deriv f (x i)`.

The two directions hold under weaker and different hypotheses on `I`:

* `TauCeti.IsMatrixMonotoneOn.posSemidef_loewnerMatrix`: on an open set `I`, matrix monotonicity
  of order `n` makes the Loewner matrix at any at most `n` points of `I` at which `f` is
  differentiable positive semidefinite.
* `TauCeti.isMatrixMonotoneOn_of_posSemidef_loewnerMatrix`: on an interval `I` of any kind, if `f`
  is differentiable at every point of `I` and its Loewner matrices at `n` points of `I` are
  positive semidefinite, then `f` is matrix monotone of order `n` on `I`.

At two interior points of differentiability,
`TauCeti.IsMatrixMonotoneOn.dslope_sq_le_deriv_mul_deriv`
bounds the squared divided difference by the product of the derivatives for orders at least two.

## The argument

Necessity: at the diagonal matrix `A = diag(x)` the Daleckii–Krein formula
(`Matrix.IsHermitian.hasDerivAt_cfc_diagonal_add_smul`) gives the derivative of
`t ↦ cfc f (A + t • J)` at `0` as `L ⊙ J`, where `L` is the Loewner matrix of `f` at `x`. For the
all-ones matrix `J`, which is positive semidefinite, `L ⊙ J = L`. For small `t > 0` the spectrum
of `A + t • J` stays in the open set `I`, so monotonicity makes the difference quotients
`t⁻¹ • (cfc f (A + t • J) - cfc f A)` positive semidefinite, and so is their limit `L`, as the
positive semidefinite cone is closed.

Sufficiency: for Hermitian `A ≤ B` with spectra in `I`, put `H = B - A`. Every point
`A + t • H = (1 - t) • A + t • B` of the segment has spectrum in the interval `I`. There the
Daleckii–Krein formula gives the derivative of `t ↦ cfc f (A + t • H)` as `U (L ⊙ Uᴴ H U) Uᴴ`, with
`L` the Loewner matrix at the eigenvalues of `A + t • H`. This is positive semidefinite by the
Schur product theorem (`Matrix.PosSemidef.hadamard`). A curve of Hermitian matrices with positive
semidefinite derivative increases in the Loewner order
(`Matrix.posSemidef_sub_of_hasDerivAt_of_entries`, through the mean value theorem for its
quadratic forms), which compares the values at `A` and `B`. Unlike the classical proof, this needs
neither the continuity of the derivative of `f` nor an integral along the segment.

## References

* R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 6.6.36 (1), p. 536, and its proof, p. 537.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.3.4, p. 126.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Theorem 5.1, p. 43.
-/

public section

open Filter Matrix Set Topology
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ}

/-- **Loewner's criterion, necessity.** If `f` is matrix monotone of order `n` on an open set `I`,
then its Loewner matrix at any at most `n` points of `I` at which `f` is differentiable is
positive semidefinite. -/
theorem IsMatrixMonotoneOn.posSemidef_loewnerMatrix {ι : Type*} [Fintype ι]
    (hf : IsMatrixMonotoneOn n f I) (hι : Fintype.card ι ≤ n) (hI : IsOpen I) {x : ι → ℝ}
    (hxI : ∀ i, x i ∈ I) (hfx : ∀ i, DifferentiableAt ℝ f (x i)) :
    (loewnerMatrix f x : Matrix ι ι ℂ).PosSemidef := by
  classical
  set A : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ x)
  -- `J` is the all-ones matrix, which is positive semidefinite.
  set J : Matrix ι ι ℂ := vecMulVec 1 (star 1)
  have hJ : J.PosSemidef := posSemidef_vecMulVec_self_star 1
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  have hAI : spectrum ℝ A ⊆ I := by
    rw [spectrum_real_diagonal_ofReal]
    rintro _ ⟨i, rfl⟩
    exact hxI i
  have hM (t : ℝ) : (A + t • J).IsHermitian := hA.add (hJ.1.smul (IsSelfAdjoint.all t))
  -- The eigenvalues of `A + t • J` depend continuously on `t`, so for `t` near `0` they stay in
  -- the open set `I`.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), spectrum ℝ (A + t • J) ⊆ I := by
    have hc : Continuous fun t : ℝ ↦
        (⟨A + t • J, hM t⟩ : {M : Matrix ι ι ℂ // M.IsHermitian}) :=
      (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _
    have h0 (k : ι) : (hM 0).eigenvalues k ∈ I :=
      hAI (by simpa using (hM 0).eigenvalues_mem_spectrum_real k)
    filter_upwards [eventually_all.2 fun k ↦ ((continuous_apply k).comp
      (continuous_eigenvalues.comp hc)).continuousAt.preimage_mem_nhds (hI.mem_nhds (h0 k))]
      with t ht
    rw [(hM t).spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨k, rfl⟩
    exact ht k
  -- By the Daleckii–Krein formula at `A`, the derivative of `t ↦ cfc f (A + t • J)` at `0` is
  -- `L ⊙ J = L`.
  have hD := hJ.1.hasDerivAt_cfc_diagonal_add_smul hfx
  have hLJ : loewnerMatrix f x ⊙ J = loewnerMatrix f x := by
    ext i j
    simp [J]
  rw [hLJ] at hD
  -- The difference quotients from the right are positive semidefinite, and so is their limit.
  open scoped Matrix.Norms.Elementwise in
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto hD.tendsto_slope_zero_right ?_
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  have hle : cfc f A ≤ cfc f (A + t • J) :=
    hf.cfc_le_cfc_of_card_le hι hAI ht
      (le_add_of_nonneg_right (smul_nonneg htpos.le hJ.nonneg))
  rw [zero_add, zero_smul, add_zero]
  exact (Matrix.le_iff.1 hle).smul (inv_nonneg.2 htpos.le)

/-- The two-point Loewner inequality at interior points of differentiability.
Only the two indicated derivatives are needed.
See R. Bhatia, *Matrix Analysis* (1997), proof of Theorem V.3.6, p. 127. -/
theorem IsMatrixMonotoneOn.dslope_sq_le_deriv_mul_deriv
    (hf : IsMatrixMonotoneOn n f I) (hn : 2 ≤ n) {x y : ℝ}
    (hx : x ∈ interior I) (hy : y ∈ interior I)
    (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f y) :
    dslope f x y ^ 2 ≤ deriv f x * deriv f y := by
  have hL := (hf.mono interior_subset).posSemidef_loewnerMatrix (x := ![x, y])
    (by simpa using hn) isOpen_interior
    (by simp [Fin.forall_fin_two, hx, hy]) (by simp [Fin.forall_fin_two, hfx, hfy])
  rw [Matrix.eta_fin_two (loewnerMatrix f ![x, y] : Matrix _ _ ℂ)] at hL
  simp only [loewnerMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    dslope_same, dslope_comm f y x] at hL
  exact ((Matrix.posSemidef_fin_two_ofReal_iff _ _ _).mp hL).2.2

/-- **Loewner's criterion, sufficiency.** Let `I` be an interval of any kind and `f` differentiable
at every point of `I`. If the Loewner matrix of `f` at every `n` points of `I` is positive
semidefinite, then `f` is matrix monotone of order `n` on `I`. -/
theorem isMatrixMonotoneOn_of_posSemidef_loewnerMatrix (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, DifferentiableAt ℝ f x)
    (hL : ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) →
      (loewnerMatrix f x : Matrix (Fin n) (Fin n) ℂ).PosSemidef) :
    IsMatrixMonotoneOn n f I := by
  rw [isMatrixMonotoneOn_iff]
  intro A B hA hB hAI hBI hAB
  set H := B - A with hH_def
  have hH : H.PosSemidef := Matrix.le_iff.1 hAB
  have hM (t : ℝ) : (A + t • H).IsHermitian := hA.add (hH.1.smul (IsSelfAdjoint.all t))
  -- The segment from `A` to `B` stays in the matrices with spectrum in `I`.
  have hMI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : spectrum ℝ (A + t • H) ⊆ I := by
    have h : A + t • H = (1 - t) • A + t • B := by
      rw [hH_def]
      module
    exact h ▸ hA.spectrum_one_sub_smul_add_smul_subset hB hI hAI hBI ht
  -- On the segment, `t ↦ cfc f (A + t • H)` has a positive semidefinite derivative: by the
  -- Daleckii–Krein formula it is `U (L ⊙ Uᴴ H U) Uᴴ`, and Schur products of positive
  -- semidefinite matrices are positive semidefinite.
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ D : Matrix (Fin n) (Fin n) ℂ, D.PosSemidef ∧
      HasDerivAt (fun s : ℝ ↦ cfc f (A + s • H)) D t := by
    set U := ((hM t).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    refine ⟨U * (loewnerMatrix f (hM t).eigenvalues ⊙ (star U * H * U)) * star U, ?_, ?_⟩
    · have hLt := hL _ fun i ↦ hMI ht ((hM t).eigenvalues_mem_spectrum_real i)
      simpa [star_eq_conjTranspose] using
        (hLt.hadamard (hH.conjTranspose_mul_mul_same U)).mul_mul_conjTranspose_same U
    · have h0 := (hM t).hasDerivAt_cfc_add_smul hH.1 fun x hx ↦ hf x (hMI ht hx)
      -- Shifting the parameter needs a norm on matrices; all of them induce the entrywise
      -- topology of the statement.
      open scoped Matrix.Norms.Elementwise in
      have h1 := HasDerivAt.comp_sub_const (f := fun s ↦ cfc f (A + t • H + s • H)) t t
        (by rwa [sub_self])
      open scoped Matrix.Norms.Elementwise in
      refine h1.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      simp only
      rw [add_assoc, ← add_smul, add_sub_cancel]
  choose! D hDpos hD using hderiv
  -- A curve of Hermitian matrices with positive semidefinite derivative increases.
  have hentries (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (a b : Fin n) :
      HasDerivAt (fun s ↦ cfc f (A + s • H) a b) (D t a b) t := by
    open scoped Matrix.Norms.Elementwise in
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (hD t ht) a) b
  have hcont : ContinuousOn (fun s : ℝ ↦ cfc f (A + s • H)) (Icc 0 1) := by
    open scoped Matrix.Norms.Elementwise in
    exact fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt
  have h := Matrix.posSemidef_sub_of_hasDerivAt_of_entries (convex_Icc 0 1)
    (fun t _ ↦ (cfc_predicate f (A + t • H)).isHermitian) hcont
    (fun t ht ↦ hentries t (interior_subset ht)) (fun t ht ↦ hDpos t (interior_subset ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  rw [zero_smul, add_zero, one_smul, hH_def, add_sub_cancel] at h
  exact Matrix.le_iff.2 h

/-- **Loewner's criterion.** Let `f` be differentiable on an open interval `I` (of any kind:
bounded, a half-line or `ℝ`). Then `f` is matrix monotone of order `n` on `I` if and only if its
Loewner matrix `[dslope f (x i) (x j)]` at every `n` points `x i` of `I` is positive
semidefinite. -/
theorem isMatrixMonotoneOn_iff_posSemidef_loewnerMatrix (hIo : IsOpen I) (hI : I.OrdConnected)
    (hf : DifferentiableOn ℝ f I) :
    IsMatrixMonotoneOn n f I ↔ ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) →
      (loewnerMatrix f x : Matrix (Fin n) (Fin n) ℂ).PosSemidef :=
  ⟨fun hmono _ hx ↦ hmono.posSemidef_loewnerMatrix (Fintype.card_fin n).le hIo hx
      fun i ↦ hf.differentiableAt (hIo.mem_nhds (hx i)),
    isMatrixMonotoneOn_of_posSemidef_loewnerMatrix hI
      fun _ hx ↦ hf.differentiableAt (hIo.mem_nhds hx)⟩

end TauCeti
