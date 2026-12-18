/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.HermiteInterpolation
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# The primary matrix function

A function on the spectrum of a square matrix `A` is given by a *jet* `jet : K → ℕ → K`, where
`jet μ j` stands for the value `f⁽ʲ⁾(μ)` of the `j`-th derivative of a scalar function `f` at
`μ`. A polynomial `r` is a *Hermite interpolant* of the jet on the spectrum of `A`
(`TauCeti.IsHermiteInterpolant`) when `r⁽ʲ⁾(μ) = jet μ j` at every eigenvalue `μ` and every `j`
below the index `TauCeti.jordanIndex A μ`, the multiplicity of `μ` in the minimal polynomial.
The *primary matrix function* `TauCeti.primaryFunction A jet` is `r(A)` for such an interpolant.

Over a field of characteristic zero an interpolant always exists, by Hermite interpolation
(`TauCeti.exists_isHermiteInterpolant`). Over an algebraically closed field of characteristic
zero, `p(A) = q(A)` holds exactly when `p` and `q` have the same derivatives below the index at
every eigenvalue (`TauCeti.aeval_eq_aeval_iff_eval_iterate_derivative_eq`). Hence every
interpolant gives the same matrix, and the primary function depends on the jet only through its
values below the index on the spectrum.

The primary function is a polynomial in `A`, so it commutes with everything that commutes with
`A`, and it is transported along algebra isomorphisms of matrix algebras, such as similarity and
reindexing, and along transposition. Over an algebraically closed field of characteristic zero,
its spectrum is the image of the spectrum of `A` under `μ ↦ jet μ 0`.

## Main definitions

* `TauCeti.IsHermiteInterpolant A jet r`: `r` interpolates `jet` on the spectrum of `A`, up to
  the index.
* `TauCeti.primaryFunction A jet`: the primary matrix function, `r(A)` for an interpolant `r`.

## Main results

* `TauCeti.exists_isHermiteInterpolant`: over a field of characteristic zero, every jet has an
  interpolant.
* `TauCeti.commute_primaryFunction`, `TauCeti.primaryFunction_conj`,
  `TauCeti.primaryFunction_transpose`: commutation, similarity and transposition.
* `TauCeti.primaryFunction_diagonal`: the primary function of a diagonal matrix, over any field,
  and `TauCeti.primaryFunction_sub_eq_conj_diagonal`: the difference of two primary functions of a
  diagonalizable matrix `Z diag(d) Z⁻¹` is `Z diag(f(d i) - g(d i)) Z⁻¹`.

Over an algebraically closed field of characteristic zero:

* `TauCeti.primaryFunction_eq_aeval`: every interpolant `r` gives `primaryFunction A jet = r(A)`,
  and `TauCeti.aeval_eq_primaryFunction_iff` is the converse.
* `TauCeti.primaryFunction_eq_iff`: two jets give the same primary function exactly when they
  agree at every eigenvalue below the index.
* `TauCeti.spectrum_primaryFunction`: spectral mapping.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Def. 1.4 and
  Remark 1.5, pp. 5–6; Thm. 1.13, pp. 10–11; Thm. 1.14, p. 11.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R K n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section CommRing

variable [CommRing R]

/-- The polynomial `r` is a *Hermite interpolant* of the jet `jet` on the spectrum of `A`: at every
eigenvalue `μ` of `A`, its derivatives of order below the index `jordanIndex A μ` are the values
`jet μ j`. -/
def IsHermiteInterpolant (A : Matrix n n R) (jet : R → ℕ → R) (r : R[X]) : Prop :=
  ∀ μ ∈ spectrum R A, ∀ j < jordanIndex A μ, (derivative^[j] r).eval μ = jet μ j

/-- Unfolds `TauCeti.IsHermiteInterpolant`. -/
theorem isHermiteInterpolant_iff {A : Matrix n n R} {jet : R → ℕ → R} {r : R[X]} :
    IsHermiteInterpolant A jet r ↔
      ∀ μ ∈ spectrum R A, ∀ j < jordanIndex A μ, (derivative^[j] r).eval μ = jet μ j :=
  Iff.rfl

/-- The derivatives of a Hermite interpolant below the index at an eigenvalue are given by the
jet. -/
theorem IsHermiteInterpolant.eval_iterate_derivative {A : Matrix n n R} {jet : R → ℕ → R}
    {r : R[X]} (hr : IsHermiteInterpolant A jet r) {μ : R} (hμ : μ ∈ spectrum R A) {j : ℕ}
    (hj : j < jordanIndex A μ) : (derivative^[j] r).eval μ = jet μ j :=
  hr μ hμ j hj

/-- The *primary matrix function* `f(A)` of the jet `jet`, where `jet μ j` stands for the `j`-th
derivative `f⁽ʲ⁾(μ)`: the value `r(A)` of a Hermite interpolant `r` of the jet on the spectrum of
`A`. Over a field of characteristic zero an interpolant exists
(`TauCeti.exists_isHermiteInterpolant`), so the fallback value `0` is never used there, and over
an algebraically closed such field every interpolant gives the same matrix
(`TauCeti.primaryFunction_eq_aeval`). -/
noncomputable def primaryFunction (A : Matrix n n R) (jet : R → ℕ → R) : Matrix n n R :=
  open Classical in
  if h : ∃ r, IsHermiteInterpolant A jet r then aeval A h.choose else 0

/-- If `A` and `B` have the same Hermite interpolants for `jet`, their primary functions are the
values at `A` and `B` of one polynomial. -/
private theorem exists_primaryFunction_eq_aeval_and_eq_aeval {A : Matrix n n R}
    {B : Matrix m m R} {jet : R → ℕ → R}
    (h : ∀ r, IsHermiteInterpolant A jet r ↔ IsHermiteInterpolant B jet r) :
    ∃ r : R[X], primaryFunction A jet = aeval A r ∧ primaryFunction B jet = aeval B r := by
  have key : ∀ (P Q : R[X] → Prop), P = Q → ∀ (hP : ∃ r, P r) (hQ : ∃ r, Q r),
      hP.choose = hQ.choose := by
    rintro P Q rfl _ _
    rfl
  have hPQ := funext fun r ↦ propext (h r)
  by_cases hA : ∃ r, IsHermiteInterpolant A jet r
  · have hB : ∃ r, IsHermiteInterpolant B jet r := hPQ ▸ hA
    refine ⟨hA.choose, dite_eq_left hA, ?_⟩
    rw [primaryFunction, dite_eq_left hB, key _ _ hPQ hA hB]
  · have hB : ¬∃ r, IsHermiteInterpolant B jet r := hPQ ▸ hA
    exact ⟨0, by rw [primaryFunction, dite_eq_right hA, map_zero],
      by rw [primaryFunction, dite_eq_right hB, map_zero]⟩

/-- **Commutation.** Every matrix commuting with `A` commutes with the primary function of `A`,
which is a polynomial in `A`. -/
theorem commute_primaryFunction {A X : Matrix n n R} (h : Commute X A) (jet : R → ℕ → R) :
    Commute X (primaryFunction A jet) := by
  rw [primaryFunction]
  split_ifs
  · exact Algebra.commute_of_mem_adjoin_singleton_of_commute
      (aeval_mem_adjoin_singleton R _) h
  · exact Commute.zero_right X

/-- The primary function of `A` commutes with `A`. -/
theorem commute_primaryFunction_self (A : Matrix n n R) (jet : R → ℕ → R) :
    Commute A (primaryFunction A jet) :=
  commute_primaryFunction (Commute.refl A) jet

end CommRing

section Field

variable [Field K]

/-- A Hermite interpolant on the spectrum of `A` is one on the spectrum of every `B` whose minimal
polynomial divides that of `A`. -/
theorem IsHermiteInterpolant.of_minpoly_dvd {A : Matrix n n K} {B : Matrix m m K}
    {jet : K → ℕ → K} {r : K[X]} (hr : IsHermiteInterpolant A jet r)
    (h : minpoly K B ∣ minpoly K A) : IsHermiteInterpolant B jet r := fun μ hμ j hj ↦ by
  have hle := jordanIndex_le_of_minpoly_dvd h μ
  exact hr μ ((jordanIndex_pos_iff A μ).1 (((jordanIndex_pos_iff B μ).2 hμ).trans_le hle)) j
    (hj.trans_le hle)

/-- Matrices with the same minimal polynomial have the same Hermite interpolants. -/
theorem isHermiteInterpolant_congr_minpoly {A : Matrix n n K} {B : Matrix m m K}
    (h : minpoly K A = minpoly K B) (jet : K → ℕ → K) (r : K[X]) :
    IsHermiteInterpolant A jet r ↔ IsHermiteInterpolant B jet r :=
  ⟨fun hr ↦ hr.of_minpoly_dvd (dvd_of_eq h.symm), fun hr ↦ hr.of_minpoly_dvd (dvd_of_eq h)⟩

/-- The primary function is transported along algebra isomorphisms between matrix algebras. -/
theorem primaryFunction_algEquiv (e : Matrix n n K ≃ₐ[K] Matrix m m K) (A : Matrix n n K)
    (jet : K → ℕ → K) : primaryFunction (e A) jet = e (primaryFunction A jet) := by
  obtain ⟨r, h₁, h₂⟩ := exists_primaryFunction_eq_aeval_and_eq_aeval
    (isHermiteInterpolant_congr_minpoly (minpoly.algEquiv_eq e A) jet)
  rw [h₁, h₂, aeval_algEquiv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

/-- **Similarity.** `f(Z A Z⁻¹) = Z f(A) Z⁻¹` for invertible `Z`. -/
theorem primaryFunction_conj (A : Matrix n n K) (jet : K → ℕ → K) {Z : Matrix n n K}
    (hZ : IsUnit Z) : primaryFunction (Z * A * Z⁻¹) jet = Z * primaryFunction A jet * Z⁻¹ := by
  obtain ⟨u, rfl⟩ := hZ
  have h (X : Matrix n n K) : MulSemiringAction.toAlgEquiv K (Matrix n n K)
      (ConjAct.toConjAct u) X = u * X * (u : Matrix n n K)⁻¹ := by
    rw [MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
      coe_units_inv]
  rw [← h, primaryFunction_algEquiv, h]

/-- **Reindexing.** The primary function commutes with reindexing rows and columns along one
equivalence. -/
theorem primaryFunction_reindex (e : n ≃ m) (A : Matrix n n K) (jet : K → ℕ → K) :
    primaryFunction (reindex e e A) jet = reindex e e (primaryFunction A jet) :=
  primaryFunction_algEquiv (reindexAlgEquiv K K e) A jet

/-- **Transposition.** `f(Aᵀ) = f(A)ᵀ`. -/
theorem primaryFunction_transpose (A : Matrix n n K) (jet : K → ℕ → K) :
    primaryFunction Aᵀ jet = (primaryFunction A jet)ᵀ := by
  obtain ⟨r, h₁, h₂⟩ := exists_primaryFunction_eq_aeval_and_eq_aeval
    (isHermiteInterpolant_congr_minpoly (minpoly_transpose A) jet)
  rw [h₁, h₂, aeval_transpose]

/-- **Existence of Hermite interpolants.** Over a field of characteristic zero, every jet has a
Hermite interpolant on the spectrum of `A`. -/
theorem exists_isHermiteInterpolant [CharZero K] (A : Matrix n n K) (jet : K → ℕ → K) :
    ∃ r, IsHermiteInterpolant A jet r := by
  classical
  let s := (minpoly K A).roots.toFinset
  obtain ⟨f, hf⟩ := (ordinaryHermiteJet_bijective_iff_of_charZero.2
    fun (i j : s) hij _ _ h ↦ hij (Subtype.ext h)).2 fun μ (j : Fin (jordanIndex A μ)) ↦ jet μ j
  refine ⟨f, fun μ hμ j hj ↦ ?_⟩
  have hμs : μ ∈ s := by
    have hm := minpoly.ne_zero (Matrix.isIntegral A)
    rw [Multiset.mem_toFinset, mem_roots hm, ← rootMultiplicity_pos hm, ← jordanIndex_def]
    exact (jordanIndex_pos_iff A μ).2 hμ
  rw [← ordinaryHermiteJet_apply Subtype.val (fun μ : s ↦ jordanIndex A μ) f ⟨μ, hμs⟩ ⟨j, hj⟩, hf]

/-- **Diagonal matrices.** Over any field, the primary function of a diagonal matrix applies the
value `jet μ 0` of the jet to each diagonal entry `μ`. -/
@[simp]
theorem primaryFunction_diagonal (d : n → K) (jet : K → ℕ → K) :
    primaryFunction (diagonal d) jet = diagonal fun i ↦ jet (d i) 0 := by
  classical
  have hd (i : n) : d i ∈ spectrum K (diagonal d) := by simp
  -- All indices are at most one, so the Lagrange interpolant of the values is a Hermite one.
  have h : ∃ r, IsHermiteInterpolant (diagonal d) jet r := by
    refine ⟨Lagrange.interpolate (Finset.univ.image d) id fun μ ↦ jet μ 0, fun μ hμ j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.1 (hj.trans_le (jordanIndex_diagonal_le_one d μ))
    exact Lagrange.eval_interpolate_at_node (v := id) _ (Set.injOn_id _) (by simpa using hμ)
  rw [primaryFunction, dite_eq_left h, aeval_diagonal]
  exact congrArg diagonal <| funext fun i ↦
    h.choose_spec (d i) (hd i) 0 ((jordanIndex_pos_iff _ _).2 (hd i))

/-- The difference of two primary functions of `A = Z diag(d) Z⁻¹` is `Z D Z⁻¹`, where `D` is the
diagonal matrix of the differences of the two functions at the `d i`. -/
theorem primaryFunction_sub_eq_conj_diagonal {A Z : Matrix n n K} {d : n → K} (hZ : IsUnit Z)
    (hA : A = Z * diagonal d * Z⁻¹) (jet jet' : K → ℕ → K) :
    primaryFunction A jet - primaryFunction A jet' =
      Z * diagonal (fun i ↦ jet (d i) 0 - jet' (d i) 0) * Z⁻¹ := by
  rw [hA, primaryFunction_conj _ _ hZ, primaryFunction_conj _ _ hZ, primaryFunction_diagonal,
    primaryFunction_diagonal, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

section IsAlgClosed

variable [IsAlgClosed K] [CharZero K]

/-- **Independence of the interpolant.** Every Hermite interpolant `r` of the jet on the spectrum
of `A` gives the primary function: `primaryFunction A jet = r(A)`. -/
theorem primaryFunction_eq_aeval {A : Matrix n n K} {jet : K → ℕ → K} {r : K[X]}
    (hr : IsHermiteInterpolant A jet r) : primaryFunction A jet = aeval A r := by
  have h : ∃ r, IsHermiteInterpolant A jet r := ⟨r, hr⟩
  rw [primaryFunction, dite_eq_left h, aeval_eq_aeval_iff_eval_iterate_derivative_eq]
  intro μ hμ j hj
  rw [h.choose_spec μ hμ j hj, hr μ hμ j hj]

/-- A polynomial evaluates at `A` to the primary function of a jet exactly when it is a Hermite
interpolant of the jet on the spectrum of `A`. -/
theorem aeval_eq_primaryFunction_iff {A : Matrix n n K} {jet : K → ℕ → K} {r : K[X]} :
    aeval A r = primaryFunction A jet ↔ IsHermiteInterpolant A jet r := by
  refine ⟨fun h ↦ ?_, fun hr ↦ (primaryFunction_eq_aeval hr).symm⟩
  obtain ⟨r₀, hr₀⟩ := exists_isHermiteInterpolant A jet
  rw [primaryFunction_eq_aeval hr₀, aeval_eq_aeval_iff_eval_iterate_derivative_eq] at h
  intro μ hμ j hj
  rw [h μ hμ j hj, hr₀ μ hμ j hj]

/-- **Dependence on the jet below the index.** Two jets give the same primary function exactly
when they agree at every eigenvalue of `A` in all orders below the index. -/
theorem primaryFunction_eq_iff {A : Matrix n n K} {jet jet' : K → ℕ → K} :
    primaryFunction A jet = primaryFunction A jet' ↔
      ∀ μ ∈ spectrum K A, ∀ j < jordanIndex A μ, jet μ j = jet' μ j := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A jet
  obtain ⟨r', hr'⟩ := exists_isHermiteInterpolant A jet'
  rw [primaryFunction_eq_aeval hr, primaryFunction_eq_aeval hr',
    aeval_eq_aeval_iff_eval_iterate_derivative_eq]
  refine forall₂_congr fun μ hμ ↦ forall₂_congr fun j hj ↦ ?_
  rw [hr μ hμ j hj, hr' μ hμ j hj]

/-- The primary function of the jet of a polynomial `p` is `p(A)`. -/
@[simp]
theorem primaryFunction_eval_iterate_derivative (A : Matrix n n K) (p : K[X]) :
    primaryFunction A (fun μ j ↦ (derivative^[j] p).eval μ) = aeval A p :=
  primaryFunction_eq_aeval fun _ _ _ _ ↦ rfl

/-- **Spectral mapping.** The spectrum of the primary function is the image of the spectrum of `A`
under `μ ↦ jet μ 0`. -/
theorem spectrum_primaryFunction (A : Matrix n n K) (jet : K → ℕ → K) :
    spectrum K (primaryFunction A jet) = (fun μ ↦ jet μ 0) '' spectrum K A := by
  obtain ⟨r, hr⟩ := exists_isHermiteInterpolant A jet
  rcases subsingleton_or_nontrivial (Matrix n n K) with _ | _
  · simp [spectrum.of_subsingleton]
  rw [primaryFunction_eq_aeval hr, spectrum.map_polynomial_aeval_of_nonempty A r
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K A)]
  refine Set.image_congr fun μ hμ ↦ ?_
  simpa using hr μ hμ 0 ((jordanIndex_pos_iff A μ).2 hμ)

end IsAlgClosed

end Field

end TauCeti
