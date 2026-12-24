/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Normalization
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo

/-!
# Quadratic forms over a separably closed field

This file gives normal forms for finite-dimensional nondegenerate quadratic forms over a separably
closed field, with separate arguments in characteristic two.

## Main results

### Characteristic different from two

* `QuadraticForm.equivalent_weightedSumSquares_of_isSepClosed`: a nondegenerate quadratic form is
  equivalent to the standard sum of squares.
* `QuadraticForm.exists_toMatrix_eq_one_of_isSepClosed`: a nondegenerate quadratic form has a
  basis whose Gram matrix is the identity.
* `QuadraticForm.equivalent_of_finrank_eq_of_isSepClosed`: nondegenerate quadratic forms on spaces
  of the same dimension are equivalent.
* `QuadraticForm.equivalent_iff_finrank_eq_of_isSepClosed`: nondegenerate quadratic forms are
  equivalent exactly when their dimensions agree.
* `QuadraticForm.equivalent_weightedSumSquares_one_iff_finrank_eq`: a nondegenerate form is
  equivalent to the standard sum of squares on `Fin n` exactly when its dimension is `n`.
* `QuadraticForm.isRepresentedBy_iff_finrank_le_of_isSepClosed`: representation of nondegenerate
  quadratic forms is characterized by the inequality of their dimensions.
* `QuadraticForm.not_anisotropic_of_isSepClosed`: every form in dimension at least two is isotropic.
* `LinearMap.BilinForm.Nondegenerate.exists_isotropic_pair_of_isSepClosed`: a nondegenerate
  symmetric or alternating bilinear form in dimension at least two has isotropic `u` and `v` with
  `B u v = 1`.

### Characteristic two

* `TauCeti.equivalent_binaryQuadraticForm_zero_of_isSepClosed`: `a x² + xy + b y²` is isometric to
  `xy` over a separably closed field of characteristic two, using
  `IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'` and
  `QuadraticMap.equivalent_binaryQuadraticForm_zero_iff_not_anisotropic`.

### All characteristics

* `QuadraticForm.equivalent_pi_binaryQuadraticForm_zero_of_isSepClosed`: a nondegenerate form
  of even rank is hyperbolic. In characteristic two its polar form is nondegenerate, so
  `QuadraticMap.isometryEquivPiBinaryQuadraticForm` gives the decomposition into binary planes.
* `Nondegenerate.exists_equivalent_pi_binaryQuadraticForm_zero_prod_smul_sq_of_isSepClosed`
  in the `QuadraticMap` namespace:
  a nondegenerate form of odd rank is the sum of hyperbolic planes and a nonzero square line.
  In characteristic two the symplectic decomposition applies only on the polar-kernel complement.
  The splitting uses `QuadraticMap.IsometryEquiv.prodRestrictOrthogonal` through
  `QuadraticMap.exists_equivalent_restrict_prod_smul_sq_of_isCompl_ker_polarBilin`.
  The shared polar-kernel dimension calculation
  `QuadraticMap.finrank_ker_polarBilin_eq_mod_two_of_le_one` is also used by
  `QuadraticMap.nondegenerate_polar_iff_of_even_finrank`.

In characteristic different from two both rank results follow from classification by dimension.

## References

* Mathlib's `QuadraticForm.isometryEquivSumSquaresUnits` and
  `QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed` supply the normalization argument
  adapted here from algebraically closed to separably closed fields.
* SGA 7 II, Exposé XII, Proposition 1.2, for the normal forms in characteristic two.
-/

public section

open QuadraticMap

namespace QuadraticForm

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] [IsSepClosed K]

private noncomputable def isometryEquivSumSquaresUnits [NeZero (2 : K)] (w : ι → Kˣ) :
    IsometryEquiv (weightedSumSquares K fun i ↦ (w i : K))
      (weightedSumSquares K (1 : ι → K)) := by
  classical
  refine isometryEquivWeightedSumSquaresWeightedSumSquares
    (fun i ↦ Units.mk0 (IsSepClosed.isSquare (w i : K)).choose ?_) ?_
  · rw [← mul_self_eq_zero.ne, ← (IsSepClosed.isSquare (w i : K)).choose_spec]
    exact (w i).ne_zero
  · intro i
    simp [pow_two, ← (IsSepClosed.isSquare (w i : K)).choose_spec]

/-- A finite-dimensional nondegenerate quadratic form over a separably closed field of
characteristic different from two is equivalent to the standard sum of squares. -/
theorem equivalent_weightedSumSquares_of_isSepClosed [Invertible (2 : K)] {M : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (Q : QuadraticForm K M) (hQ : (associated Q).SeparatingLeft) :
    Equivalent Q (weightedSumSquares K (1 : Fin (Module.finrank K M) → K)) := by
  classical
  let ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hQ
  exact ⟨e.trans (isometryEquivSumSquaresUnits w)⟩

/-- Over a separably closed field of characteristic different from two, a finite-dimensional
nondegenerate quadratic form has a basis indexed by `Fin (finrank K M)` whose Gram matrix is the
identity. -/
theorem exists_toMatrix_eq_one_of_isSepClosed [Invertible (2 : K)] {M : Type*} [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] (Q : QuadraticForm K M)
    (hQ : (associated Q).SeparatingLeft) :
    ∃ b : Module.Basis (Fin (Module.finrank K M)) K M, Q.toMatrix b = 1 :=
  (equivalent_weightedSumSquares_one_iff_exists_toMatrix_eq_one Q).1
    (Q.equivalent_weightedSumSquares_of_isSepClosed hQ)

/-- Nondegenerate quadratic forms over a separably closed field of characteristic different from
two, on possibly different finite-dimensional spaces, are equivalent when their dimensions
agree. -/
theorem equivalent_of_finrank_eq_of_isSepClosed [Invertible (2 : K)] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (Q : QuadraticForm K M) (R : QuadraticForm K N) (hQ : Q.Nondegenerate)
    (hR : R.Nondegenerate) (h : Module.finrank K M = Module.finrank K N) : Q.Equivalent R := by
  have hQ' := Q.equivalent_weightedSumSquares_of_isSepClosed
    (nondegenerate_associated_iff.mpr hQ).1
  rw [h] at hQ'
  exact hQ'.trans (R.equivalent_weightedSumSquares_of_isSepClosed
    (nondegenerate_associated_iff.mpr hR).1).symm

/-- Two regular quadratic forms over a separably closed field are equivalent precisely when
their dimensions agree. -/
@[simp] theorem equivalent_iff_finrank_eq_of_isSepClosed
    {K W₁ W₂ : Type*} [Field K] [IsSepClosed K] [Invertible (2 : K)]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    (Q : QuadraticForm K W₁) (R : QuadraticForm K W₂)
    (hQ : Q.Nondegenerate) (hR : R.Nondegenerate) :
    Q.Equivalent R ↔ Module.finrank K W₁ = Module.finrank K W₂ := by
  constructor
  · rintro ⟨e⟩
    exact e.toLinearEquiv.finrank_eq
  · exact QuadraticForm.equivalent_of_finrank_eq_of_isSepClosed Q R hQ hR

/-- Over a separably closed field a regular quadratic form is isometric to the standard sum
of squares on `Fin n` exactly when its space has dimension `n`. -/
@[simp]
theorem equivalent_weightedSumSquares_one_iff_finrank_eq
    {K W : Type*} [Field K] [IsSepClosed K] [Invertible (2 : K)]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (Q : QuadraticForm K W) (hQ : Q.Nondegenerate) (n : ℕ) :
    Q.Equivalent (weightedSumSquares K (1 : Fin n → K)) ↔ Module.finrank K W = n := by
  constructor
  · rintro ⟨e⟩
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  · rintro rfl
    exact Q.equivalent_weightedSumSquares_of_isSepClosed
      (QuadraticMap.nondegenerate_associated_iff.mpr hQ).1

/-- A regular quadratic form over a separably closed field is represented by another regular
form exactly when the dimension of its space is no larger. -/
@[simp]
theorem isRepresentedBy_iff_finrank_le_of_isSepClosed
    {K W₁ W₂ : Type*} [Field K] [IsSepClosed K] [Invertible (2 : K)]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    (Q : QuadraticForm K W₁) (R : QuadraticForm K W₂)
    (hQ : Q.Nondegenerate) (hR : R.Nondegenerate) :
    Q.IsRepresentedBy R ↔ Module.finrank K W₁ ≤ Module.finrank K W₂ := by
  constructor
  · rw [QuadraticMap.isRepresentedBy_iff]
    rintro ⟨f, hf, -⟩
    exact LinearMap.finrank_le_finrank_of_injective hf
  · intro h
    let S : QuadraticForm K (Fin (Module.finrank K W₂ - Module.finrank K W₁) → K) :=
      weightedSumSquares K
        (1 : Fin (Module.finrank K W₂ - Module.finrank K W₁) → K)
    have hS : S.Nondegenerate := nondegenerate_weightedSumSquares_iff.mpr fun _ ↦ isRegular_one
    have hprod : (Q.prod S).Nondegenerate := hQ.prod hS
    have hrank : Module.finrank K
          (W₁ × (Fin (Module.finrank K W₂ - Module.finrank K W₁) → K)) =
        Module.finrank K W₂ := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]
      omega
    obtain ⟨e⟩ := QuadraticForm.equivalent_of_finrank_eq_of_isSepClosed
      (Q.prod S) R hprod hR hrank
    rw [QuadraticMap.isRepresentedBy_iff]
    exact ⟨(e.toIsometry.comp (QuadraticMap.Isometry.inl Q S)).toLinearMap,
      e.injective.comp LinearMap.inl_injective, fun x ↦ by simp⟩

/-- A form over a separably closed field of characteristic not two has a nonzero isotropic
vector when its space has dimension at least two (the dimension being finite, since `finrank` is
zero otherwise). -/
theorem not_anisotropic_of_isSepClosed
    {K W : Type*} [Field K] [IsSepClosed K] [Invertible (2 : K)] [AddCommGroup W] [Module K W]
    (Q : QuadraticForm K W) (h : 2 ≤ Module.finrank K W) : ¬ Q.Anisotropic := by
  classical
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  intro hQ
  have he := Q.equivalent_weightedSumSquares_of_isSepClosed
    (QuadraticMap.separatingLeft_of_anisotropic Q hQ)
  have hstandard := he.anisotropic_iff.mp hQ
  obtain ⟨i, hi⟩ := IsSepClosed.isSquare (-1 : K)
  let i₀ : Fin (Module.finrank K W) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank K W) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  -- The two coordinate values contribute `1` and `-1` to the sum of squares.
  have hzero := hstandard (Pi.single i₀ 1 + Pi.single i₁ i) (by
    simp [weightedSumSquares_apply, Pi.single_apply, mul_add, add_mul, hne, hne.symm,
      Finset.sum_add_distrib, Finset.sum_ite_eq', ← hi])
  have : (1 : K) = 0 := by simpa [hne] using congrFun hzero i₀
  exact one_ne_zero this

end QuadraticForm

/-- **Hyperbolic pairs over a separably closed field.** In characteristic not two, a nondegenerate
symmetric or alternating bilinear form on a space of dimension at least two has two isotropic
vectors that pair to `1`. -/
theorem LinearMap.BilinForm.Nondegenerate.exists_isotropic_pair_of_isSepClosed
    {K W : Type*} [Field K] [IsSepClosed K] [NeZero (2 : K)] [AddCommGroup W] [Module K W]
    {B : LinearMap.BilinForm K W} (hnd : B.Nondegenerate) (hB : B.IsSymm ∨ B.IsAlt)
    (h : 2 ≤ Module.finrank K W) : ∃ u v, B u u = 0 ∧ B v v = 0 ∧ B u v = 1 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let := invertibleOfNonzero h2
  rcases hB with hB | hB
  · obtain ⟨u, v, -, hu, hv, huv⟩ := QuadraticMap.exists_isotropic_pair_of_radical_eq_bot
      ((LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff hB).mpr hnd).radical_eq_bot
      (QuadraticForm.not_anisotropic_of_isSepClosed B.toQuadraticMap h)
    rw [LinearMap.BilinMap.toQuadraticMap_apply] at hu hv
    rw [LinearMap.BilinMap.polar_toQuadraticMap, hB.eq v u, ← two_mul] at huv
    exact ⟨(2 : K) • u, v, by simp [hu], hv, by simpa using huv⟩
  · have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨u, hu⟩ := exists_ne (0 : W)
    obtain ⟨v, hv⟩ := not_forall.mp (mt (hnd.1 u) hu)
    exact ⟨u, (B u v)⁻¹ • v, hB u, by simp [hB v], by simp [hv]⟩

namespace TauCeti

/-- A binary form `a x² + xy + b y²` over a separably closed field of characteristic two
is isometric to `xy` (SGA 7 II, Exposé XII, Proposition 1.2). -/
@[simp]
theorem equivalent_binaryQuadraticForm_zero_of_isSepClosed {K : Type*} [Field K]
    [IsSepClosed K] [CharP K 2] (a b : K) :
    (binaryQuadraticForm K a b).Equivalent (binaryQuadraticForm K 0 0) := by
  have hiso : ¬ (binaryQuadraticForm K a b).Anisotropic := by
    obtain ⟨t, ht⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
      2 2 b 1 a dvd_rfl le_rfl one_ne_zero
    refine (not_anisotropic_iff_exists _).mpr ⟨![(1 : K), t], ?_, ?_⟩
    · intro h
      exact one_ne_zero (by simpa only [Matrix.cons_val_zero, Pi.zero_apply] using congrFun h 0)
    · simp only [binaryQuadraticForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ht
  exact (QuadraticMap.equivalent_binaryQuadraticForm_zero_iff_not_anisotropic
    (by simp) (nondegenerate_polarBilin_binaryQuadraticForm a b)).mpr hiso

end TauCeti

namespace QuadraticMap

open TauCeti Module

variable {K V : Type*} [Field K] [IsSepClosed K] [AddCommGroup V] [Module K V]

/-- A nondegenerate quadratic form on a space of dimension `2 * m` over a
separably closed field is a sum of `m` hyperbolic planes, including in characteristic two
(SGA 7 II, Exposé XII, Proposition 1.2). -/
theorem _root_.QuadraticForm.equivalent_pi_binaryQuadraticForm_zero_of_isSepClosed
    [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ}
    (hdim : finrank K V = 2 * m) :
    Q.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0) := by
  by_cases h2 : (2 : K) = 0
  · let : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    have hQpol : Q.polarBilin.Nondegenerate :=
      (nondegenerate_polar_iff_of_even_finrank ⟨m, by simpa only [two_mul] using hdim⟩).mpr hQ
    obtain ⟨b, hb⟩ := Q.exists_basis_toMatrix_polarBilin_eq_J_of_finrank_eq hQpol hdim
    exact Equivalent.trans ⟨Q.isometryEquivPiBinaryQuadraticForm b hb⟩
      (Equivalent.pi fun _ ↦ equivalent_binaryQuadraticForm_zero_of_isSepClosed _ _)
  · let := invertibleOfNonzero h2
    refine QuadraticForm.equivalent_of_finrank_eq_of_isSepClosed Q _ hQ
      (nondegenerate_of_nondegenerate_polarBilin
        nondegenerate_polarBilin_pi_binaryQuadraticForm_zero) ?_
    simp [hdim, Module.finrank_pi_fintype, mul_comm]

/-- A nondegenerate quadratic form on a space of dimension `2 * m + 1`
over a separably closed field is the orthogonal sum of `m` hyperbolic planes and a line
with form `z ↦ a * z²` for some nonzero `a`, including in characteristic two
(SGA 7 II, Exposé XII, Proposition 1.2). -/
theorem Nondegenerate.exists_equivalent_pi_binaryQuadraticForm_zero_prod_smul_sq_of_isSepClosed
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {m : ℕ} (hdim : finrank K V = 2 * m + 1) :
    ∃ a : Kˣ, Q.Equivalent
      ((QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0).prod
        ((a : K) • QuadraticMap.sq (R := K) (A := K))) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hdim
  by_cases h2 : (2 : K) ≠ 0
  · let := invertibleOfNonzero h2
    refine ⟨1, QuadraticForm.equivalent_of_finrank_eq_of_isSepClosed Q _ hQ ?_ ?_⟩
    · exact (nondegenerate_of_nondegenerate_polarBilin
        nondegenerate_polarBilin_pi_binaryQuadraticForm_zero).prod
        (nondegenerate_smul_sq (Units.ne_zero _))
    · simp [hdim, Module.finrank_prod, Module.finrank_pi_fintype, mul_comm]
  let : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (not_ne_iff.mp h2)
  obtain ⟨W, hW⟩ := (LinearMap.ker Q.polarBilin).exists_isCompl
  have hodd : Odd (finrank K V) := ⟨m, hdim⟩
  obtain ⟨hL, hA⟩ :=
    (nondegenerate_iff_finrank_ker_polarBilin_eq_one_and_anisotropic_of_odd_finrank hodd).mp hQ
  obtain ⟨a, ha⟩ := exists_equivalent_restrict_prod_smul_sq_of_isCompl_ker_polarBilin hL hA hW.symm
  have hWpol : (Q.restrict W).polarBilin.Nondegenerate := by
    rw [polarBilin_restrict]
    exact (LinearMap.BilinForm.IsAlt.isRefl (Q.isAlt_polarBilin))
      |>.nondegenerate_restrict_of_isCompl_ker hW.symm
  have hdimW : finrank K W = 2 * m := by
    obtain ⟨e⟩ := ha
    have hrank := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, hdim] at hrank
    omega
  exact ⟨a, ha.trans ((QuadraticForm.equivalent_pi_binaryQuadraticForm_zero_of_isSepClosed
    (Q.restrict W) (nondegenerate_of_nondegenerate_polarBilin hWpol) hdimW).prod
    (Equivalent.refl _))⟩

end QuadraticMap
