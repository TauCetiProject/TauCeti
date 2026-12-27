/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Minimal polynomials of split endomorphisms

If the generalized eigenspaces of an endomorphism `f` of a finite-dimensional vector space span,
then `f` is annihilated by a power of the product of the linear factors `X - C μ` over its
eigenvalues `μ`. That product is separable over any field, since its roots are distinct, so this
is the input needed to apply Mathlib's
`Module.End.exists_isNilpotent_isSemisimple_of_separable_of_dvd_pow` without assuming the field
is perfect.

## Main results

* `Module.End.minpoly_dvd_prod_X_sub_C_pow_of_iSup_maxGenEigenspace_eq_top`: the minimal
  polynomial of a split endomorphism divides the `finrank`-th power of the product of
  `X - C μ` over its eigenvalues.
* `Module.End.iSup_maxGenEigenspace_eq_top_iff_splits_minpoly`: the generalized eigenspaces of
  an endomorphism of a finite-dimensional space span if and only if its minimal polynomial splits.
* `Module.End.exists_ne_zero_aeval_apply_eq_zero_of_dvd_minpoly`: a factor of positive degree of
  the minimal polynomial of `f` has a nonzero vector in the kernel of its evaluation at `f`.
* `Module.End.maxGenEigenspace_eq_genEigenspace_rootMultiplicity`: the maximal generalized
  eigenspace of an integral endomorphism `f` for `μ` is killed by `(f - μ)^m`, where `m` is the
  multiplicity of `μ` as a root of the minimal polynomial of `f`.
-/

public section

open Module Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If the generalized eigenspaces of `f` span, then the minimal polynomial of `f` divides the
`finrank`-th power of the product of `X - C μ` over the eigenvalues `μ` of `f`. -/
theorem minpoly_dvd_prod_X_sub_C_pow_of_iSup_maxGenEigenspace_eq_top {f : End K V}
    (hf : ⨆ μ, f.maxGenEigenspace μ = ⊤) :
    minpoly K f ∣ (∏ μ ∈ (finite_hasEigenvalue f).toFinset, (X - C μ)) ^ finrank K V := by
  classical
  refine minpoly.dvd K _ (LinearMap.ext fun z ↦ ?_)
  have hz : z ∈ ⨆ μ, f.maxGenEigenspace μ := hf ▸ Submodule.mem_top
  induction hz using Submodule.iSup_induction' with
  | mem μ z hz =>
    rw [maxGenEigenspace_eq_genEigenspace_finrank] at hz
    by_cases hμ : f.HasEigenvalue μ
    · obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun μ ↦ X - C μ)
        ((finite_hasEigenvalue f).mem_toFinset.2 hμ)) (finrank K V)
      have hX : aeval f (X - C μ) = f - μ • 1 := by simp [Algebra.algebraMap_eq_smul_one]
      rw [hq, mul_comm, map_mul, map_pow, hX, _root_.mul_apply_eq_comp,
        LinearMap.mem_ker.1 (mem_genEigenspace_nat.1 hz), map_zero, LinearMap.zero_apply]
    · obtain rfl : z = 0 := by
        by_contra h
        exact hμ (hasEigenvalue_of_hasGenEigenvalue ((Submodule.ne_bot_iff _).2 ⟨z, hz, h⟩))
      simp
  | zero => simp
  | add _ _ _ _ h h' => simp only [map_add, h, h', add_zero, LinearMap.zero_apply]

/-- The generalized eigenspaces of an endomorphism of a finite-dimensional space span the whole
space if and only if its minimal polynomial splits over the base field. -/
theorem iSup_maxGenEigenspace_eq_top_iff_splits_minpoly {f : End K V} :
    ⨆ μ, f.maxGenEigenspace μ = ⊤ ↔ (minpoly K f).Splits := by
  classical
  refine ⟨fun hf ↦ ?_, fun hs ↦ ?_⟩
  · refine ((Splits.prod fun _ _ ↦ Splits.X_sub_C _).pow (finrank K V)).of_dvd
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _))
      (minpoly_dvd_prod_X_sub_C_pow_of_iSup_maxGenEigenspace_eq_top hf)
  · have hprod : minpoly K f =
        ∏ μ ∈ (minpoly K f).roots.toFinset, (X - C μ) ^ (minpoly K f).roots.count μ := by
      conv_lhs => rw [hs.eq_prod_roots_of_monic (minpoly.monic (.of_finite K f))]
      exact Finset.prod_multiset_map_count _ _
    have hcop : ((minpoly K f).roots.toFinset : Set K).Pairwise
        (Function.onFun IsCoprime fun μ ↦ (X - C μ) ^ (minpoly K f).roots.count μ) :=
      fun μ _ ν _ hμν ↦ (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hμν).isUnit).pow
    have hker := iSup_ker_aeval_eq_ker_aeval_prod f hcop
    rw [← hprod, minpoly.aeval, LinearMap.ker_zero] at hker
    refine eq_top_iff.mpr (hker.ge.trans (iSup₂_le fun μ _ ↦ ?_))
    refine le_trans ?_ (le_iSup f.maxGenEigenspace μ)
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ← genEigenspace_nat]
    exact (f.genEigenspace μ).monotone le_top

/-- A factor of positive degree of the minimal polynomial of an endomorphism of a
finite-dimensional space has a nonzero vector in the kernel of its evaluation at the
endomorphism. -/
theorem exists_ne_zero_aeval_apply_eq_zero_of_dvd_minpoly {f : End K V} {q : K[X]}
    (hq : q ∣ minpoly K f) (hdeg : 0 < q.natDegree) : ∃ v : V, v ≠ 0 ∧ aeval f q v = 0 := by
  obtain ⟨r, hr⟩ := hq
  by_contra! hinj
  have hint : IsIntegral K f := .of_finite K f
  -- If `q(f)` were injective, then `r(f) = 0`, but `r` has smaller degree than `minpoly K f`.
  have hrf : aeval f r = 0 := by
    ext x
    by_contra hx
    refine hinj _ hx ?_
    rw [← _root_.mul_apply_eq_comp, ← map_mul, ← hr, minpoly.aeval, LinearMap.zero_apply]
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact minpoly.ne_zero hint (by rw [hr, mul_zero])
  have hle := natDegree_le_of_dvd (minpoly.dvd K f hrf) hr0
  rw [hr, natDegree_mul (by rintro rfl; simp at hdeg) hr0] at hle
  lia

omit [FiniteDimensional K V] in
/-- The maximal generalized eigenspace of an integral endomorphism `f` for `μ` is its generalized
eigenspace of order the multiplicity of `μ` as a root of the minimal polynomial of `f`: every
generalized eigenvector for `μ` is killed by `(f - μ)` to that power. -/
theorem maxGenEigenspace_eq_genEigenspace_rootMultiplicity {f : End K V} (hf : IsIntegral K f)
    (μ : K) : f.maxGenEigenspace μ = f.genEigenspace μ ((minpoly K f).rootMultiplicity μ) := by
  refine le_antisymm (fun v hv ↦ ?_) ((f.genEigenspace μ).monotone le_top)
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace f μ v).1 hv
  -- Write the minimal polynomial as `(X - μ)^m * q` with `q` coprime to `X - μ`.
  obtain ⟨q, hq, hdvd⟩ :=
    (minpoly K f).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly.ne_zero hf) μ
  have hX (j : ℕ) : aeval f ((X - C μ) ^ j) = (f - μ • 1) ^ j := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hle := ker_aeval_le_ker_aeval_of_isCoprime (f := f) (P := (X - C μ) ^ k)
    (hq ▸ minpoly.aeval K f) ((irreducible_X_sub_C μ).coprime_iff_not_dvd.2 hdvd).pow_left
  rw [hX, hX] at hle
  exact mem_genEigenspace_nat.2 (hle hk)

end Module.End
