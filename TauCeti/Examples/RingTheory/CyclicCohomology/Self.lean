/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains

/-!
# Normalized Hochschild chains of a ring over itself

Checks from RefinedTraceMethods §§1.1–1.2 for `A = k` over `k`: the normalized Hochschild
complex of `k` over itself is `k` in degree zero and zero in positive degrees, since every
tensor `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with `n ≥ 1` equals `a₁ (a₀ ⊗ 1 ⊗ a₂ ⊗ ⋯ ⊗ aₙ)`, which is degenerate.
Hence `HH₀(k/k) ≅ k`, `HHₙ(k/k) = 0` for `n ≥ 1`, and `B(1) = 0`.
-/

public section

open CategoryTheory Limits TauCeti.normalizedHochschildChains

namespace TauCeti.Examples.HochschildSelf

variable (R : Type*) [CommRing R]

/-- The normalized Hochschild chains of `R` over itself vanish in positive degrees. -/
theorem subsingleton_normalizedHochschildChains_succ (n : ℕ) :
    Subsingleton (normalizedHochschildChains R R (n + 1)) := by
  have h : (LinearMap.id : normalizedHochschildChains R R (n + 1) →ₗ[R] _) = 0 := by
    refine hom_ext fun a ↦ ?_
    have ha : a = Function.update a 1 (a 1 • 1) := by simp
    rw [LinearMap.id_apply, LinearMap.zero_apply, ha, MultilinearMap.map_update_smul,
      tensor_update_one _ _ _ _ (by simp), smul_zero]
  exact ⟨fun x y ↦ by
    rw [← LinearMap.id_apply (R := R) x, ← LinearMap.id_apply (R := R) y, h,
      LinearMap.zero_apply, LinearMap.zero_apply]⟩

/-- In degree zero the normalized Hochschild chains of `R` over itself are `R`. -/
example : normalizedHochschildChains R R 0 ≃ₗ[R] R := zeroEquiv R R

/-- Connes' operator vanishes on `1` in degree zero: `1 ⊗ 1` is degenerate. -/
example : B R R 0 (tensor R R 0 ![1]) = 0 :=
  have := subsingleton_normalizedHochschildChains_succ R 0
  Subsingleton.elim _ _

/-- The normalized Hochschild complex of `R` over itself is zero in positive degrees. -/
lemma isZero_chainComplex_X_succ (n : ℕ) : IsZero ((chainComplex R R).X (n + 1)) :=
  have := subsingleton_normalizedHochschildChains_succ R n
  (ModuleCat.isZero_of_subsingleton _).of_iso (chainComplexXIso R R (n + 1))

/-- `HHₙ(R/R) = 0` for `n ≥ 1`. -/
theorem isZero_homology_succ (n : ℕ) : IsZero ((chainComplex R R).homology (n + 1)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_chainComplex_X_succ R n)

/-- `HH₀(R/R) ≅ R`. -/
noncomputable def homologyZeroIso : (chainComplex R R).homology 0 ≅ ModuleCat.of R R :=
  ((chainComplex R R).isoHomologyπ 1 0 (by simp)
      ((isZero_chainComplex_X_succ R 0).eq_of_src _ _)).symm ≪≫
    (chainComplex R R).iCyclesIso 0 0 (by simp) ((chainComplex R R).shape _ _ (by simp)) ≪≫
    chainComplexXIso R R 0 ≪≫ (zeroEquiv R R).toModuleIso

end TauCeti.Examples.HochschildSelf
