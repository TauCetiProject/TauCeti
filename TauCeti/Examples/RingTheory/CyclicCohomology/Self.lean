/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains

/-!
# Normalized Hochschild chains of a ring over itself

The normalized Hochschild complex of a commutative ring `k` over itself is `k` in degree zero
and zero in positive degrees, since every tensor `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with `n ≥ 1` equals
`a₁ (a₀ ⊗ 1 ⊗ a₂ ⊗ ⋯ ⊗ aₙ)`, which is degenerate.
Hence `HH₀(k/k) ≅ k`, `HHₙ(k/k) = 0` for `n ≥ 1`, and `B(1) = 0`.
-/

public section

open CategoryTheory Limits TauCeti.normalizedHochschildChains

namespace TauCeti.Examples.HochschildSelf

variable (R : Type*) [CommRing R]

/-- In degree zero the normalized Hochschild chains of `R` over itself are `R`. -/
example : normalizedHochschildChains R R 0 ≃ₗ[R] R := zeroEquiv R R

/-- Connes' operator vanishes on `1` in degree zero: `1 ⊗ 1` is degenerate. -/
example : B R R 0 (tensor R R 0 ![1]) = 0 :=
  Subsingleton.elim _ _

/-- The normalized Hochschild complex of `R` over itself is zero in positive degrees. -/
lemma isZero_chainComplex_X_succ (n : ℕ) : IsZero ((chainComplex R R).X (n + 1)) :=
  (ModuleCat.isZero_of_subsingleton (.of R (normalizedHochschildChains R R (n + 1)))).of_iso
    (chainComplexXIso R R (n + 1))

/-- `HHₙ(R/R) = 0` for `n ≥ 1`. -/
theorem isZero_homology_succ (n : ℕ) : IsZero ((chainComplex R R).homology (n + 1)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_chainComplex_X_succ R n)

/-- `HH₀(R/R) ≅ R`. -/
noncomputable def homologyZeroIso : (chainComplex R R).homology 0 ≅ ModuleCat.of R R :=
  ((chainComplex R R).isoHomologyπ 1 0 (by simp)
      ((isZero_chainComplex_X_succ R 0).eq_of_src _ _)).symm ≪≫
    (chainComplex R R).iCyclesIso 0 0 (by simp) ((chainComplex R R).shape _ _ (by simp)) ≪≫
    chainComplexXIso R R 0 ≪≫ (zeroEquiv R R).toModuleIso

/-- `homologyZeroIso` sends the class of a degree-zero cycle to its image under `zeroEquiv`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem homologyπ_homologyZeroIso_hom :
    (chainComplex R R).homologyπ 0 ≫ (homologyZeroIso R).hom =
      (chainComplex R R).iCycles 0 ≫ (chainComplexXIso R R 0).hom ≫
        ModuleCat.ofHom (zeroEquiv R R).toLinearMap := by
  simp [homologyZeroIso]

/-- `homologyZeroIso` sends `r` back to the class of the degree-zero chain `r`. -/
@[simp]
theorem homologyZeroIso_inv_apply (r : R) :
    (homologyZeroIso R).inv r = (chainComplex R R).homologyπ 0
      (((chainComplex R R).iCyclesIso 0 0 (by simp) ((chainComplex R R).shape _ _ (by simp))).inv
        ((chainComplexXIso R R 0).inv (tensor R R 0 fun _ ↦ r))) := by
  apply (ModuleCat.mono_iff_injective (homologyZeroIso R).hom).1 inferInstance
  rw [Iso.inv_hom_id_apply, homologyπ_homologyZeroIso_hom_apply,
    ← HomologicalComplex.iCyclesIso_hom _ 0 0 (by simp) ((chainComplex R R).shape _ _ (by simp)),
    Iso.inv_hom_id_apply]
  simp

end TauCeti.Examples.HochschildSelf
