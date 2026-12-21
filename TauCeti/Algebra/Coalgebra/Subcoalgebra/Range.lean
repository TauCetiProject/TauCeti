/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure

/-!
# The surjection onto the image coalgebra

For a coalgebra map `f : C →ₗc[R] D`, the subcoalgebra `(⊤ : Subcoalgebra R C).map f`
is its range. When this subcoalgebra and the target are flat, the range inherits a
coalgebra structure and `f` factors through it by a surjective coalgebra map.
This is the coalgebra factorization underlying the image of corestriction on comodules.
-/

public section

open TauCeti

namespace CoalgHom

variable {R C D : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]
  (f : C →ₗc[R] D) [Module.Flat R D]
  [Module.Flat R ((⊤ : Subcoalgebra R C).map f).toSubmodule]

attribute [local instance] Subcoalgebra.coalgebra

/-- A coalgebra map with codomain restricted to its image coalgebra. -/
noncomputable def rangeRestrict :
    C →ₗc[R] ((⊤ : Subcoalgebra R C).map f).toSubmodule := by
  let B := (⊤ : Subcoalgebra R C).map f
  let p := f.toLinearMap.codRestrict B.toSubmodule fun c ↦
    Subcoalgebra.mem_map_of_mem f (Subcoalgebra.mem_top c)
  have hp : B.toSubmodule.subtype ∘ₗ p = f.toLinearMap := LinearMap.subtype_comp_codRestrict _ _ _
  refine { p with counit_comp := ?_, map_comp_comul := ?_ }
  · ext c
    exact (B.counit_apply (p c)).trans (CoalgHomClass.counit_comp_apply f c)
  · ext c
    apply TensorProduct.map_injective_of_flat_flat B.toSubmodule.subtype B.toSubmodule.subtype
      Subtype.val_injective Subtype.val_injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_map, hp,
      Subcoalgebra.comul_apply, Subcoalgebra.map_subtype_comulLinearMap]
    exact CoalgHomClass.map_comp_comul_apply f c

/-- Restricting to the image leaves the value in the ambient coalgebra unchanged. -/
-- Simplify the coercion before rewriting the carrier with Subcoalgebra.map_toSubmodule.
@[simp↓]
theorem coe_rangeRestrict_apply (c : C) : (f.rangeRestrict c : D) = f c :=
  (rfl)

/-- The range factor followed by the subcoalgebra inclusion is the original map. -/
@[simp]
theorem subtypeCoalgHom_comp_rangeRestrict :
    ((⊤ : Subcoalgebra R C).map f).subtypeCoalgHom.comp f.rangeRestrict = f := by
  ext c
  rw [CoalgHom.comp_apply, Subcoalgebra.subtypeCoalgHom_apply, coe_rangeRestrict_apply]

/-- The coalgebra map to the image is surjective. -/
theorem rangeRestrict_surjective : Function.Surjective f.rangeRestrict := by
  rintro ⟨d, hd⟩
  obtain ⟨c, -, rfl⟩ := Subcoalgebra.mem_map.mp hd
  exact ⟨c, Subtype.ext (f.coe_rangeRestrict_apply c)⟩

end CoalgHom
