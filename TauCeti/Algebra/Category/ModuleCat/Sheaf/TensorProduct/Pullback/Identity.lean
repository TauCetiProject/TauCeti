/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk

import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Identity coherence for pullback of sheaves of modules

The canonical identification of pullback along the identity with the identity functor respects
both the unit and the tensor comparison. Thus the oplax tensor map for identity pullback is
the map induced by the identity comparison on each tensor factor.

Mathlib's `SheafOfModules.pushforwardId` and `SheafOfModules.pullbackId` are the canonical
identity comparisons. Identity pushforward respects the lax monoidal structure, and identity
pullback respects the oplax monoidal structure. The unit and tensor formulas supply the identity
normalization needed when comparing successive pullbacks of tensor products.

For sheaves on a topological space, identity pullback has the strong symmetric monoidal
structure of pullback along the identity map, and its canonical identity comparison is
monoidal (`TauCeti.SheafOfModules.isMonoidal_pullbackId_hom`).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace
open SheafOfModules
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

noncomputable section

namespace TauCeti.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})

/-- The canonical comparison for identity pushforward is the identity on each module. -/
private lemma pushforwardId_hom_app (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (pushforwardId (ringCatSheaf R)).hom.app M = 𝟙 M :=
  rfl

/-- The unit map of identity pushforward acts identically on sections of the structure sheaf. -/
private lemma pushforward_id_ε :
    Functor.LaxMonoidal.ε (pushforward.{u} (pushforwardIdHom (ringCatSheaf R))) = 𝟙 (𝟙_ _) := by
  rw [pushforward_ε (pushforwardIdHom (ringCatSheaf R))]
  ext U
  -- Both section maps are induced by the identity ring homomorphism.
  rfl

/-- On pure tensors of sections, identity presheaf pushforward leaves the tensor inclusion
of sheaves into presheaves unchanged. -/
private lemma presheafPushforward_id_μ_comp_app_tmul
    (M N : SheafOfModules.{u} (ringCatSheaf R)) (U : Cᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) :
    ((Functor.LaxMonoidal.μ
        (presheafPushforward.{u} (pushforwardIdHom (ringCatSheaf R))) M.val N.val ≫
      (presheafPushforward.{u} (pushforwardIdHom (ringCatSheaf R))).map
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N)).app U).hom
      (m ⊗ₜ[R.obj.obj U] n) =
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M N).app U).hom
        (m ⊗ₜ[R.obj.obj U] n) := by
  -- The source modules are restriction of scalars along the identity ring homomorphism.
  erw [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    presheafPushforward_μ_app_tmul (pushforwardIdHom (ringCatSheaf R)) M.val N.val U m n]
  -- Identity pushforward leaves both the section map and its scalar action unchanged.
  rfl

/-- The canonical identity comparison for pushforward is lax monoidal. -/
instance isMonoidal_pushforwardId_hom :
    NatTrans.IsMonoidal (pushforwardId.{u} (ringCatSheaf R)).hom := by
  refine { unit := ?_, tensor := fun M N ↦ ?_ }
  · simp only [pushforwardId_hom_app, pushforward_id_ε, Functor.LaxMonoidal.id_ε]
    exact Category.comp_id _
  · apply tensor_hom_ext
    simp only [Functor.map_comp]
    -- Unfold `forget` to identify `(forget _).obj M` with `M.val`.
    erw [forget_μ_comp_map_pushforward_μ_assoc (pushforwardIdHom (ringCatSheaf R)) M N]
    simp only [pushforwardId_hom_app, Functor.LaxMonoidal.id_μ]
    ext U : 1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    erw [tensorHom_id, id_whiskerRight]
    exact presheafPushforward_id_μ_comp_app_tmul R M N U m n

/-- The unit comparison for identity pullback is the component of its canonical identity
isomorphism at the structure sheaf. -/
@[simp]
theorem pullback_id_η :
    pullbackObjUnitToUnit.{u} (pushforwardIdHom (ringCatSheaf R)) =
      (pullbackId (ringCatSheaf R)).hom.app (𝟙_ _) := by
  have h := Adjunction.app_tensorUnit_comp_η_of_conjugateEquiv Adjunction.id
    (pullbackPushforwardAdjunction.{u} (pushforwardIdHom (ringCatSheaf R)))
    (conjugateEquiv_pullbackId_hom (ringCatSheaf R)) NatTrans.IsMonoidal.unit
  simpa using h.symm

/-- Through the canonical identity isomorphism, the tensor comparison for identity pullback
is the tensor product of the identity comparisons on its two factors. -/
@[reassoc (attr := simp)]
theorem pullback_id_δ (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    Functor.OplaxMonoidal.δ (pullback.{u} (pushforwardIdHom (ringCatSheaf R))) M N ≫
      ((pullbackId (ringCatSheaf R)).hom.app M ⊗ₘ
        (pullbackId (ringCatSheaf R)).hom.app N) =
      (pullbackId (ringCatSheaf R)).hom.app (M ⊗ N) := by
  have h := Adjunction.app_tensor_comp_δ_of_conjugateEquiv Adjunction.id
    (pullbackPushforwardAdjunction.{u} (pushforwardIdHom (ringCatSheaf R)))
    (conjugateEquiv_pullbackId_hom (ringCatSheaf R)) M N (NatTrans.IsMonoidal.tensor _ _)
  simpa using h.symm

end TauCeti.SheafOfModules

open TauCeti.SheafOfModules (pullback_id_η pullback_id_δ)

variable {A : Type u} [TopologicalSpace A]
  (R : Sheaf (Opens.grothendieckTopology A) CommRingCat.{u})

/-- Identity pullback has the braided structure of pullback along the identity map of spaces. -/
instance (priority := 100) SheafOfModules.pullbackIdBraided :
    (pullback.{u} (pushforwardIdHom (ringCatSheaf R))).Braided :=
  pullbackBraided (𝒪X := R) (𝒪Y := R) (f := 𝟙 (TopCat.of A))
    (pushforwardIdHom (ringCatSheaf R))

/-- The canonical comparison from identity pullback to the identity functor is monoidal. -/
instance TauCeti.SheafOfModules.isMonoidal_pullbackId_hom :
    NatTrans.IsMonoidal (pullbackId.{u} (ringCatSheaf R)).hom := by
  refine NatTrans.IsMonoidal.of_oplax (pullbackId.{u} (ringCatSheaf R)).hom ?_ ?_
  · rw [Functor.OplaxMonoidal.id_η, Category.comp_id]
    exact ((pullback_η (pushforwardIdHom (ringCatSheaf R))).trans (pullback_id_η R)).symm
  · intro M N
    rw [Functor.OplaxMonoidal.id_δ, Category.comp_id]
    exact (pullback_id_δ R M N).symm

end
