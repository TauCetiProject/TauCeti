/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward

/-!
# Pullback of tensor products with globally presented sheaves

Let `F` be a continuous functor between small sites and `φ : S ⟶ F_* R` a morphism of
sheaves of rings, with `S` and `R` commutative. Suppose the unit comparison `φ^*S ⟶ R`
is invertible. This holds in particular when `F` is final.

The canonical oplax tensor comparison `φ^*(M ⊗ N) ⟶ φ^*M ⊗ φ^*N` is invertible if either
factor is free or has a global presentation by free sheaves. The other factor is arbitrary,
and the generators and relations need not be finite. A presentation `P` gives the isomorphism
`P.pullbackTensorIso φ N` for a presented left factor or `P.pullbackTensorIsoRight φ M` for
a presented right factor.

## References

* [The Stacks Project, Modules on Sites, Lemma 03EL](https://stacks.math.columbia.edu/tag/03EL)
  gives the tensor comparison for morphisms of ringed topoi.
-/

public section

open CategoryTheory MonoidalCategory
open SheafOfModules (pullback pushforward pullbackObjUnitToUnit pullback_η
  pullback_map_braiding_hom_comp_δ free unit freeCofan isColimitFreeCofan)
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))

-- The projection to the underlying presheaf hides the site functor from instance search.
/-- Pushforward of modules along a morphism of ringed small sites is a right adjoint. -/
local instance TauCeti.SheafOfModules.pushforwardIsRightAdjoint :
    (pushforward.{u} φ).IsRightAdjoint := by
  have := PresheafOfModules.instIsRightAdjointPushforward (F := F) φ.hom
  infer_instance

variable [IsIso (pullbackObjUnitToUnit φ)]

namespace TauCeti.SheafOfModules

variable (I : Type u)

/-- Pullback preserves the tensor product with a free left factor of any rank. -/
theorem isIso_pullback_δ_free (N : SheafOfModules.{u} (ringCatSheaf S)) :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) (free I) N) := by
  have : IsIso (Functor.OplaxMonoidal.η (pullback φ)) := by
    rw [pullback_η φ]
    infer_instance
  exact Functor.OplaxMonoidal.isIso_δ_of_isColimit_left (pullback φ)
    (Discrete.functor (fun _ : I ↦ unit (ringCatSheaf S)))
    (freeCofan I) (isColimitFreeCofan I) N
    (fun _ ↦ Functor.OplaxMonoidal.isIso_δ_tensorUnit_left (pullback φ) N)

/-- Pullback preserves the tensor product with a free right factor of any rank. -/
theorem isIso_pullback_δ_free_right (M : SheafOfModules.{u} (ringCatSheaf S)) :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) M (free I)) := by
  rw [← isIso_comp_left_iff ((pullback φ).map (β_ (free I) M).hom),
    pullback_map_braiding_hom_comp_δ φ (free I) M, isIso_comp_right_iff]
  exact isIso_pullback_δ_free φ I M

end TauCeti.SheafOfModules

namespace SheafOfModules.Presentation

open TauCeti.SheafOfModules (isIso_pullback_δ_free isIso_pullback_δ_free_right)

section Left

variable {M : SheafOfModules.{u} (ringCatSheaf S)} (P : M.Presentation)
  (N : SheafOfModules.{u} (ringCatSheaf S))

include P in
/-- Pullback preserves the tensor product with a globally presented left factor. -/
theorem isIso_pullback_δ :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) M N) := by
  refine Functor.OplaxMonoidal.isIso_δ_of_isColimit_left (pullback φ) _ _ P.isColimit N ?_
  rintro (_ | _) <;> exact isIso_pullback_δ_free φ _ N

/-- The pullback tensor isomorphism for a globally presented left factor. -/
def pullbackTensorIso :
    (pullback φ).obj (M ⊗ N) ≅ (pullback φ).obj M ⊗ (pullback φ).obj N :=
  have := P.isIso_pullback_δ φ N
  asIso (Functor.OplaxMonoidal.δ (pullback φ) M N)

/-- The forward map for a presented left factor is the canonical oplax comparison. -/
@[simp]
theorem pullbackTensorIso_hom :
    (P.pullbackTensorIso φ N).hom = Functor.OplaxMonoidal.δ (pullback φ) M N := by
  rw [pullbackTensorIso, asIso_hom]

end Left

section Right

variable {N : SheafOfModules.{u} (ringCatSheaf S)} (P : N.Presentation)
  (M : SheafOfModules.{u} (ringCatSheaf S))

include P in
/-- Pullback preserves the tensor product with a globally presented right factor. -/
theorem isIso_pullback_δ_right :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) M N) := by
  refine Functor.OplaxMonoidal.isIso_δ_of_isColimit_right (pullback φ) _ _ P.isColimit M ?_
  rintro (_ | _) <;> exact isIso_pullback_δ_free_right φ _ M

/-- The pullback tensor isomorphism for a globally presented right factor. -/
def pullbackTensorIsoRight :
    (pullback φ).obj (M ⊗ N) ≅ (pullback φ).obj M ⊗ (pullback φ).obj N :=
  have := P.isIso_pullback_δ_right φ M
  asIso (Functor.OplaxMonoidal.δ (pullback φ) M N)

/-- The forward map for a presented right factor is the canonical oplax comparison. -/
@[simp]
theorem pullbackTensorIsoRight_hom :
    (P.pullbackTensorIsoRight φ M).hom = Functor.OplaxMonoidal.δ (pullback φ) M N := by
  rw [pullbackTensorIsoRight, asIso_hom]

end Right

end SheafOfModules.Presentation

end
