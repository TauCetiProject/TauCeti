/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward

/-!
# Pullback of tensor products with globally presented sheaves

Let `F` be a continuous functor between small sites and `φ : S ⟶ F_* R` a morphism of
sheaves of rings, with `S` and `R` commutative.

The canonical oplax tensor comparison `φ^*(M ⊗ N) ⟶ φ^*M ⊗ φ^*N` is invertible if one
factor is free or has a global presentation by free sheaves, provided that the unit comparison
`φ^*S ⟶ R` becomes invertible after tensoring with the pullback of the other factor. This holds
for every other factor when the unit comparison is itself invertible, in particular when `F` is
final. The generators and relations need not be finite. A presentation `P` gives the isomorphism
`P.pullbackTensorIso φ N` for a presented left factor or `P.pullbackTensorIsoRight φ M` for
a presented right factor.

## References

* [The Stacks Project, Modules on Sites, Lemma 03EL](https://stacks.math.columbia.edu/tag/03EL)
  gives the tensor comparison for morphisms of ringed topoi.
-/

public section

open CategoryTheory MonoidalCategory
open SheafOfModules (pullback pullbackObjUnitToUnit pullback_η
  pullback_map_braiding_hom_comp_δ free unit freeCofan isColimitFreeCofan)
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} [F.IsContinuous J K]
  {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
  (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj (ringCatSheaf R))

namespace TauCeti.SheafOfModules

variable (I : Type u)

/-- Pullback preserves the tensor product of `N` with a free left factor of any rank, provided that
the unit comparison `φ^*S ⟶ R` becomes invertible after tensoring with `φ^*N`. -/
theorem isIso_pullback_δ_free (N : SheafOfModules.{u} (ringCatSheaf S))
    [IsIso (pullbackObjUnitToUnit φ ▷ (pullback φ).obj N)] :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) (free I) N) := by
  have : IsIso (Functor.OplaxMonoidal.η (pullback φ) ▷ (pullback φ).obj N) := by
    rw [pullback_η φ]
    infer_instance
  exact Functor.OplaxMonoidal.isIso_δ_of_isColimit_left (pullback φ)
    (Discrete.functor (fun _ : I ↦ unit (ringCatSheaf S)))
    (freeCofan I) (isColimitFreeCofan I) N
    (fun _ ↦ (Functor.OplaxMonoidal.isIso_δ_tensorUnit_left_iff (pullback φ) N).2 inferInstance)

/-- Pullback preserves the tensor product of `M` with a free right factor of any rank, provided that
the unit comparison `φ^*S ⟶ R` becomes invertible after tensoring with `φ^*M`. -/
theorem isIso_pullback_δ_free_right (M : SheafOfModules.{u} (ringCatSheaf S))
    [IsIso (pullbackObjUnitToUnit φ ▷ (pullback φ).obj M)] :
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
  [IsIso (pullbackObjUnitToUnit φ ▷ (pullback φ).obj N)]

include P in
/-- Pullback preserves the tensor product of a globally presented left factor with `N`, provided
that the unit comparison `φ^*S ⟶ R` becomes invertible after tensoring with `φ^*N`. -/
theorem isIso_pullback_δ :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) M N) := by
  refine Functor.OplaxMonoidal.isIso_δ_of_isColimit_left (pullback φ) _ _ P.isColimit N ?_
  rintro (_ | _) <;> exact isIso_pullback_δ_free φ _ N

/-- The pullback tensor isomorphism for a globally presented left factor, provided that the unit
comparison `φ^*S ⟶ R` becomes invertible after tensoring on the right with `φ^*N`. -/
def pullbackTensorIso :
    (pullback φ).obj (M ⊗ N) ≅ (pullback φ).obj M ⊗ (pullback φ).obj N :=
  have := P.isIso_pullback_δ φ N
  asIso (Functor.OplaxMonoidal.δ (pullback φ) M N)

/-- The forward map for a presented left factor is the canonical oplax comparison. -/
@[simp]
theorem pullbackTensorIso_hom :
    (P.pullbackTensorIso φ N).hom = Functor.OplaxMonoidal.δ (pullback φ) M N := by
  rw [pullbackTensorIso, asIso_hom]

/-- The inverse map for a presented left factor is the inverse of the canonical oplax comparison. -/
@[simp]
theorem pullbackTensorIso_inv :
    (P.pullbackTensorIso φ N).inv =
      (haveI := P.isIso_pullback_δ φ N; inv (Functor.OplaxMonoidal.δ (pullback φ) M N)) := by
  rw [pullbackTensorIso, asIso_inv]

end Left

section Right

variable {N : SheafOfModules.{u} (ringCatSheaf S)} (P : N.Presentation)
  (M : SheafOfModules.{u} (ringCatSheaf S))
  [IsIso (pullbackObjUnitToUnit φ ▷ (pullback φ).obj M)]

include P in
/-- Pullback preserves the tensor product of `M` with a globally presented right factor, provided
that the unit comparison `φ^*S ⟶ R` becomes invertible after tensoring with `φ^*M`. -/
theorem isIso_pullback_δ_right :
    IsIso (Functor.OplaxMonoidal.δ (pullback φ) M N) := by
  refine Functor.OplaxMonoidal.isIso_δ_of_isColimit_right (pullback φ) _ _ P.isColimit M ?_
  rintro (_ | _) <;> exact isIso_pullback_δ_free_right φ _ M

/-- The pullback tensor isomorphism for a globally presented right factor, provided that the unit
comparison `φ^*S ⟶ R` becomes invertible after tensoring on the right with `φ^*M`. -/
def pullbackTensorIsoRight :
    (pullback φ).obj (M ⊗ N) ≅ (pullback φ).obj M ⊗ (pullback φ).obj N :=
  have := P.isIso_pullback_δ_right φ M
  asIso (Functor.OplaxMonoidal.δ (pullback φ) M N)

/-- The forward map for a presented right factor is the canonical oplax comparison. -/
@[simp]
theorem pullbackTensorIsoRight_hom :
    (P.pullbackTensorIsoRight φ M).hom = Functor.OplaxMonoidal.δ (pullback φ) M N := by
  rw [pullbackTensorIsoRight, asIso_hom]

/-- The inverse map for a presented right factor is the inverse of the canonical oplax
comparison. -/
@[simp]
theorem pullbackTensorIsoRight_inv :
    (P.pullbackTensorIsoRight φ M).inv =
      (haveI := P.isIso_pullback_δ_right φ M; inv (Functor.OplaxMonoidal.δ (pullback φ) M N)) := by
  rw [pullbackTensorIsoRight, asIso_inv]

end Right

end SheafOfModules.Presentation

end
