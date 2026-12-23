/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import Mathlib.Data.DFinsupp.WellFounded
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# The abelian category of coherent sheaves

On a locally Noetherian scheme `X`, finitely presented sheaves are the coherent sheaves, and they
form an abelian category whose inclusion into all sheaves of modules is exact
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.toModules`). When `X` is Noetherian, this file
shows that every coherent sheaf is a Noetherian object of this category: every ascending chain of
coherent subsheaves of a coherent sheaf `F` is eventually constant
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isNoetherianObject`).

A coherent subsheaf `A` of `F` is determined, among the coherent subsheaves containing it, by the
submodules of sections `Γ(A, Uᵢ) ⊆ Γ(F, Uᵢ)` over the members of an affine open cover
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.eq_of_le_of_forall_sectionsSubmodule_le`). For
a finite cover, this embeds the coherent subsheaves of `F` strictly monotonically in a finite
product of lattices of submodules of the finitely generated modules `Γ(F, Uᵢ)` over the Noetherian
rings `Γ(X, Uᵢ)`.

The objects are not Artinian in general: on an integral curve, `𝒪_X` contains the infinite
descending chain of the powers of the ideal sheaf of a closed point.

## References

* [The Stacks Project, Lemma 30.10.1](https://stacks.math.columbia.edu/tag/01Y8).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

section Inclusion

variable (X : Scheme.{u})

/-- The inclusion of finitely presented sheaves into the category `X.Modules` of all sheaves of
modules on the scheme `X`. Its values are the underlying sheaves, as objects of `X.Modules`, to
which the constructions for sheaves of modules on schemes apply. -/
def toModules : FinitelyPresentedSheaf X ⥤ X.Modules :=
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι

variable {X}

/-- The value of `toModules` is the underlying sheaf. -/
lemma toModules_obj (F : FinitelyPresentedSheaf X) : (toModules X).obj F = F.obj :=
  (rfl)

instance : (toModules X).Full :=
  inferInstanceAs (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι.Full

instance : (toModules X).Faithful :=
  inferInstanceAs (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι.Faithful

/-- The underlying sheaf of a finitely presented sheaf is finitely presented. -/
instance (F : FinitelyPresentedSheaf X) : ((toModules X).obj F).IsFinitePresentation :=
  F.property

/-- The finitely presented sheaves on `X` form a category in `Type (u + 1)`, so it is essentially
small one universe up. This is what its Grothendieck groups need. -/
instance : EssentiallySmall.{u + 1} (FinitelyPresentedSheaf X) :=
  essentiallySmallSelf.{u + 1, u, u + 1} _

end Inclusion

variable {X : Scheme.{u}} {F : FinitelyPresentedSheaf X}

/-- The sections over an open `U` of a subobject `A` of `F`, as a submodule of
`Γ(F, U)`. -/
noncomputable def sectionsSubmodule (A : Subobject F) (U : X.Opens) :
    Submodule Γ(X, U) Γ((toModules X).obj F, U) :=
  LinearMap.range (((toModules X).map A.arrow).appₗ U)

/-- A section of `F` lies in `sectionsSubmodule A U` exactly when it is the image of a section of
the subsheaf `A`. -/
@[simp]
theorem mem_sectionsSubmodule_iff {A : Subobject F} {U : X.Opens}
    {s : Γ((toModules X).obj F, U)} :
    s ∈ sectionsSubmodule A U ↔ ∃ a, ((toModules X).map A.arrow).app U a = s := by
  simp [sectionsSubmodule]

/-- The sections of a larger coherent subsheaf contain those of a smaller one. -/
theorem sectionsSubmodule_mono (U : X.Opens) :
    Monotone fun A : Subobject F ↦ sectionsSubmodule A U := by
  intro A B hAB
  simp only [sectionsSubmodule]
  rw [← Subobject.ofLE_arrow hAB, Functor.map_comp, Scheme.Modules.Hom.appₗ_comp]
  exact LinearMap.range_comp_le_range _ _

instance : (toModules X).Additive :=
  inferInstanceAs (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι.Additive

variable [IsLocallyNoetherian X]

/-- Kernels of morphisms of coherent sheaves on a locally Noetherian scheme are computed in the
category of all sheaves of modules. -/
instance : PreservesFiniteLimits (toModules X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι)

/-- Cokernels of morphisms of coherent sheaves on a locally Noetherian scheme are computed in the
category of all sheaves of modules. -/
instance : PreservesFiniteColimits (toModules X) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι)

/-- A coherent subsheaf `A` of `F` is equal to a larger one `B` when the sections of `B` over the
members of an affine open cover are sections of `A`. -/
theorem eq_of_le_of_forall_sectionsSubmodule_le {ι : Type*} {U : ι → X.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤) {A B : Subobject F} (hAB : A ≤ B)
    (h : ∀ i, sectionsSubmodule B (U i) ≤ sectionsSubmodule A (U i)) : A = B := by
  let j := Subobject.ofLE A B hAB
  have : IsIso ((toModules X).map j) :=
    Scheme.Modules.Hom.isIso_of_bijective_app _ hU hcover fun i ↦ by
      refine ⟨Scheme.Modules.Hom.app_injective_of_mono _ _, fun s ↦ ?_⟩
      obtain ⟨a, ha⟩ := mem_sectionsSubmodule_iff.1 (h i (mem_sectionsSubmodule_iff.2 ⟨s, rfl⟩))
      refine ⟨a, ((toModules X).map B.arrow).app_injective_of_mono _ ?_⟩
      rw [← ha, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, ← Functor.map_comp,
        Subobject.ofLE_arrow]
  have : IsIso j := isIso_of_reflects_iso j (toModules X)
  exact le_antisymm hAB (Subobject.le_of_comm (inv j) (by simp [j]))

/-- **Coherent sheaves on a Noetherian scheme are Noetherian objects**: every ascending chain of
coherent subsheaves of a coherent sheaf is eventually constant. -/
instance isNoetherianObject [CompactSpace X] (F : FinitelyPresentedSheaf X) :
    IsNoetherianObject F := by
  obtain ⟨s, hs, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens (X := X) (U := ⊤) |>.1
    isCompact_univ
  have : Finite s := hs
  have (U : s) : IsNoetherian Γ(X, U.val) Γ((toModules X).obj F, U.val) := by
    have := IsLocallyNoetherian.component_noetherian U.val
    have := ((toModules X).obj F).finite_sections_of_isAffineOpen U.val U.val.property
    infer_instance
  let f (A : Subobject F) : ∀ U : s, (Submodule Γ(X, U.val) Γ((toModules X).obj F, U.val))ᵒᵈ :=
    fun U ↦ OrderDual.toDual (sectionsSubmodule A U.val)
  refine ⟨⟨(Subrelation.wf (fun {A B} (hAB : B < A) ↦ ?_)
    (InvImage.wf f wellFounded_lt)).apply⟩⟩
  refine lt_of_le_not_ge (fun U ↦ sectionsSubmodule_mono _ hAB.le) fun h ↦ hAB.ne ?_
  exact eq_of_le_of_forall_sectionsSubmodule_le (U := fun U : s ↦ U.val.val)
    (fun U ↦ U.val.property) (by rw [hcover, iSup_subtype]) hAB.le h

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
