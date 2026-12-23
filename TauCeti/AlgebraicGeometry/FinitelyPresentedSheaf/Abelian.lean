/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import Mathlib.Data.DFinsupp.WellFounded
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

/-!
# The abelian category of coherent sheaves

On a locally Noetherian scheme `X`, finitely presented sheaves are the coherent sheaves, and they
form an abelian category whose inclusion into all sheaves of modules is exact
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.toModules`). When `X` is Noetherian, this file
shows that every coherent sheaf is a Noetherian object of this category: every ascending chain of
coherent subsheaves of a coherent sheaf `F` is eventually constant
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isNoetherianObject`).

Coherent subsheaves `A` of `F` compare by their submodules of sections `Γ(A, Uᵢ) ⊆ Γ(F, Uᵢ)`
(`CategoryTheory.Subobject.sectionsSubmodule`) over the members of an affine open cover
(`CategoryTheory.Subobject.le_iff_forall_sectionsSubmodule_le`). For a finite cover, this embeds the
ordered set of coherent subsheaves of `F` in a finite product of lattices of submodules of the
finitely generated modules `Γ(F, Uᵢ)` over the Noetherian rings `Γ(X, Uᵢ)`.

The objects are not Artinian in general: on an integral curve, `𝒪_X` contains the infinite
descending chain of the powers of the ideal sheaf of a closed point.

## References

* [The Stacks Project, Lemma 30.10.1](https://stacks.math.columbia.edu/tag/01Y8).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

namespace CategoryTheory.Subobject

variable {X : Scheme.{u}} {F : FinitelyPresentedSheaf X}

/-- The sections over an open `U` of a subobject `A` of `F`, as a submodule of
`Γ(F, U)`. -/
noncomputable def sectionsSubmodule (A : Subobject F) (U : X.Opens) :
    Submodule Γ(X, U) Γ((toModules X).obj F, U) :=
  LinearMap.range (((toModules X).map A.arrow).appₗ U)

/-- A section of `F` lies in `A.sectionsSubmodule U` exactly when it is the image of a section of
the subsheaf `A`. -/
@[simp]
theorem mem_sectionsSubmodule_iff {A : Subobject F} {U : X.Opens}
    {s : Γ((toModules X).obj F, U)} :
    s ∈ A.sectionsSubmodule U ↔ ∃ a, ((toModules X).map A.arrow).app U a = s := by
  simp [sectionsSubmodule]

/-- The sections of a larger coherent subsheaf contain those of a smaller one. -/
theorem sectionsSubmodule_mono {A B : Subobject F} (hAB : A ≤ B) (U : X.Opens) :
    A.sectionsSubmodule U ≤ B.sectionsSubmodule U := by
  simp only [sectionsSubmodule]
  rw [← ofLE_arrow hAB, Functor.map_comp, Scheme.Modules.Hom.appₗ_comp]
  exact LinearMap.range_comp_le_range _ _

end CategoryTheory.Subobject

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable {X : Scheme.{u}} {F : FinitelyPresentedSheaf X}

variable [IsLocallyNoetherian X]

/-- Kernels of morphisms of coherent sheaves on a locally Noetherian scheme are computed in the
category of all sheaves of modules. -/
instance : PreservesFiniteLimits (toModules X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι)

/-- Cokernels of morphisms of coherent sheaves on a locally Noetherian scheme are computed in the
category of all sheaves of modules. -/
instance : PreservesFiniteColimits (toModules X) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.isFinitePresentation X.ringCatSheaf).ι)

/-- **Coherent subsheaves compare by their sections over an affine open cover**: `A ≤ B` exactly
when the sections of `A` over each member of the cover are sections of `B`. -/
theorem _root_.CategoryTheory.Subobject.le_iff_forall_sectionsSubmodule_le {ι : Type*}
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤) {A B : Subobject F} :
    A ≤ B ↔ ∀ i, A.sectionsSubmodule (U i) ≤ B.sectionsSubmodule (U i) := by
  refine ⟨fun h i ↦ Subobject.sectionsSubmodule_mono h (U i), fun h ↦ ?_⟩
  obtain ⟨l, hl⟩ := Scheme.Modules.exists_comp_eq_of_forall_range_app_subset
    ((toModules X).map B.arrow) ((toModules X).map A.arrow) hU hcover fun i ↦ by
      rintro _ ⟨s, rfl⟩
      exact Subobject.mem_sectionsSubmodule_iff.1
        (h i (Subobject.mem_sectionsSubmodule_iff.2 ⟨s, rfl⟩))
  exact Subobject.le_of_comm ((toModules X).preimage l) ((toModules X).map_injective (by simp [hl]))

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
  let f (A : Subobject F) (U : s) : (Submodule Γ(X, U.val) Γ((toModules X).obj F, U.val))ᵒᵈ :=
    OrderDual.toDual (A.sectionsSubmodule U.val)
  have hle {A B : Subobject F} : A ≤ B ↔ f B ≤ f A :=
    Subobject.le_iff_forall_sectionsSubmodule_le (U := fun U : s ↦ U.val.val)
      (fun U ↦ U.val.property) (by rw [hcover, iSup_subtype])
  have hf : StrictAnti f := fun _ _ hAB ↦ lt_of_le_not_ge (hle.1 hAB.le) (hAB.not_ge ∘ hle.2)
  exact ⟨hf.wellFoundedGT⟩

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
