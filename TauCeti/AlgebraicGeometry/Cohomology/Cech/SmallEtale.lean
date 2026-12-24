/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

/-!
# Singleton Čech exactness on the small étale site of an affine scheme

The passage from Čech complexes on `Spec R`-schemes to the small étale site of `Spec R` does not
depend on the coefficients: for any presheaf of abelian groups on `Spec R`-schemes, exactness of
the singleton Čech complex for `Spec B` over a faithfully flat `B` transfers to the small étale
site (`AlgebraicGeometry.singletonSmallEtaleCech_exactAt_of_algSpec`), and exactness for all such
spectra gives exactness for every affine surjective étale cover
(`AlgebraicGeometry.singletonSmallEtaleCech_exactAt_of_isAffine`).
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe u

variable (R : CommRingCat.{u}) (B : CommAlgCat.{u} R)

local notation "U" => Functor.obj (algSpec R) (op B)

/-- **Transfer of singleton Čech exactness to the small étale site.** For a surjective étale map
`Spec B → Spec R` and a presheaf `G` of abelian groups on `Spec R`-schemes, if the singleton Čech
complex of `G` for `Spec B` is exact in degree `n` whenever `B` is faithfully flat over `R`, then
so is the singleton Čech complex of the restriction of `G` to the small étale site of `Spec R`. -/
theorem singletonSmallEtaleCech_exactAt_of_algSpec (G : (Over (Spec R))ᵒᵖ ⥤ AddCommGrpCat.{u})
    [Etale (Spec.map (CommRingCat.ofHom (algebraMap R B)))]
    [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (n : ℕ)
    (h : ∀ [Module.FaithfullyFlat R B],
      ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj G).ExactAt n) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
      Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
      ((Scheme.Etale.forget (Spec R)).op ⋙ G)).ExactAt n := by
  let U' : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦
    Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  have : Module.FaithfullyFlat R B :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mp
        ⟨inferInstance, inferInstance⟩)
  exact ((Scheme.Etale.forget (Spec R)).exactAt_cechComplexFunctor_obj_comp_iff U'
    G (fun _ _ ↦ inferInstance) n).mpr h

variable {R} in
/-- **Singleton Čech exactness for an intrinsic affine étale cover.** For a presheaf `Q` of
abelian groups on the small étale site of `Spec R`, if the singleton Čech complex of `Q` is exact
in degree `n` for every surjective étale `Spec D → Spec R` given by an `R`-algebra `D`, then it is
exact in degree `n` for every surjective étale `V → Spec R` with `V` affine. -/
theorem singletonSmallEtaleCech_exactAt_of_isAffine (Q : (Spec R).Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (V : (Spec R).Etale) [IsAffine V.left] [Surjective V.hom] (n : ℕ)
    (h : ∀ (D : CommAlgCat.{u} R) [Etale (Spec.map (CommRingCat.ofHom (algebraMap R D)))]
      [Surjective (Spec.map (CommRingCat.ofHom (algebraMap R D)))],
      ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦
        Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R D))))).obj Q).ExactAt n) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ V)).obj Q).ExactAt n := by
  obtain ⟨⟨D⟩, ⟨e⟩⟩ := (essImage_algSpec (G := Over.mk V.hom)).2 ‹_›
  let e₀ : Spec (.of D) ≅ V.left := (Over.forget _).mapIso e
  have hW : Spec.map (CommRingCat.ofHom (algebraMap R D)) = e₀.hom ≫ V.hom :=
    (Over.w e.hom).symm
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R D))) := hW ▸ inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R D))) := hW ▸ inferInstance
  let W := Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R D)))
  let e' : W ≅ V := MorphismProperty.Over.isoMk e₀ hW.symm
  let U₁ : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦ V
  let U₂ : PUnit.{u + 1} → (Spec R).Etale := fun _ ↦ W
  let α : FormalCoproduct.mk _ U₁ ⟶ FormalCoproduct.mk _ U₂ := ⟨id, fun _ ↦ e'.inv⟩
  have hα : IsIso (TauCeti.CategoryTheory.cechComplexMap Q α) :=
    TauCeti.CategoryTheory.isIso_cechComplexMap Q (fun _ : PUnit.{u + 1} ↦ e'.inv)
      fun _ _ ↦ inferInstance
  exact (h D).of_iso (asIso (TauCeti.CategoryTheory.cechComplexMap Q α))

end AlgebraicGeometry
