/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Functoriality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Injective
import TauCeti.CategoryTheory.EssentialImage
import TauCeti.CategoryTheory.ObjectProperty.Equivalence

/-!
# Faithfully flat maps of Tannakian groups

Let `K` be a field, and let `ω : C ⥤ ModuleCat K` and `ω' : D ⥤ ModuleCat K` be fibre functors of
rigid neutral Tannakian categories, with reconstructed commutative Hopf algebras
`B = ω.ReconstructionCoalgebra` and `B' = ω'.ReconstructionCoalgebra`. A lax monoidal functor
`U : C ⥤ D` with a monoidal isomorphism `α : U ⋙ ω' ≅ ω` induces the map of Hopf algebras
`ω.reconstructionBialgHom U α : B → B'`, that is, a homomorphism of affine group schemes
`Spec B' → Spec B` from the group of `D` to the group of `C`.

This file proves the criterion of Deligne and Milne for this homomorphism to be faithfully flat,
that is, a quotient map of affine group schemes: `U` is full and its essential image is closed under
subobjects. The functor `U` is always faithful, since `U ⋙ ω'` is isomorphic to the faithful
functor `ω` (`CategoryTheory.Functor.Faithful.of_comp_iso`), so the condition says that `U` is fully
faithful and that every subobject of an object `U X` is isomorphic to `U Y` for a subobject `Y` of
`X`.

Under the reconstruction equivalences `U` becomes corestriction of finite comodules along
`B → B'` (`CategoryTheory.Functor.compToReconstructionComoduleIso`), so the condition on `U` is the
same condition on corestriction. For corestriction it says that `B → B'` is injective
(`CoalgHom.injective_iff_full_and_isClosedUnderSubobjects_essImage`), and an injective map of
commutative Hopf algebras over a field is faithfully flat
(`CommHopfAlgCat.Hom.faithfullyFlat_iff_injective`).

## Main results

* `CategoryTheory.Functor.reconstructionBialgHom_injective_iff`: the map of Hopf algebras is
  injective exactly when `U` is full with essential image closed under subobjects.
* `CategoryTheory.Functor.flat_and_surjective_hopfSpec_map_reconstructionBialgHom_iff`: the
  criterion for a faithfully flat homomorphism of affine group schemes.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.21(a).
-/

public section

open CategoryTheory Limits TauCeti

universe w₁ w₂ v₁ v₂ u

namespace CategoryTheory.Functor

variable {K : Type u} [Field K]
  {C : Type v₁} [Category.{w₁} C] [EssentiallySmall.{u} C] [Abelian C]
  (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
  [MonoidalCategory C] [BraidedCategory C] [ω.Braided] [LeftRigidCategory C]
  {D : Type v₂} [Category.{w₂} D] [EssentiallySmall.{u} D] [Abelian D]
  {ω' : D ⥤ ModuleCat.{u} K} [ω'.Additive] [PreservesFiniteLimits ω']
  [ω'.PreservesEpimorphisms] [∀ X, Module.Finite K (ω'.obj X)]
  [CategoryTheory.Linear K D] [ω'.Linear K] [ω'.Faithful]
  [MonoidalCategory D] [BraidedCategory D] [ω'.Braided] [LeftRigidCategory D]
  (U : C ⥤ D) (α : U ⋙ ω' ≅ ω) [U.LaxMonoidal] [NatTrans.IsMonoidal α.hom]

/-- **The criterion for injectivity.** The map of Hopf algebras induced by `U` is injective exactly
when `U` is full and its essential image is closed under subobjects. -/
theorem reconstructionBialgHom_injective_iff :
    Function.Injective (ω.reconstructionBialgHom U α) ↔
      U.Full ∧ U.essImage.IsClosedUnderSubobjects := by
  let E := ω.reconstructionEquivalence
  let E' := ω'.reconstructionEquivalence
  let F := FGComoduleCat.corestrict (ω.reconstructionBialgHom U α).toCoalgHom
  -- The functors of `E` and `E'` are `ω.toReconstructionComodule` and
  -- `ω'.toReconstructionComodule`, so `e` is the comparison of `U` with corestriction.
  let e : U ⋙ E'.functor ≅ E.functor ⋙ F := ω.compToReconstructionComoduleIso U α
  have hF : F.essImage = U.essImage.inverseImage E'.inverse := by
    rw [← essImage_comp_of_essSurj (F := E.functor) (G := F), ← essImage_eq_of_natIso e,
      essImage_comp_equivalence_functor]
  have hU : U.essImage = F.essImage.inverseImage E'.functor := by
    rw [hF, ObjectProperty.inverseImage_functor_inverseImage_inverse]
  refine (CoalgHom.injective_iff_full_and_isClosedUnderSubobjects_essImage.{u, u, u, u}
    (ω.reconstructionBialgHom U α).toCoalgHom).trans (and_congr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · -- `U ⋙ E'.functor` is isomorphic to `E.functor ⋙ F`, which is full.
    exact Full.of_comp_faithful_iso e
  · -- `F` is isomorphic to `E.inverse ⋙ U ⋙ E'.functor`.
    exact Full.of_iso (Iso.inverseCompIso e)
  · rw [hU]
    infer_instance
  · rw [hF]
    infer_instance

open AlgebraicGeometry in
/-- **The criterion for a faithfully flat map.** The homomorphism `Spec B' → Spec B` of affine group
schemes induced by `U` is flat and surjective, that is, faithfully flat, exactly when `U` is full
and its essential image is closed under subobjects (Deligne–Milne, Proposition 2.21(a)). The functor
`U` is always faithful. -/
theorem flat_and_surjective_hopfSpec_map_reconstructionBialgHom_iff :
    Flat ((hopfSpec (CommRingCat.of K)).map
        (CommHopfAlgCat.ofHom (ω.reconstructionBialgHom U α)).op).hom.hom.left ∧
      Surjective ((hopfSpec (CommRingCat.of K)).map
        (CommHopfAlgCat.ofHom (ω.reconstructionBialgHom U α)).op).hom.hom.left ↔
      U.Full ∧ U.essImage.IsClosedUnderSubobjects :=
  CommHopfAlgCat.flat_and_surjective_hopfSpec_map_iff.trans <|
    (CommHopfAlgCat.Hom.faithfullyFlat_iff_injective _).trans
      (ω.reconstructionBialgHom_injective_iff U α)

end CategoryTheory.Functor
