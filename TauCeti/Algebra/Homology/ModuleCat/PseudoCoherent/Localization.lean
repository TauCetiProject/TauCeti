/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.ModuleCat.PseudoCoherent
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Homology.LinearHomComplex.Cohomology
import TauCeti.Algebra.Homology.LinearHomComplex.Localization

/-!
# Morphisms out of pseudo-coherent objects commute with localization

Let `A` be a commutative ring, `U` a submonoid of `A`, and `u : J ⟶ J'` a chain map of cochain
complexes of `A`-modules which is a localization at `U` in every degree, with `J` bounded below;
for instance the map from a bounded below complex to its localization at `U`. For every
pseudo-coherent object `K` of `D(A)`, composition with `u` is a localization at `U` on morphisms
in the derived category, `Hom_{D(A)}(K, J) ⟶ Hom_{D(A)}(K, J')`
(`TauCeti.DerivedDeRham.IsPseudoCoherent.isLocalizedModule_rightComp_Q_map`). In other words
`Hom_{D(A)}(K, J)_U = Hom_{D(A)}(K, J_U)`. This is the derived form of the fact that `Hom` out of a
finitely presented module commutes with localization; it is the computation behind the
localization of a dualizing complex (Stacks, Lemma 47.15.6 (0A7E)).

Represent `K` by a bounded above complex `P` of finite free modules. Since `P` is K-projective,
morphisms `K ⟶ J` in `D(A)` are morphisms in the homotopy category, the cohomology in degree `0` of
the linear Hom complex `Hom^•(P, J)`, and this cohomology commutes with localization by
`TauCeti.isLocalizedModule_homologyMap_linearHomComplexPostcomp`.
-/

public section

open CategoryTheory DerivedCategory HomotopyCategory

universe w v u

namespace TauCeti.DerivedDeRham.IsPseudoCoherent

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{v} A)] (U : Submonoid A)

/-- **Morphisms out of a pseudo-coherent object commute with localization.** Let `K` be a
pseudo-coherent object of `D(A)` and `u : J ⟶ J'` a chain map which is a localization at `U` in
every degree, with `J` in degrees `≥ a`. Then composition with `u` is a localization at `U`,
from morphisms `K ⟶ J` to morphisms `K ⟶ J'` in the derived category. -/
theorem isLocalizedModule_rightComp_Q_map {K : DerivedCategory (ModuleCat.{v} A)}
    (hK : IsPseudoCoherent A K) {J J' : CochainComplex (ModuleCat.{v} A) ℤ} (u : J ⟶ J')
    (hu : ∀ q, IsLocalizedModule U (u.f q).hom) (a : ℤ) [J.IsStrictlyGE a] :
    IsLocalizedModule U (Linear.rightComp A K (Q.map u)) := by
  obtain ⟨P, b, hP, hterms, ⟨e⟩⟩ := (isPseudoCoherent_iff K).1 hK
  have (i : ℤ) : Projective (P.X i) := by
    have := (hterms i).1
    infer_instance
  have (i : ℤ) : Module.FinitePresentation A (P.X i) := by
    have := (hterms i).1
    have := (hterms i).2
    exact Module.finitePresentation_of_projective _ _
  have := CochainComplex.isKProjective_of_projective P b
  -- Morphisms `Q.obj P ⟶ Q.obj X` are the cohomology in degree `0` of `Hom^•(P, X)`.
  let E (X : CochainComplex (ModuleCat.{v} A) ℤ) :
      (CochainComplex.linearHomComplex A P X).homology 0 ≃ₗ[A] (Q.obj P ⟶ Q.obj X) :=
    linearHomComplexHomologyLinearEquiv A P X 0 ≪≫ₗ
      Linear.homCongr A (Iso.refl _) ((quotient _ _).mapIso ((shiftFunctorZero _ ℤ).app X)) ≪≫ₗ
      LinearEquiv.ofBijective (Qh.mapLinearMap A)
        (CochainComplex.IsKProjective.Qh_map_bijective P ((quotient _ _).obj X)) ≪≫ₗ
      Linear.homCongr A ((quotientCompQhIso _).app P) ((quotientCompQhIso _).app X)
  have hE_def (X : CochainComplex (ModuleCat.{v} A) ℤ)
      (c : (CochainComplex.linearHomComplex A P X).homology 0) :
      E X c = (((quotientCompQhIso _).app P).inv ≫
        Qh.map ((𝟙 _ ≫ linearHomComplexHomologyLinearEquiv A P X 0 c) ≫
          (quotient _ _).map ((shiftFunctorZero _ ℤ).app X).hom)) ≫
        ((quotientCompQhIso _).app X).hom :=
    rfl
  have hE (c : (CochainComplex.linearHomComplex A P J).homology 0) :
      E J' ((HomologicalComplex.homologyMap (linearHomComplexPostcomp A P u) 0).hom c) =
        E J c ≫ Q.map u := by
    rw [hE_def, hE_def, linearHomComplexHomologyLinearEquiv_homologyMap_postcomp]
    simp only [Category.id_comp, Category.assoc]
    simp only [← (quotient _ _).map_comp, Iso.app_hom]
    rw [(shiftFunctorZero _ ℤ).hom.naturality u, ← (quotientCompQhIso _).hom.naturality u]
    simp
  have key : Linear.rightComp A (Q.obj P) (Q.map u) =
      (E J').toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (linearHomComplexPostcomp A P u) 0).hom ∘ₗ
          (E J).symm.toLinearMap := by
    ext f
    obtain ⟨c, rfl⟩ := (E J).surjective f
    simp [hE]
  have := isLocalizedModule_homologyMap_linearHomComplexPostcomp (P := P) U u hu a b 0
  -- Transport along the isomorphism `Q.obj P ≅ K`.
  have hP' : IsLocalizedModule U (Linear.rightComp A (Q.obj P) (Q.map u)) := by
    rw [key]
    infer_instance
  have key' : Linear.rightComp A K (Q.map u) =
      (Linear.homCongr A e (Iso.refl _)).toLinearMap ∘ₗ Linear.rightComp A (Q.obj P) (Q.map u) ∘ₗ
        (Linear.homCongr A e (Iso.refl _)).symm.toLinearMap := by
    ext f
    simp [Linear.homCongr_apply, Linear.homCongr_symm_apply]
  rw [key']
  infer_instance

end TauCeti.DerivedDeRham.IsPseudoCoherent
