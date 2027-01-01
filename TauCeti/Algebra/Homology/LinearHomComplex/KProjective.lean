/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.LinearHomComplex.Cohomology
import TauCeti.Algebra.Homology.DerivedCategory.KInjective

/-!
# The linear Hom complex out of a K-projective complex

If `K` is a K-projective cochain complex, then the linear Hom complex `Hom^•(K, -)` sends
quasi-isomorphisms to quasi-isomorphisms (`TauCeti.quasiIso_linearHomComplexPostcomp`): in degree
`n` its cohomology is the group of morphisms `K ⟶ L⟦n⟧` in the homotopy category, which are the
morphisms `K ⟶ L⟦n⟧` in the derived category since `K` is K-projective. The counterpart for
K-injective complexes is in `TauCeti.Algebra.Homology.LinearHomComplex.KInjective`.

In degree `0` this identifies the cohomology of `Hom^•(K, L)` with the morphisms `K ⟶ L` in the
derived category (`TauCeti.linearHomComplexHomologyZeroLinearEquivQ`), compatibly with
postcomposition (`TauCeti.linearHomComplexHomologyZeroLinearEquivQ_homologyMap_postcomp`).
-/

public section

open CategoryTheory DerivedCategory

universe t w v u

namespace TauCeti

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

/-- Postcomposition with a quasi-isomorphism `s : L ⟶ L'` induces a quasi-isomorphism
`Hom^•(K, L) ⟶ Hom^•(K, L')` of linear Hom complexes out of a K-projective complex `K`. This is the
counterpart of `TauCeti.quasiIso_linearHomComplexPrecomp`. -/
theorem quasiIso_linearHomComplexPostcomp (K : CochainComplex C ℤ) [K.IsKProjective]
    {L L' : CochainComplex C ℤ} (s : L ⟶ L') [QuasiIso s] :
    QuasiIso (linearHomComplexPostcomp R K s) := by
  let := HasDerivedCategory.standard C
  rw [quasiIso_iff]
  intro n
  have hs : IsIso (Qh.map ((HomotopyCategory.quotient C _).map (s⟦n⟧'))) :=
    (isIso_Qh_map_quotient_map_iff_quasiIso _).2 inferInstance
  set σ := (HomotopyCategory.quotient C _).map (s⟦n⟧')
  -- Postcomposition with `σ` is bijective on morphisms from `K` in the homotopy category, as it
  -- becomes postcomposition with an isomorphism in the derived category.
  have hpost : Function.Bijective fun f : (HomotopyCategory.quotient C _).obj K ⟶ _ ↦ f ≫ σ := by
    rw [← (CochainComplex.IsKProjective.Qh_map_bijective K _).of_comp_iff']
    convert ((Iso.refl _).homCongr (asIso (Qh.map σ))).bijective.comp
      (CochainComplex.IsKProjective.Qh_map_bijective K _) using 1
    ext f
    simp
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have h : ⇑(HomologicalComplex.homologyMap (linearHomComplexPostcomp R K s) n).hom =
      (linearHomComplexHomologyLinearEquiv R K L' n).symm ∘
        (fun f ↦ f ≫ σ) ∘ linearHomComplexHomologyLinearEquiv R K L n := by
    ext z
    simp [σ, ← linearHomComplexHomologyLinearEquiv_homologyMap_postcomp]
  rw [h]
  exact (linearHomComplexHomologyLinearEquiv R K L' n).symm.bijective.comp
    (hpost.comp (linearHomComplexHomologyLinearEquiv R K L n).bijective)

section DerivedCategory

variable [HasDerivedCategory.{t} C] (K : CochainComplex C ℤ) [K.IsKProjective]

/-- For a K-projective complex `K`, the cohomology in degree `0` of the linear Hom complex
`Hom^•(K, L)` is the `R`-module of morphisms `K ⟶ L` in the derived category. -/
noncomputable def linearHomComplexHomologyZeroLinearEquivQ (L : CochainComplex C ℤ) :
    (CochainComplex.linearHomComplex R K L).homology 0 ≃ₗ[R] (Q.obj K ⟶ Q.obj L) :=
  linearHomComplexHomologyLinearEquiv R K L 0 ≪≫ₗ
    Linear.homCongr R (Iso.refl _)
      ((HomotopyCategory.quotient _ _).mapIso ((shiftFunctorZero _ ℤ).app L)) ≪≫ₗ
    LinearEquiv.ofBijective (Qh.mapLinearMap R) (by
      rw [Functor.coe_mapLinearMap]
      exact CochainComplex.IsKProjective.Qh_map_bijective K
        ((HomotopyCategory.quotient _ _).obj L)) ≪≫ₗ
    Linear.homCongr R ((quotientCompQhIso C).app K) ((quotientCompQhIso C).app L)

/-- The morphism `K ⟶ L` in the derived category given by a degree-`0` cohomology class of
`Hom^•(K, L)` is the image under `Qh` of the corresponding morphism in the homotopy category. -/
theorem linearHomComplexHomologyZeroLinearEquivQ_apply (L : CochainComplex C ℤ)
    (c : (CochainComplex.linearHomComplex R K L).homology 0) :
    linearHomComplexHomologyZeroLinearEquivQ R K L c =
      (quotientCompQhIso C).inv.app K ≫
        Qh.map (linearHomComplexHomologyLinearEquiv R K L 0 c ≫
          (HomotopyCategory.quotient _ _).map ((shiftFunctorZero _ ℤ).hom.app L)) ≫
        (quotientCompQhIso C).hom.app L := by
  simp only [linearHomComplexHomologyZeroLinearEquivQ, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, Functor.mapIso_hom, Iso.app_hom,
    Iso.app_inv]
  rw [LinearEquiv.ofBijective_apply, Functor.coe_mapLinearMap, Category.assoc]

/-- The identification of the degree-`0` cohomology of `Hom^•(K, -)` with morphisms out of `K` in
the derived category sends postcomposition by a chain map `g` to composition with `Q.map g`. -/
theorem linearHomComplexHomologyZeroLinearEquivQ_homologyMap_postcomp {L L' : CochainComplex C ℤ}
    (g : L ⟶ L') (c : (CochainComplex.linearHomComplex R K L).homology 0) :
    linearHomComplexHomologyZeroLinearEquivQ R K L'
        ((HomologicalComplex.homologyMap (linearHomComplexPostcomp R K g) 0).hom c) =
      linearHomComplexHomologyZeroLinearEquivQ R K L c ≫ Q.map g := by
  rw [linearHomComplexHomologyZeroLinearEquivQ_apply,
    linearHomComplexHomologyZeroLinearEquivQ_apply,
    linearHomComplexHomologyLinearEquiv_homologyMap_postcomp]
  simp only [Category.assoc, ← (HomotopyCategory.quotient _ _).map_comp]
  rw [(shiftFunctorZero _ ℤ).hom.naturality g, ← (quotientCompQhIso C).hom.naturality g]
  simp

end DerivedCategory

end TauCeti
