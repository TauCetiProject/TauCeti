/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.LinearHomComplex.Cohomology

/-!
# The linear Hom complex out of a K-projective complex

If `K` is a K-projective cochain complex, then the linear Hom complex `Hom^•(K, -)` sends
quasi-isomorphisms to quasi-isomorphisms (`TauCeti.quasiIso_linearHomComplexPostcomp`): in degree
`n` its cohomology is the group of morphisms `K ⟶ L⟦n⟧` in the homotopy category, which are the
morphisms `K ⟶ L⟦n⟧` in the derived category since `K` is K-projective. The counterpart for
K-injective complexes is in `TauCeti.Algebra.Homology.LinearHomComplex.KInjective`.
-/

public section

open CategoryTheory DerivedCategory

universe w v u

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
  have hs : IsIso (Qh.map ((HomotopyCategory.quotient C _).map (s⟦n⟧'))) := by
    rw [isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff]
    infer_instance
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

end TauCeti
