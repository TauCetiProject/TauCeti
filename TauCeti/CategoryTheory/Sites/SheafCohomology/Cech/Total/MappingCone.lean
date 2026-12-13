/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.CohomologyPresheaves

/-!
# Mapping cones and Čech hypercohomology

Let `α : P ⟶ Q` be a morphism of presheaves of integer-graded complexes, and let `cone α` be its
objectwise mapping cone `X ↦ mappingCone (α.app X)` (`CategoryTheory.NatTrans.mappingConeFunctor`).
If `cone α` has zero Čech hypercohomology in every degree, then `α` induces isomorphisms on Čech
hypercohomology in every degree
(`TauCeti.CategoryTheory.isIso_cechHypercohomology_map_of_isZero_mappingConeFunctor`), provided
the values of `P` vanish below a common degree. This is how a morphism is shown to induce
isomorphisms on Čech hypercohomology by a vanishing statement, for instance from the vanishing of
the stalks of its mapping cone.

The objectwise sequence `0 ⟶ Q ⟶ cone α ⟶ P⟦1⟧ ⟶ 0` is split in each degree
(`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`), so it has a long exact sequence
of Čech hypercohomology, and its connecting maps `Hⁿ(P⟦1⟧) ⟶ Hⁿ⁺¹(Q)` are isomorphisms
(`TauCeti.CategoryTheory.isIso_cechHypercohomologyδ_of_isZero`). The same holds for the sequence
`0 ⟶ P ⟶ cone (𝟙 P) ⟶ P⟦1⟧ ⟶ 0` of the identity, whose middle term is objectwise acyclic and
bounded below, hence has zero hypercohomology
(`TauCeti.CategoryTheory.isZero_cechHypercohomology_obj_of_isZero_cechCohomology`). The square
`(𝟙 P, α)` maps the second sequence to the first, with the identity of `P⟦1⟧` on the right, so by
naturality of the connecting maps `Hⁿ⁺¹(α)` is the composite of the inverse of one connecting
isomorphism with the other. No sign has to be identified.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A]
  [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i)) [HasColimitsOfShape J A]
  [HasExactColimitsOfShape J A]
  [∀ (j : J) (n : ℕ), HasExactLimitsOfShape (Discrete (Fin (n + 1) → (E j).I)) A]

/-- The mapping cone `X ↦ mappingCone (𝟙 (P.obj X))` of the identity of a presheaf of complexes
whose values vanish below a common degree has zero Čech hypercohomology in every degree: its
cohomology presheaves are zero. -/
private lemma isZero_cechHypercohomology_obj_mappingConeFunctor_id
    (P : Cᵒᵖ ⥤ CochainComplex A ℤ) (b : ℤ) (hP : ∀ X q, q < b → IsZero ((P.obj X).X q)) (n : ℤ) :
    IsZero ((cechHypercohomology A E hE n).obj (NatTrans.mappingConeFunctor (𝟙 P))) := by
  refine isZero_cechHypercohomology_obj_of_isZero_cechCohomology E hE _ (b - 1)
    (fun X q hq ↦ (CochainComplex.mappingCone.isZero_X_iff _ q).2
      ⟨hP X _ (by omega), hP X _ (by omega)⟩) (fun q m ↦ Functor.map_isZero _ ?_) n
  refine Functor.isZero _ fun X ↦ ?_
  exact ((CochainComplex.quasiIso_iff_acyclic_mappingCone (𝟙 (P.obj X))).1 inferInstance
    q).isZero_homology

/-- **Čech hypercohomology inverts morphisms with acyclic cones.** Let `α : P ⟶ Q` be a morphism
of presheaves of complexes, where the values of `P` vanish below a common degree `b`. If the
objectwise mapping cone of `α` has zero Čech hypercohomology in every degree, then `α` induces
isomorphisms on Čech hypercohomology in every degree, for any system of families with exact
colimits, provided products of the Čech shapes are exact in the coefficient category. -/
theorem isIso_cechHypercohomology_map_of_isZero_mappingConeFunctor
    {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) (b : ℤ)
    (hP : ∀ X q, q < b → IsZero ((P.obj X).X q))
    (h : ∀ n, IsZero ((cechHypercohomology A E hE n).obj (NatTrans.mappingConeFunctor α)))
    (n : ℤ) : IsIso ((cechHypercohomology A E hE n).map α) := by
  -- the square `(𝟙 P, α)` induces a map of mapping cones
  have hψ (X Y : Cᵒᵖ) (f : X ⟶ Y) :
      CochainComplex.mappingCone.map (𝟙 (P.obj X)) (𝟙 (P.obj Y)) (P.map f) (P.map f) (by simp) ≫
        CochainComplex.mappingCone.map (𝟙 (P.obj Y)) (α.app Y) (𝟙 _) (α.app Y) (by simp) =
      CochainComplex.mappingCone.map (𝟙 (P.obj X)) (α.app X) (𝟙 _) (α.app X) (by simp) ≫
        CochainComplex.mappingCone.map (α.app X) (α.app Y) (P.map f) (Q.map f)
          (α.naturality f).symm := by
    rw [← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
    congr 1 <;> simp
  let ψ : NatTrans.mappingConeFunctor (𝟙 P) ⟶ NatTrans.mappingConeFunctor α :=
    { app X := CochainComplex.mappingCone.map _ _ (𝟙 _) (α.app X) (by simp)
      naturality X Y f := hψ X Y f }
  -- and a map from the cone sequence of `𝟙 P` to that of `α`, the identity on `P⟦1⟧`
  let φ : NatTrans.mappingConeInrShortComplex (𝟙 P) ⟶ NatTrans.mappingConeInrShortComplex α :=
    { τ₁ := α
      τ₂ := ψ
      τ₃ := 𝟙 _
      comm₁₂ := by
        ext X : 2
        exact (CochainComplex.mappingCone.triangleMap _ _ _ _ (by simp)).comm₂.symm
      comm₂₃ := by
        ext X : 2
        -- `(𝟙 _)⟦1⟧'` is the identity of `P.obj X⟦1⟧`, the component of `𝟙 (P ⋙ shift)` at `X`
        exact (CochainComplex.mappingCone.triangleMap (𝟙 (P.obj X)) (α.app X) (𝟙 _) (α.app X)
          (by simp)).comm₃.symm.trans ((CochainComplex.mappingCone.triangle (𝟙 (P.obj X))).mor₃ ≫=
            (shiftFunctor (CochainComplex A ℤ) (1 : ℤ)).map_id (P.obj X)) }
  have hS (T : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ)) (hT : T.ShortExact) (j : J) :
      (T.map (cechTotalComplexFunctor (E j).obj)).ShortExact :=
    shortExact_map_cechTotalComplexFunctor _ _ fun _ _ ↦ hT.map_of_exact _
  have hS₁ := hS _ (NatTrans.shortExact_mappingConeInrShortComplex (𝟙 P))
  have hS₂ := hS _ (NatTrans.shortExact_mappingConeInrShortComplex α)
  -- both connecting maps `Hⁿ⁻¹(P⟦1⟧) ⟶ Hⁿ` are isomorphisms, and they are related by `α`
  have h₁ := isIso_cechHypercohomologyδ_of_isZero E hE hS₁
    (isZero_cechHypercohomology_obj_mappingConeFunctor_id E hE P b hP) (n - 1) n (by omega)
  have h₂ := isIso_cechHypercohomologyδ_of_isZero E hE hS₂ h (n - 1) n (by omega)
  have hτ₃ : (cechHypercohomology A E hE (n - 1)).map φ.τ₃ = 𝟙 _ :=
    (cechHypercohomology A E hE (n - 1)).map_id _
  have hnat := cechHypercohomologyδ_naturality E hE hS₁ hS₂ φ (n - 1) n (by omega)
  -- the instances are passed explicitly: `φ.τ₁` is `α`, but typed between the first terms of the
  -- two cone sequences, which instance search does not unfold
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h₁ h₂
    (hnat.trans ((hτ₃ =≫ _).trans (Category.id_comp _)))

end TauCeti.CategoryTheory
