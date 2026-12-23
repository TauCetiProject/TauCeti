/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Additivity of relative chains

A family of maps of pairs of simplicial sets `f i : P i ⟶ Q` may jointly biject the relative
simplices: every simplex of `Q` outside its subspace comes from exactly one simplex of exactly one
of the `P i` outside its subspace. This happens when `Q` is obtained from its subspace by attaching
the `P i` along theirs. The relative chain complex of `Q` is then the coproduct of those of the
`P i`, and so is the relative homology when coproducts are exact.

For a family with one member this is the criterion
`SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv` behind excision.

## Main declarations

* `SSetPair.isColimitChainComplexCofan`: the relative chains of `Q` are the coproduct of the
  relative chains of the `P i`.
* `SSetPair.isColimitHomologyCofan`: the same for relative homology.
* `SSetPair.isZero_homology_of_relativeSimplex_equiv`: the relative homology of `Q` vanishes in a
  degree in which that of every `P i` does.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Proposition 2.22 and Corollary 2.25.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace SSetPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

/-- A relative chain given by a simplex of the subspace vanishes. -/
@[reassoc]
lemma ιChainComplex_hom_app_chainComplexπ_f (P : SSetPair.{w}) (R : C) {n : ℕ}
    (a : P.left _⦋n⦌) :
    P.right.ιChainComplex (P.hom.app (op ⦋n⦌) a) ≫ (P.chainComplexπ R).f n = 0 := by
  rw [← SSet.ι_chainComplexMap_f, Category.assoc, P.chainComplex_condition_f, comp_zero]

/-- The map of relative chains induced by a map of pairs sends the class of a simplex to the class
of its image. -/
@[reassoc]
lemma ιChainComplex_chainComplexπ_f_chainComplexMap_f {P Q : SSetPair.{w}} (f : P ⟶ Q) (R : C)
    {n : ℕ} (x : P.right _⦋n⦌) :
    P.right.ιChainComplex x ≫ (P.chainComplexπ R).f n ≫ (chainComplexMap f R).f n =
      Q.right.ιChainComplex (f.right.app (op ⦋n⦌) x) ≫ (Q.chainComplexπ R).f n := by
  rw [← HomologicalComplex.comp_f, ← chainComplexπ_naturality, HomologicalComplex.comp_f,
    SSet.ι_chainComplexMap_f_assoc]

section Chains

variable {ι : Type*} {P : ι → SSetPair.{w}} {Q : SSetPair.{w}} (f : ∀ i, P i ⟶ Q) (R : C)
  (e : ∀ n, (Σ i, (P i).RelativeSimplex n) ≃ Q.RelativeSimplex n)

/-- The value on a simplex of `Q` of the map out of the relative `n`-chains of `Q` given by a
family of maps out of the relative `n`-chains of the `P i`. -/
private def chainComplexXDescAux (n : ℕ) {T : C} (s : ∀ i, ((P i).chainComplex R).X n ⟶ T)
    (p : Σ i, (P i).RelativeSimplex n) : R ⟶ T :=
  (P p.1).right.ιChainComplex p.2.val ≫ ((P p.1).chainComplexπ R).f n ≫ s p.1

open Classical in
/-- The map out of the relative `n`-chains of `Q` given by a family of maps out of the relative
`n`-chains of the `P i`. -/
private def chainComplexXDesc (n : ℕ) {T : C} (s : ∀ i, ((P i).chainComplex R).X n ⟶ T) :
    (Q.chainComplex R).X n ⟶ T :=
  (Q.isColimitCokernelCoforkChainComplexX R n).desc (CokernelCofork.ofπ
    (Cofan.IsColimit.desc (Q.right.isColimitChainComplexXCofan R n) fun σ ↦
      if h : σ ∈ Set.range (Q.hom.app (op ⦋n⦌)) then 0
      else chainComplexXDescAux R n s ((e n).symm ⟨σ, h⟩))
    ((SSet.chainComplexMap_f_comp_eq_zero_iff Q.hom R _).2 fun a ↦
      (Cofan.IsColimit.fac (Q.right.isColimitChainComplexXCofan R n) _ _).trans
        (dite_eq_left ⟨a, rfl⟩)))

private lemma ι_chainComplexXDesc (n : ℕ) {T : C} (s : ∀ i, ((P i).chainComplex R).X n ⟶ T)
    (p : Σ i, (P i).RelativeSimplex n) :
    Q.right.ιChainComplex (e n p).val ≫ (Q.chainComplexπ R).f n ≫ chainComplexXDesc R e n s =
      (P p.1).right.ιChainComplex p.2.val ≫ ((P p.1).chainComplexπ R).f n ≫ s p.1 := by
  have h : (Q.chainComplexπ R).f n ≫ chainComplexXDesc R e n s = _ :=
    Cofork.IsColimit.π_desc (Q.isColimitCokernelCoforkChainComplexX R n)
  rw [h]
  refine (Cofan.IsColimit.fac (Q.right.isColimitChainComplexXCofan R n) _ _).trans
    ((dite_eq_right (e n p).property).trans ?_)
  rw [Subtype.coe_eta, Equiv.symm_apply_apply, chainComplexXDescAux]

variable (he : ∀ n p, (e n p).val = (f p.1).right.app (op ⦋n⦌) p.2.val)

include he in
/-- **Additivity of relative chains.** If a family of maps of pairs `f i : P i ⟶ Q` bijects the
simplices outside the subspaces of the `P i` with the simplices of `Q` outside its subspace, then
the relative chain complex of `Q` is the coproduct of the relative chain complexes of the `P i`. -/
def isColimitChainComplexCofan :
    IsColimit (Cofan.mk (Q.chainComplex R) fun i ↦ chainComplexMap (f i) R) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦
    (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval C _ n) _ _).symm <|
      Cofan.IsColimit.mk _ (fun s ↦ chainComplexXDesc R e n s.inj)
        (fun s i ↦ by
          rw [← cancel_epi (((P i).chainComplexπ R).f n)]
          ext x
          dsimp only [cofan_mk_inj, HomologicalComplex.eval_map]
          rw [ιChainComplex_chainComplexπ_f_chainComplexMap_f_assoc]
          by_cases hx : x ∈ Set.range ((P i).hom.app (op ⦋n⦌))
          · obtain ⟨a, rfl⟩ := hx
            have ha : (f i).right.app (op ⦋n⦌) ((P i).hom.app (op ⦋n⦌) a) =
                Q.hom.app (op ⦋n⦌) ((f i).left.app (op ⦋n⦌) a) := by
              simpa using (ConcreteCategory.congr_hom (NatTrans.congr_app (f i).w _) a).symm
            rw [ha, ιChainComplex_hom_app_chainComplexπ_f_assoc,
              ιChainComplex_hom_app_chainComplexπ_f_assoc, zero_comp, zero_comp]
          · rw [← he n ⟨i, x, hx⟩]
            exact ι_chainComplexXDesc R e n s.inj ⟨i, x, hx⟩)
        (fun s m hm ↦ by
          rw [← cancel_epi ((Q.chainComplexπ R).f n)]
          ext σ
          by_cases hσ : σ ∈ Set.range (Q.hom.app (op ⦋n⦌))
          · obtain ⟨a, rfl⟩ := hσ
            rw [ιChainComplex_hom_app_chainComplexπ_f_assoc,
              ιChainComplex_hom_app_chainComplexπ_f_assoc, zero_comp, zero_comp]
          · obtain ⟨p, hp⟩ := (e n).surjective ⟨σ, hσ⟩
            obtain rfl : (e n p).val = σ := congrArg Subtype.val hp
            rw [ι_chainComplexXDesc, he, ← hm p.1]
            exact (ιChainComplex_chainComplexπ_f_chainComplexMap_f_assoc _ R _ _).symm)

end Chains

section Homology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] [AB4OfSize.{w} A]
  {ι : Type w} {P : ι → SSetPair.{w}} {Q : SSetPair.{w}} (f : ∀ i, P i ⟶ Q) (R : A)
  (e : ∀ n, (Σ i, (P i).RelativeSimplex n) ≃ Q.RelativeSimplex n)
  (he : ∀ n p, (e n p).val = (f p.1).right.app (op ⦋n⦌) p.2.val)

include he

/-- **Additivity of relative homology.** In an abelian category with exact coproducts, if a family
of maps of pairs `f i : P i ⟶ Q` bijects the simplices outside the subspaces of the `P i` with the
simplices of `Q` outside its subspace, then the relative homology of `Q` is the coproduct of the
relative homologies of the `P i`. -/
def isColimitHomologyCofan (n : ℕ) :
    IsColimit (Cofan.mk (Q.homology R n) fun i ↦ SSetPair.homologyMap (f i) R n) :=
  isColimitMapCoconeCofanMkEquiv (HomologicalComplex.homologyFunctor A _ n) _ _ <|
    isColimitOfPreserves _ (isColimitChainComplexCofan f R e he)

/-- If a family of maps of pairs `f i : P i ⟶ Q` bijects the simplices outside the subspaces of the
`P i` with the simplices of `Q` outside its subspace, then the relative homology of `Q` vanishes in
every degree in which that of all the `P i` does. -/
theorem isZero_homology_of_relativeSimplex_equiv {n : ℕ} (h : ∀ i, IsZero ((P i).homology R n)) :
    IsZero (Q.homology R n) :=
  (IsZero.iff_id_eq_zero _).2 <|
    Cofan.IsColimit.hom_ext (isColimitHomologyCofan f R e he n) _ _ fun i ↦ (h i).eq_of_src _ _

end Homology

end SSetPair
