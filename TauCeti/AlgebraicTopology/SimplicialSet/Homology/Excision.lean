/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Relative chains and complementary simplices

A family of maps of pairs of simplicial sets `f i : P i ⟶ Q` may jointly biject the relative
simplices: every simplex of a `P i` outside its subspace maps to a simplex of `Q` outside its
subspace, and every simplex of `Q` outside its subspace comes from exactly one simplex of exactly
one of the `P i` outside its subspace. This happens when `Q` is obtained from its subspace by
attaching the `P i` along theirs. The relative chain complex of `Q` is then the coproduct of those
of the `P i`.

For a family with one member this is a criterion for a map of pairs to induce an isomorphism: the
map must biject the simplices of the ambient simplicial sets that do not come from their respective
subspaces, in every degree. The criterion isolates the algebraic step in singular-homology excision.
For the cover by the complement of the excised set and the interior of the subspace, the
complementary small simplices are exactly the complementary simplices of the excised pair.

## Main declarations

* `SSetPair.isColimitChainComplexCofan`: for such a family, the relative chains of `Q` are the
  coproduct of the relative chains of the `P i`.
* `SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv`: the case of a single map of pairs.
* `SSet.Subcomplex.isIso_homologyMap_excisionMap`: excision for two subcomplexes covering a
  simplicial set.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, proof of excision.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter I, Section 9.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped Simplicial

universe w v u

namespace SSetPair

/-- The simplices of the ambient simplicial set of a pair that do not come from its subspace. -/
abbrev RelativeSimplex (P : SSetPair.{w}) (n : ℕ) :=
  ((Set.range (P.hom.app (Opposite.op (SimplexCategory.mk n))))ᶜ :
    Set (P.right.obj (Opposite.op (SimplexCategory.mk n))))

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]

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
            rw [ha, ιChainComplex_hom_app_comp_chainComplexπ_assoc,
              ιChainComplex_hom_app_comp_chainComplexπ_assoc, zero_comp, zero_comp]
          · rw [← he n ⟨i, x, hx⟩]
            exact ι_chainComplexXDesc R e n s.inj ⟨i, x, hx⟩)
        (fun s m hm ↦ by
          rw [← cancel_epi ((Q.chainComplexπ R).f n)]
          ext σ
          by_cases hσ : σ ∈ Set.range (Q.hom.app (op ⦋n⦌))
          · obtain ⟨a, rfl⟩ := hσ
            rw [ιChainComplex_hom_app_comp_chainComplexπ_assoc,
              ιChainComplex_hom_app_comp_chainComplexπ_assoc, zero_comp, zero_comp]
          · obtain ⟨p, hp⟩ := (e n).surjective ⟨σ, hσ⟩
            obtain rfl : (e n p).val = σ := congrArg Subtype.val hp
            rw [ι_chainComplexXDesc, he, ← hm p.1]
            exact (ιChainComplex_chainComplexπ_f_chainComplexMap_f_assoc R _ _ _).symm)

end Chains

variable {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C)
  (e : ∀ n, P.RelativeSimplex n ≃ P'.RelativeSimplex n)
  (he : ∀ n (x : P.RelativeSimplex n),
    (e n x).val = f.right.app (Opposite.op (SimplexCategory.mk n)) x.val)

include e he

/-- A map of simplicial-set pairs that bijects the ambient simplices outside the subspaces in
every degree induces an isomorphism of relative chain complexes. -/
theorem isIso_chainComplexMap_of_relativeSimplex_equiv :
    IsIso (SSetPair.chainComplexMap f R) := by
  have h := isColimitChainComplexCofan (fun _ : Unit ↦ f) R
    (fun n ↦ (Equiv.uniqueSigma _).trans (e n)) fun n p ↦ by
      obtain ⟨x, rfl⟩ := (Equiv.uniqueSigma _).symm.surjective p
      rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.uniqueSigma_symm_apply, he]
  have hf : SSetPair.chainComplexMap f R ≫ Cofan.IsColimit.desc h (fun _ ↦ 𝟙 _) = 𝟙 _ := by
    simpa only [cofan_mk_inj] using Cofan.IsColimit.fac h (fun _ ↦ 𝟙 _) ()
  refine ⟨_, hf, Cofan.IsColimit.hom_ext h _ _ fun _ ↦ ?_⟩
  rw [cofan_mk_inj, reassoc_of% hf]
  exact (Category.comp_id _).symm

variable [CategoryWithHomology C]

/-- A map of simplicial-set pairs that bijects the ambient simplices outside the subspaces
induces an isomorphism on relative homology. -/
theorem isIso_homologyMap_of_relativeSimplex_equiv (n : ℕ) :
    IsIso (SSetPair.homologyMap f R n) := by
  let _ := isIso_chainComplexMap_of_relativeSimplex_equiv f R e he
  infer_instance

end SSetPair

namespace SSet.Subcomplex

variable {X : SSet.{w}} (A B : X.Subcomplex)

/-- The pair consisting of `A ∩ B` as a subcomplex of `A`. -/
abbrev interPair : SSetPair.{w} :=
  SSetPair.of (homOfLE (inf_le_left : A ⊓ B ≤ A))

/-- The canonical map `(A, A ∩ B) ⟶ (X, B)` of simplicial-set pairs. -/
def excisionMap : interPair A B ⟶ B.pair :=
  SSetPair.homMk (homOfLE (inf_le_right : A ⊓ B ≤ B)) A.ι

@[simp]
lemma excisionMap_left : (excisionMap A B).left = homOfLE (inf_le_right : A ⊓ B ≤ B) :=
  (rfl)

@[simp]
lemma excisionMap_right : (excisionMap A B).right = A.ι := (rfl)

variable {A B}

/-- If `A` and `B` cover a simplicial set, the simplices of `A` outside `A ∩ B` correspond
exactly to the simplices of the ambient simplicial set outside `B`. -/
def excisionRelativeSimplexEquiv (h : A ⊔ B = ⊤) (n : ℕ) :
    (interPair A B).RelativeSimplex n ≃ B.pair.RelativeSimplex n where
  toFun x := ⟨x.val.val, by
    rintro ⟨b, hb⟩
    apply x.property
    refine ⟨⟨x.val.val, x.val.property, ?_⟩, ?_⟩
    · exact hb ▸ b.property
    · apply Subtype.ext
      rfl⟩
  invFun x := ⟨⟨x.val, by
    have hx : x.val ∈ (A ⊔ B).obj (Opposite.op (SimplexCategory.mk n)) := by
      rw [h]
      trivial
    rcases hx with hxA | hxB
    · exact hxA
    · exact (x.property ⟨⟨x.val, hxB⟩, rfl⟩).elim⟩, by
    rintro ⟨z, hz⟩
    apply x.property
    refine ⟨⟨x.val, ?_⟩, rfl⟩
    exact congrArg Subtype.val hz ▸ z.property.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

@[simp]
lemma excisionRelativeSimplexEquiv_apply_val (h : A ⊔ B = ⊤) (n : ℕ)
    (x : (interPair A B).RelativeSimplex n) :
    (excisionRelativeSimplexEquiv h n x).val = x.val.val := (rfl)

@[simp]
lemma excisionRelativeSimplexEquiv_symm_apply_val (h : A ⊔ B = ⊤) (n : ℕ)
    (x : B.pair.RelativeSimplex n) :
    ((excisionRelativeSimplexEquiv h n).symm x).val.val = x.val := (rfl)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  (R : C)

/-- **Simplicial chain excision.** If two subcomplexes cover a simplicial set, inclusion induces
an isomorphism from the chains of `(A, A ∩ B)` to the chains of `(X, B)`. -/
theorem isIso_chainComplexMap_excisionMap (h : A ⊔ B = ⊤) :
    IsIso (SSetPair.chainComplexMap (excisionMap A B) R) :=
  SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv (excisionMap A B) R
    (excisionRelativeSimplexEquiv h) (by
      intro n x
      rw [excisionRelativeSimplexEquiv_apply_val, excisionMap_right]
      rfl)

variable [CategoryWithHomology C]

/-- **Simplicial homology excision.** If two subcomplexes cover a simplicial set, inclusion
induces an isomorphism from `Hₙ(A, A ∩ B)` to `Hₙ(X, B)`. -/
theorem isIso_homologyMap_excisionMap (h : A ⊔ B = ⊤) (n : ℕ) :
    IsIso (SSetPair.homologyMap (excisionMap A B) R n) := by
  let _ := isIso_chainComplexMap_excisionMap R h
  infer_instance

end SSet.Subcomplex
