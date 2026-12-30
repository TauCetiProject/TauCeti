/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Precomp
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient

/-!
# Restricting a quotient stack along a functor

Let `P : D ⥤ C` be a functor, `G = (X, R)` a groupoid object in presheaves of sets on `C` and
`G.precomp P = (X ∘ P, R ∘ P)` its restriction to `D`. This file compares the quotient stack of the
restriction with the restriction of the quotient stack. Suppose that the pseudofunctors of `G` and
of `G.precomp P` are prestacks, that `P` is cocontinuous for topologies `K` on `D` and `J` on `C`,
and that the quotient stack `[X ∘ P / R ∘ P]` and the restriction along `P` of `[X/R]` are both
stacks for `K`. Then the restriction along `P` of `[X/R]` is the quotient stack `[X ∘ P / R ∘ P]`
(`TauCeti.Stack.quotient.precompEquivalence`). Cocontinuity alone does not make the restriction of
a stack a stack, so this is an explicit hypothesis.

The groupoid of sections of `G.precomp P` over `U` is the groupoid of sections of `G` over `P U`,
compatibly with restriction (`TauCeti.CategoryTheory.GroupoidObject.toPseudofunctorPrecomp`).
Composed with the restriction of the projection to `[X/R]`, this gives a strong transformation from
the prestack of `G.precomp P` to the restriction of `[X/R]`, which is fully faithful, and locally
essentially surjective because a covering sieve of `P U` pulls back to a covering sieve of `U`
(`CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_whiskerLeft`). Its extension
`TauCeti.Stack.quotient.precompMap` to the quotient stack of `G.precomp P` is therefore an
equivalence on fibres as soon as both sides are stacks.

For the slices of a site this is the base change of quotient stacks: for `g : Y ⟶ X`, the functor
`Over.map g : Over Y ⥤ Over X` is cocontinuous and the restriction of a stack along it is a stack
(`CategoryTheory.Pseudofunctor.isStack_overMap`).

## Main declarations

* `TauCeti.Stack.quotient.precompMap J K G P`: the strong transformation
  `[X ∘ P / R ∘ P] ⟶ P^* [X/R]`, with `TauCeti.Stack.quotient.unitCompPrecompMapIso`.
* `TauCeti.Stack.quotient.isEquivalence_precompMap_app`,
  `TauCeti.Stack.quotient.precompEquivalence`: it is an equivalence when both sides are stacks.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.quotient

open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) [HasPullbacks C] [HasPullbacks D]
  (G : GroupoidObject.{w} C) [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] (P : D ⥤ C)
  [(toPseudofunctor.{max (w + 1) u v} (G.precomp P)).IsPrestack K]
  [(P.op.toPseudofunctor.comp (quotient J G)).IsStack K]

/-- The strong transformation from the quotient stack `[X ∘ P / R ∘ P]` of the restriction of `G`
along `P` to the restriction along `P` of the quotient stack `[X/R]`: the extension of the
restriction of the projection `G ⟶ [X/R]`. -/
def precompMap : quotient K (G.precomp P) ⟶ P.op.toPseudofunctor.comp (quotient J G) :=
  desc K (toPseudofunctorPrecomp G P ≫ P.op.toPseudofunctor.whiskerLeft (unit J G))

/-- The strong transformation `precompMap` is the extension `desc` of the restriction of the
projection `G ⟶ [X/R]`. -/
lemma precompMap_def : precompMap J K G P =
    desc K (toPseudofunctorPrecomp G P ≫ P.op.toPseudofunctor.whiskerLeft (unit J G)) :=
  (rfl)

/-- The strong transformation `precompMap` extends the restriction of the projection `G ⟶ [X/R]`. -/
def unitCompPrecompMapIso :
    unit K (G.precomp P) ≫ precompMap J K G P ≅
      toPseudofunctorPrecomp G P ≫ P.op.toPseudofunctor.whiskerLeft (unit J G) :=
  unitCompDescIso K _

/-- **The quotient stack of a restriction is the restriction of the quotient stack.** If `P` is
cocontinuous and both the quotient stack of `G.precomp P` and the restriction of `[X/R]` are stacks,
then `precompMap` is an equivalence on every fibre. -/
theorem isEquivalence_precompMap_app [P.IsCocontinuous K J]
    [(quotient K (G.precomp P)).IsStack K] (U : D) :
    ((precompMap J K G P).app (.mk (op U))).toFunctor.IsEquivalence :=
  have : (toPseudofunctorPrecomp G P).IsLocallyEssSurj K :=
    StrongTrans.isLocallyEssSurj_of_essSurj _ fun V ↦
      (toPseudofunctorPrecomp_app_toFunctor G P _).symm ▸ essSurj_precompFiberFunctor G P (op V)
  have := StrongTrans.isLocallyEssSurj_whiskerLeft P K J (unit J G)
  have hff (V : D) : ((toPseudofunctorPrecomp G P).app (.mk (op V))).toFunctor.FullyFaithful :=
    (toPseudofunctorPrecomp_app_toFunctor G P _).symm ▸ fullyFaithfulPrecompFiberFunctor G P (op V)
  isEquivalence_desc_app K _ (fun V ↦ (hff V).comp
    (Stackification.Obj.fullyFaithfulToObjFunctor.{w} J _ (P.obj V))) U

/-- The equivalence between the quotient stack of the restriction of `G` along a cocontinuous
functor `P` and the restriction of the quotient stack of `G`, when both are stacks. -/
def precompEquivalence [P.IsCocontinuous K J] [(quotient K (G.precomp P)).IsStack K] :
    Bicategory.Equivalence (quotient K (G.precomp P)) (P.op.toPseudofunctor.comp (quotient J G)) :=
  have (a : LocallyDiscrete Dᵒᵖ) : ((precompMap J K G P).app a).toFunctor.IsEquivalence :=
    isEquivalence_precompMap_app J K G P a.as.unop
  (precompMap J K G P).equivalenceOfIsEquivalence

/-- The equivalence `precompEquivalence` is `precompMap`. -/
@[simp]
lemma precompEquivalence_hom [P.IsCocontinuous K J] [(quotient K (G.precomp P)).IsStack K] :
    (precompEquivalence J K G P).hom = precompMap J K G P :=
  (rfl)

end TauCeti.Stack.quotient
