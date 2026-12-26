/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Isom
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient

/-!
# Presentations of stacks by groupoids

Let `H` be a stack in groupoids on a site `(C, J)` with pullbacks, `P` a presheaf of sets on `C` and
`h : P ⟶ H` a strong transformation. The groupoid object `(P, R)` of isomorphisms of `h`, with
`R = P ×_H P` (`TauCeti.CategoryTheory.GroupoidObject.isom h`), has a canonical morphism
`[P/R] ⟶ H` from its quotient stack. This morphism is fully faithful (Stacks, Lemma 94.16.1 (04T4)),
and it is an equivalence exactly when every object of `H` comes locally from a section of `P`
(Stacks, Lemma 94.16.2 (04T5)). There `P` is an algebraic space and `H` an algebraic stack; the
statements here are about stacks on a site and need no algebraicity.

## Main declarations

* `TauCeti.Stack.quotient.isomDesc J h`: the canonical morphism `[P/R] ⟶ H`, whose composite with
  the projection from `P` is `h` (`TauCeti.Stack.quotient.πCompIsomDescIso`).
* `TauCeti.Stack.quotient.fullyFaithfulIsomDescApp`: it is fully faithful on fibres.
* `TauCeti.Stack.quotient.isEquivalence_isomDesc_app_iff`: it is an equivalence on fibres if and
  only if `h` is locally essentially surjective.
* `TauCeti.Stack.quotient.isomEquivalence J h`: the equivalence `[P/R] ≃ H` of a locally essentially
  surjective `h`.

## References

* [Stacks Project, Lemma 94.16.1](https://stacks.math.columbia.edu/tag/04T4)
* [Stacks Project, Lemma 94.16.2](https://stacks.math.columbia.edu/tag/04T5)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  {P : Cᵒᵖ ⥤ Type w} {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}} [H.IsStack J]
  [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (H.obj U)] (h : ofPresheaf.{max (w + 1) u v} P ⟶ H)

/-- The canonical morphism `[P/R] ⟶ H` from the quotient stack of the groupoid `R = P ×_H P` of
isomorphisms of `h : P ⟶ H` (Stacks, Lemma 94.16.1 (04T4)). -/
def isomDesc : quotient J (isom h) ⟶ H :=
  desc J (isom.toStrongTrans h)

/-- The definition of `isomDesc`, whose body is not exposed. -/
lemma isomDesc_def : isomDesc J h = desc J (isom.toStrongTrans h) :=
  (rfl)

/-- The morphism `[P/R] ⟶ H` restricts to `isom.toStrongTrans h` on the prestack of the groupoid of
isomorphisms: it sends the image of a section `x` of `P` to `h x`, and the image of an arrow to the
isomorphism which it is. -/
def unitCompIsomDescIso : unit J (isom h) ≫ isomDesc J h ≅ isom.toStrongTrans h :=
  unitCompDescIso J (isom.toStrongTrans h)

/-- The composite `P ⟶ [P/R] ⟶ H` is `h`. -/
def πCompIsomDescIso : π J (isom h) ≫ isomDesc J h ≅ h :=
  πCompDescIso J (isom.cocone h)

/-- **The quotient by the groupoid of isomorphisms embeds in `H`** (Stacks, Lemma 94.16.1
(04T4)). -/
def fullyFaithfulIsomDescApp (U : C) :
    ((isomDesc J h).app (.mk (op U))).toFunctor.FullyFaithful :=
  fullyFaithfulDescApp J _ (fun V ↦ isom.fullyFaithfulToStrongTransApp h (.mk (op V))) U

/-- If every object of `H` comes locally from a section of `P`, then every object of `H` comes
locally from an object of `[P/R]`. -/
instance isLocallyEssSurj_isomDesc [h.IsLocallyEssSurj J] :
    (isomDesc J h).IsLocallyEssSurj J where
  exists_covering_lift y := by
    obtain ⟨S, hS, hy⟩ := StrongTrans.IsLocallyEssSurj.exists_covering_lift (η := h) (J := J) y
    exact ⟨S, hS, fun V f hf ↦
      let ⟨x, ⟨e⟩⟩ := hy f hf
      ⟨((π J (isom h)).app _).toFunctor.obj x,
        ⟨(Cat.Hom.toNatIso (StrongTrans.isoApp (πCompIsomDescIso J h) _)).app x ≪≫ e⟩⟩⟩

/-- **Presentations of a stack.** If `[P/R]` is a stack, then `[P/R] ⟶ H` is an equivalence on
fibres if and only if every object of `H` comes locally from a section of `P` (Stacks, Lemma 94.16.2
(04T5)). -/
@[stacks 04T5]
theorem isEquivalence_isomDesc_app_iff [(quotient J (isom h)).IsStack J] :
    (∀ U : C, ((isomDesc J h).app (.mk (op U))).toFunctor.IsEquivalence) ↔
      h.IsLocallyEssSurj J := by
  refine ⟨fun hU ↦ ?_, fun _ ↦ StrongTrans.isEquivalence_of_isLocallyEssSurj (J := J) _
    (fullyFaithfulIsomDescApp J h)⟩
  have : (isomDesc J h).IsLocallyEssSurj J :=
    StrongTrans.isLocallyEssSurj_of_essSurj _ fun U ↦ (hU U).essSurj
  -- the presheaf of objects of `isom h` is `P` by definition
  have : (π J (isom h) ≫ isomDesc J h).IsLocallyEssSurj J :=
    StrongTrans.isLocallyEssSurj_comp (π J (isom h)) (isomDesc J h)
  exact @StrongTrans.isLocallyEssSurj_of_iso _ _ _ _ _ _ _ (πCompIsomDescIso J h) this

variable [(quotient J (isom h)).IsStack J] [h.IsLocallyEssSurj J]

instance isEquivalence_isomDesc_app (a : LocallyDiscrete Cᵒᵖ) :
    ((isomDesc J h).app a).toFunctor.IsEquivalence :=
  (isEquivalence_isomDesc_app_iff J h).2 inferInstance a.as.unop

/-- **The presentation `[P/R] ≃ H`** of a stack in groupoids by a strong transformation `h : P ⟶ H`
such that every object of `H` comes locally from a section of `P`, where `R = P ×_H P` (Stacks,
Lemma 94.16.2 (04T5)). -/
def isomEquivalence : Bicategory.Equivalence (quotient J (isom h)) H :=
  (isomDesc J h).equivalenceOfIsEquivalence

/-- The equivalence `[P/R] ≃ H` is the canonical morphism. -/
@[simp]
lemma isomEquivalence_hom : (isomEquivalence J h).hom = isomDesc J h :=
  (rfl)

end TauCeti.Stack.quotient
