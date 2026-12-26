/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Isom
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# Relative gerbes with a section

Let `q : F ⟶ P` be a relative gerbe over a presheaf of sets `P`, where `F` is a stack in groupoids
on a site with pullbacks, and let `x : P ⟶ F` be a section of `q`, that is `x ≫ q ≅ 𝟙`. Then every
object of `F` is locally isomorphic to a value of `x`
(`CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_of_section`), and an isomorphism between
two values `x p` and `x p'` exists only if `p = p'`. So the groupoid of isomorphisms of `x` is a
presheaf of groups over `P`: its source and target agree
(`TauCeti.CategoryTheory.GroupoidObject.isom.s_eq_t`), and its arrows over a section `p` of `P` are
the automorphisms of `x p`. Its quotient stack `[P/G]`, for the group `G = Isom(x, x)` over `P`
acting trivially on `P`, is equivalent to `F`
(`TauCeti.Stack.quotient.gerbeEquivalence`), by an equivalence that sends the projection
`P ⟶ [P/G]`, which is the trivial torsor, to `x`, and that is compatible with the morphisms to `P`.

This is the statement on a site underlying Stacks, Morphisms of Stacks, Lemma 101.28.6 (06QB),
where `P` is an algebraic space and `F` an algebraic stack.

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.isLocallyEssSurj_of_section`: a section of a relative
  gerbe is locally essentially surjective.
* `TauCeti.CategoryTheory.GroupoidObject.isom.s_eq_t`: the source and the target of the groupoid of
  isomorphisms of a section agree, and `TauCeti.CategoryTheory.GroupoidObject.isom.arrowEquivAut`:
  its arrows with source `p` are the automorphisms of the value of the section at `p`.
* `TauCeti.Stack.quotient.gerbeEquivalence`: the equivalence `[P/G] ≃ F`, with
  `TauCeti.Stack.quotient.πCompGerbeEquivalenceIso`.

## References

* [Stacks Project, Lemma 101.28.6](https://stacks.math.columbia.edu/tag/06QB)
-/

public noncomputable section

universe w' w v' u' v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- **Sections of relative gerbes are locally essentially surjective**: if `x` is a section of a
relative gerbe `q : F ⟶ G`, then every object `y` of `F` is locally isomorphic to a value of `x`,
since `y` and `x (q y)` have isomorphic images under `q`. -/
theorem isLocallyEssSurj_of_section {J : GrothendieckTopology C} {q : F ⟶ G}
    [q.IsRelativeGerbe J] {x : G ⟶ F} (e : x ≫ q ≅ 𝟙 G) : x.IsLocallyEssSurj J where
  exists_covering_lift {U} y := by
    let z := (q.app (.mk (op U))).toFunctor.obj y
    let i : (q.app (.mk (op U))).toFunctor.obj ((x.app (.mk (op U))).toFunctor.obj z) ≅
        (q.app (.mk (op U))).toFunctor.obj y :=
      (Cat.Hom.toNatIso (isoApp e (.mk (op U)))).app z
    obtain ⟨R, hR, h⟩ := IsRelativeGerbe.exists_covering_liftIso (η := q) (J := J) i
    exact ⟨R, hR, fun V f hf ↦ ⟨(G.map f.op.toLoc).toFunctor.obj z,
      ⟨x.naturalityObjIso f.op.toLoc z ≪≫ (h f hf).choose⟩⟩⟩

end CategoryTheory.Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject.isom

variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
  {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}} [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (H.obj U)]

/-- **The groupoid of isomorphisms of a section is a group over `P`**: if `x : P ⟶ H` has a
retraction `q : H ⟶ P`, then values of `x` at different sections of `P` are not isomorphic, so the
source and the target of the groupoid of isomorphisms of `x` agree. -/
theorem s_eq_t {x : ofPresheaf.{w'} P ⟶ H} {q : H ⟶ ofPresheaf.{w'} P}
    (e : x ≫ q ≅ 𝟙 (ofPresheaf.{w'} P)) : (isom x).s = (isom x).t := by
  ext U (r : IsomArrow x U)
  let i := (Cat.Hom.toNatIso (StrongTrans.isoApp e (.mk U)))
  exact ofPresheaf.eq_of_hom (X := U) (i.inv.app ((ofPresheaf.objEquiv U).symm r.source) ≫
    (q.app (.mk U)).toFunctor.map r.hom ≫ i.hom.app ((ofPresheaf.objEquiv U).symm r.target))

/-- The arrows of the groupoid of isomorphisms of a section `x` with source `p` are the
automorphisms of `x p`. -/
def arrowEquivAut {x : ofPresheaf.{w'} P ⟶ H} {q : H ⟶ ofPresheaf.{w'} P}
    (e : x ≫ q ≅ 𝟙 (ofPresheaf.{w'} P)) {U : Cᵒᵖ} (p : P.obj U) :
    {r : IsomArrow x U // r.source = p} ≃ Aut (StrongTrans.objApp x (a := .mk U) p) :=
  (Equiv.ofBijective (fun g ↦ ⟨⟨p, p, (Aut.asIso g).hom⟩, rfl⟩)
    ⟨fun g g' h ↦ Aut.ext (Iso.ext (by simpa using congrArg Subtype.val h)), fun ⟨r, hr⟩ ↦ by
      obtain ⟨a, b, φ⟩ := r
      obtain rfl : a = p := hr
      have hab : (isom x).s.app U (IsomArrow.mk a b φ) = (isom x).t.app U (IsomArrow.mk a b φ) := by
        rw [s_eq_t e]
      obtain rfl : a = b := hab
      exact ⟨.of (IsomArrow.mk a a φ).iso, rfl⟩⟩).symm

/-- The arrow corresponding to an automorphism of `x p` is the automorphism. -/
@[simp]
lemma arrowEquivAut_symm_apply_coe {x : ofPresheaf.{w'} P ⟶ H} {q : H ⟶ ofPresheaf.{w'} P}
    (e : x ≫ q ≅ 𝟙 (ofPresheaf.{w'} P)) {U : Cᵒᵖ} (p : P.obj U)
    (g : Aut (StrongTrans.objApp x (a := .mk U) p)) :
    ((arrowEquivAut e p).symm g : IsomArrow x U) = ⟨p, p, (Aut.asIso g).hom⟩ :=
  (rfl)

end TauCeti.CategoryTheory.GroupoidObject.isom

namespace TauCeti.Stack.quotient

open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  {P : Cᵒᵖ ⥤ Type w} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v}} [F.IsStack J]
  [∀ U : LocallyDiscrete Cᵒᵖ, IsGroupoid (F.obj U)] (q : F ⟶ ofPresheaf.{max (w + 1) u v} P)
  [q.IsRelativeGerbe J] (x : ofPresheaf.{max (w + 1) u v} P ⟶ F)
  (e : x ≫ q ≅ 𝟙 (ofPresheaf.{max (w + 1) u v} P)) [(quotient J (isom x)).IsStack J]

include e in
/-- **A gerbe with a section is a classifying stack** (Stacks, Lemma 101.28.6 (06QB), on a site):
if `x` is a section of a relative gerbe `q : F ⟶ P` over a presheaf of sets and `G = Isom(x, x)`,
the groupoid of isomorphisms of `x`, whose source and target agree (`isom.s_eq_t`), then `F` is
equivalent to the quotient stack `[P/G]`. -/
def gerbeEquivalence : Bicategory.Equivalence (quotient J (isom x)) F :=
  have := StrongTrans.isLocallyEssSurj_of_section (J := J) e
  isomEquivalence J x

/-- The equivalence `[P/G] ≃ F` is the canonical morphism `isomDesc J x`. -/
@[simp]
lemma gerbeEquivalence_hom : (gerbeEquivalence J q x e).hom = isomDesc J x :=
  have := StrongTrans.isLocallyEssSurj_of_section (J := J) e
  isomEquivalence_hom J x

/-- The equivalence `[P/G] ≃ F` sends the projection `P ⟶ [P/G]`, the trivial torsor, to the given
section. -/
def πCompGerbeEquivalenceIso : π J (isom x) ≫ (gerbeEquivalence J q x e).hom ≅ x :=
  whiskerLeftIso _ (eqToIso (gerbeEquivalence_hom J q x e)) ≪≫ πCompIsomDescIso J x

/-- The composite `P ⟶ [P/G] ≃ F ⟶ P` is the identity. -/
def πCompGerbeEquivalenceCompIso :
    π J (isom x) ≫ (gerbeEquivalence J q x e).hom ≫ q ≅ 𝟙 (ofPresheaf.{max (w + 1) u v} P) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (πCompGerbeEquivalenceIso J q x e) q ≪≫ e

end TauCeti.Stack.quotient
