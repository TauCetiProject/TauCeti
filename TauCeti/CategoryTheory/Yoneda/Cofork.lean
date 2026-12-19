/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Yoneda

/-!
# The equalizer locus of two natural maps between corepresentable functors

For two natural maps `u v : F ⟶ G` of functors `C ⥤ Type w`, the functor `eqLocus u v` sends an
object `A` to the type of elements `x : F.obj A` with `u.app A x = v.app A x`. Suppose that `F` is
corepresented by `X` and `G` is corepresented by `Y`. The maps `u` and `v` then correspond to two
morphisms `p q : Y ⟶ X`, and a colimit cofork of `p` and `q` corepresents `eqLocus u v`. The
coequalizer of `p` and `q` is the special case of the coequalizer cofork.

## Main results

* `CategoryTheory.Functor.eqLocus`: the subfunctor of `F` where `u` and `v` agree.
* `CategoryTheory.Functor.CorepresentableBy.cofork`: if `p` and `q` classify `u` and `v` through
  the universal element of `F`, then a colimit cofork of `p` and `q` corepresents `eqLocus u v`.
* `CategoryTheory.Functor.CorepresentableBy.cofork_homEquiv_coe`: the element of `F` that a
  morphism out of the point of the cofork classifies.
* `CategoryTheory.Functor.CorepresentableBy.coequalizer`: the corollary for the coequalizer of `p`
  and `q`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {F G : C ⥤ Type w}

/-- The subfunctor of `F` that sends `A` to the elements on which `u` and `v` agree. -/
@[expose, simps]
def eqLocus (u v : F ⟶ G) : C ⥤ Type w where
  obj A := {x : F.obj A // u.app A x = v.app A x}
  map g := ↾fun x => ⟨F.map g x.val, by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, x.property]⟩
  map_id A := by ext x; simp
  map_comp f g := by ext x; simp

namespace CorepresentableBy

variable {X Y : C} (e : F.CorepresentableBy X) (e' : G.CorepresentableBy Y) {u v : F ⟶ G}
  {p q : Y ⟶ X}

/-- A morphism `p : Y ⟶ X` that classifies `u` at the universal element of `F` sends a morphism
`g : X ⟶ A` to the element that `u` assigns to the element classified by `g`. -/
private theorem homEquiv_comp_eq_app (hp : e'.homEquiv p = u.app X (e.homEquiv (𝟙 X)))
    {A : C} (g : X ⟶ A) : e'.homEquiv (p ≫ g) = u.app A (e.homEquiv g) := by
  rw [e'.homEquiv_comp, hp, e.homEquiv_eq g]
  exact (NatTrans.naturality_apply u g _).symm

variable (hp : e'.homEquiv p = u.app X (e.homEquiv (𝟙 X)))
  (hq : e'.homEquiv q = v.app X (e.homEquiv (𝟙 X)))
  {c : Cofork p q} (hc : IsColimit c)

/-- Let `F` be corepresented by `X` and `G` by `Y`, and let `p q : Y ⟶ X` classify `u v : F ⟶ G`
at the universal element of `F`. Then a colimit cofork of `p` and `q` corepresents the subfunctor
of `F` where `u` and `v` agree. -/
def cofork : (eqLocus u v).CorepresentableBy c.pt where
  homEquiv {A} := (Cofork.IsColimit.homIso hc A).trans
    (Equiv.subtypeEquiv e.homEquiv fun k => by
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [← e.homEquiv_comp_eq_app e' hp, ← e.homEquiv_comp_eq_app e' hq, hk]
      · apply e'.homEquiv.injective
        rw [e.homEquiv_comp_eq_app e' hp, e.homEquiv_comp_eq_app e' hq]
        exact hk)
  homEquiv_comp {A B} g f := by
    apply Subtype.ext
    exact (congrArg e.homEquiv (Category.assoc _ _ _).symm).trans (e.homEquiv_comp g (c.π ≫ f))

/-- The element of `F` that a morphism `f` out of the point of the cofork classifies is the
element that `f` composed with the cofork map classifies under the corepresentation of `F`. -/
theorem cofork_homEquiv_coe {A : C} (f : c.pt ⟶ A) :
    Subtype.val (p := fun x => u.app A x = v.app A x) ((e.cofork e' hp hq hc).homEquiv f) =
      e.homEquiv (c.π ≫ f) :=
  (rfl)

/-- Let `F` be corepresented by `X` and `G` by `Y`, and let `p q : Y ⟶ X` classify `u v : F ⟶ G`
at the universal element of `F`. If `p` and `q` have a coequalizer, then it corepresents the
subfunctor of `F` where `u` and `v` agree. -/
noncomputable def coequalizer [HasCoequalizer p q] :
    (eqLocus u v).CorepresentableBy (Limits.coequalizer p q) :=
  e.cofork e' hp hq (c := Cofork.ofπ (Limits.coequalizer.π p q) (Limits.coequalizer.condition p q))
    (coequalizerIsCoequalizer p q)

end CorepresentableBy

end CategoryTheory.Functor
