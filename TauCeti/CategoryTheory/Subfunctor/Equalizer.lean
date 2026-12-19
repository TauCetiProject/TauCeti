/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Subfunctor.Equalizer
public import Mathlib.CategoryTheory.Yoneda

/-!
# The equalizer of two natural maps between corepresentable functors

For two natural maps `u v : F ⟶ G` of functors `C ⥤ Type w`, the subfunctor
`Subfunctor.equalizer (⊤.ι ≫ u) (⊤.ι ≫ v)` of `F` consists of the elements `x : F.obj A`
with `u.app A x = v.app A x`. Suppose that `F` is corepresented by `X` and `G` by `Y`.
The maps `u` and `v` then correspond to two morphisms `p q : Y ⟶ X`, and a colimit cofork of
`p` and `q` corepresents this subfunctor. The coequalizer of `p` and `q` is the special case of
the coequalizer cofork.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.homEquiv_comp_eq_app`: a morphism that classifies `u`
  at the universal element of `F` classifies `u` at every element.
* `CategoryTheory.Functor.CorepresentableBy.cofork`: if `p` and `q` classify `u` and `v` through
  the universal element of `F`, then a colimit cofork of `p` and `q` corepresents the equalizer
  subfunctor of `u` and `v`.
* `CategoryTheory.Functor.CorepresentableBy.cofork_homEquiv_coe`,
  `CategoryTheory.Functor.CorepresentableBy.π_comp_cofork_homEquiv_symm`: the bijection of
  `cofork` and its inverse.
* `CategoryTheory.Functor.CorepresentableBy.coequalizer`: the corollary for the coequalizer of
  `p` and `q`, with the lemmas `coequalizer_homEquiv_coe` and
  `π_comp_coequalizer_homEquiv_symm`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Functor.CorepresentableBy

variable {C : Type u} [Category.{v} C] {F G : C ⥤ Type w} {X Y : C}
  (e : F.CorepresentableBy X) (e' : G.CorepresentableBy Y) {u v : F ⟶ G} {p q : Y ⟶ X}

/-- A morphism `p : Y ⟶ X` that classifies `u` at the universal element of `F` sends a morphism
`g : X ⟶ A` to the element that `u` assigns to the element classified by `g`. -/
theorem homEquiv_comp_eq_app (hp : e'.homEquiv p = u.app X (e.homEquiv (𝟙 X)))
    {A : C} (g : X ⟶ A) : e'.homEquiv (p ≫ g) = u.app A (e.homEquiv g) := by
  rw [e'.homEquiv_comp, hp, e.homEquiv_eq g]
  exact (NatTrans.naturality_apply u g _).symm

/-- An element of `F` lies in the equalizer subfunctor of `u` and `v` if and only if `u` and `v`
agree on it. -/
private theorem mem_equalizer_top_iff {A : C} (x : F.obj A) :
    x ∈ (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).obj A ↔ u.app A x = v.app A x := by
  simpa using Subfunctor.mem_equalizer_iff ((⊤ : Subfunctor F).ι ≫ u)
    ((⊤ : Subfunctor F).ι ≫ v) ⟨x, trivial⟩

variable (hp : e'.homEquiv p = u.app X (e.homEquiv (𝟙 X)))
  (hq : e'.homEquiv q = v.app X (e.homEquiv (𝟙 X)))
  {c : Cofork p q} (hc : IsColimit c)

/-- Let `F` be corepresented by `X` and `G` by `Y`, and let `p q : Y ⟶ X` classify `u v : F ⟶ G`
at the universal element of `F`. Then a colimit cofork of `p` and `q` corepresents the subfunctor
of `F` where `u` and `v` agree. -/
def cofork :
    (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).toFunctor.CorepresentableBy c.pt where
  homEquiv {A} := (Cofork.IsColimit.homIso hc A).trans
    (Equiv.subtypeEquiv e.homEquiv fun k => by
      refine Iff.trans ?_ (mem_equalizer_top_iff (u := u) (v := v) _).symm
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · rw [← homEquiv_comp_eq_app e e' hp, ← homEquiv_comp_eq_app e e' hq, hk]
      · apply e'.homEquiv.injective
        rw [homEquiv_comp_eq_app e e' hp, homEquiv_comp_eq_app e e' hq]
        exact hk)
  -- The equalizer subfunctor maps by the map of `F`, and Lean unfolds this and the bijection
  -- `Cofork.IsColimit.homIso` definitionally.
  homEquiv_comp {A B} g f := by
    apply Subtype.ext
    exact (congrArg e.homEquiv (Category.assoc _ _ _).symm).trans (e.homEquiv_comp g (c.π ≫ f))

/-- The element of `F` that a morphism `f` out of the point of the cofork classifies is the
element that `f` composed with the cofork map classifies under the corepresentation of `F`. -/
theorem cofork_homEquiv_coe {A : C} (f : c.pt ⟶ A) :
    Subtype.val ((cofork e e' hp hq hc).homEquiv f) = e.homEquiv (c.π ≫ f) := by
  simp [cofork]

/-- The inverse of the bijection of `cofork` sends an element `x` of the equalizer subfunctor to
the morphism that classifies the underlying element of `F` and that factors through the cofork
map. -/
theorem π_comp_cofork_homEquiv_symm {A : C}
    (x : (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).toFunctor.obj A) :
    c.π ≫ (cofork e e' hp hq hc).homEquiv.symm x = e.homEquiv.symm x.val := by
  apply e.homEquiv.injective
  rw [Equiv.apply_symm_apply, ← cofork_homEquiv_coe e e' hp hq hc, Equiv.apply_symm_apply]

/-- Let `F` be corepresented by `X` and `G` by `Y`, and let `p q : Y ⟶ X` classify `u v : F ⟶ G`
at the universal element of `F`. If `p` and `q` have a coequalizer, then it corepresents the
subfunctor of `F` where `u` and `v` agree. -/
noncomputable def coequalizer [HasCoequalizer p q] :
    (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).toFunctor.CorepresentableBy (Limits.coequalizer p q) :=
  cofork e e' hp hq
    (c := Cofork.ofπ (Limits.coequalizer.π p q) (Limits.coequalizer.condition p q))
    (coequalizerIsCoequalizer p q)

/-- The element of `F` that a morphism `f` out of the coequalizer classifies is the element that
`f` composed with the coequalizer map classifies under the corepresentation of `F`. -/
theorem coequalizer_homEquiv_coe [HasCoequalizer p q] {A : C} (f : Limits.coequalizer p q ⟶ A) :
    Subtype.val ((coequalizer e e' hp hq).homEquiv f) =
      e.homEquiv (Limits.coequalizer.π p q ≫ f) :=
  cofork_homEquiv_coe e e' hp hq (coequalizerIsCoequalizer p q) f

/-- The inverse of the bijection of `coequalizer` sends an element `x` of the equalizer
subfunctor to the morphism out of the coequalizer that classifies the underlying element of `F`
and that factors through the coequalizer map. -/
theorem π_comp_coequalizer_homEquiv_symm [HasCoequalizer p q] {A : C}
    (x : (Subfunctor.equalizer ((⊤ : Subfunctor F).ι ≫ u)
      ((⊤ : Subfunctor F).ι ≫ v)).toFunctor.obj A) :
    Limits.coequalizer.π p q ≫ (coequalizer e e' hp hq).homEquiv.symm x =
      e.homEquiv.symm x.val :=
  π_comp_cofork_homEquiv_symm e e' hp hq (coequalizerIsCoequalizer p q) x

end CategoryTheory.Functor.CorepresentableBy
