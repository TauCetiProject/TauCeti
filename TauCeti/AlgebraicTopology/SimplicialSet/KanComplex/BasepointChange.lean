/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.FundamentalGroupoid
public import Mathlib.CategoryTheory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.TrivialFibration

/-!
# Change of basepoint for the homotopy groups of a Kan complex

Let `X` be a Kan complex and `e` an edge of `X` from `x` to `y`. The evaluations
`Fun(Δ[1], X) ⟶ X` at the two vertices of `Δ[1]` are trivial fibrations, so they induce
bijections on the homotopy classes of pointed simplices, at the vertex of `Fun(Δ[1], X)` given
by `e`. Going back along the evaluation at `0` and forward along the evaluation at `1` gives the
change-of-basepoint bijection `π n X x ≃ π n X y` (`SSet.KanComplex.π.basepointChange`), a group
isomorphism in positive degrees (`SSet.KanComplex.π.basepointChangeMulEquiv`).

It is characterized by homotopies: if `H` is a homotopy from `f₀` to `f₁`, maps from a simplicial
set `A` to `X`, then change of basepoint along the edge traced by `H` at a vertex `a` of `A`
carries the map induced by `f₀` at `a` to the one induced by `f₁`
(`SSet.KanComplex.π.basepointChange_map_of_homotopy`). On representatives, a homotopy from a
pointed simplex `p` to a pointed simplex `q` that traces `e` on the boundary shows that change of
basepoint along `e` sends the class of `p` to that of `q`
(`SSet.KanComplex.π.basepointChange_mk_of_homotopy`). Change of basepoint preserves the
distinguished class (`SSet.KanComplex.π.basepointChange_one`), and in degree `0` it is the
identity on connected components (`SSet.KanComplex.π.zeroEquiv_basepointChange`).

A `2`-simplex of `X` with edges `e₀₁`, `e₁₂` and `e₀₂` makes the change of basepoint along `e₀₂`
the composite of those along `e₀₁` and `e₁₂` (`SSet.KanComplex.π.basepointChange_trans`): this
is seen in `Fun(Δ[2], X)`, whose evaluation at the last vertex of `Δ[2]` is again a trivial
fibration. Hence change of basepoint only depends on the class of the edge in the fundamental
groupoid (`SSet.KanComplex.π.basepointChange_eq_of_homMk_eq`) and the homotopy groups form a
functor on the fundamental groupoid (`SSet.KanComplex.π.functor`), natural with respect to maps
of Kan complexes (`SSet.KanComplex.π.functorMap`).

## Main declarations

* `SSet.KanComplex.π.basepointChange`: change of basepoint along an edge of a Kan complex.
* `SSet.KanComplex.π.basepointChange_map_of_homotopy`,
  `SSet.KanComplex.π.basepointChange_mk_of_homotopy`: its characterization by homotopies.
* `SSet.KanComplex.π.basepointChange_trans`, `SSet.KanComplex.π.basepointChange_id`,
  `SSet.KanComplex.π.basepointChange_inv`: functoriality in the edge.
* `SSet.KanComplex.π.map_basepointChange`: naturality with respect to maps of Kan complexes.
* `SSet.KanComplex.π.basepointChangeMulEquiv`: change of basepoint as an isomorphism of groups.
* `SSet.KanComplex.π.functor`: the homotopy classes of pointed `n`-simplices as a functor on the
  fundamental groupoid, with `SSet.KanComplex.π.functorMap` its naturality.

## References

* J. Lurie, *Kerodon*, Remark 3.2.2.17, Exercise 3.2.2.18 and Warning 3.2.2.19.
* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Chapter I, §7.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet.KanComplex.π

variable {n : ℕ}

section span

variable {T X : SSet.{u}} (a b : T ⟶ X) {t : T _⦋0⦌} {x y : X _⦋0⦌} (hx : a.app _ t = x)
  (hy : b.app _ t = y) (ha : Function.Bijective (map (n := n) a hx))
  (hb : Function.Bijective (map (n := n) b hy))

/-- The bijection `π n X x ≃ π n X y` along a span `X ← T → X` of maps inducing bijections on
homotopy classes at a vertex `t` of `T`. -/
private noncomputable def spanEquiv : π n X x ≃ π n X y :=
  (Equiv.ofBijective _ ha).symm.trans (Equiv.ofBijective _ hb)

private lemma spanEquiv_map (p : π n T t) :
    spanEquiv a b hx hy ha hb (map a hx p) = map b hy p := by
  simp [spanEquiv]

end span

variable {X Y : SSet.{u}}

/-- Evaluation `Fun(Δ[1], X) ⟶ X` at the vertex `0`. -/
private noncomputable abbrev ev₀ (X : SSet.{u}) : (ihom Δ[1]).obj X ⟶ X :=
  evalAt (yonedaEquiv (stdSimplex.δ 1)) X

/-- Evaluation `Fun(Δ[1], X) ⟶ X` at the vertex `1`. -/
private noncomputable abbrev ev₁ (X : SSet.{u}) : (ihom Δ[1]).obj X ⟶ X :=
  evalAt (yonedaEquiv (stdSimplex.δ 0)) X

/-- The vertex of the path space `Fun(Δ[1], X)` given by an edge of `X`. -/
private noncomputable def pathVertex {x y : X _⦋0⦌} (e : Edge x y) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  (ihomObj₀Equiv Δ[1] X).symm (yonedaEquiv.symm e.edge)

private lemma ev₀_app_pathVertex {x y : X _⦋0⦌} (e : Edge x y) :
    (ev₀ X).app _ (pathVertex e) = x := by
  rw [pathVertex, evalAt_app_ihomObj₀Equiv_symm, ← yonedaEquiv_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq]

private lemma ev₁_app_pathVertex {x y : X _⦋0⦌} (e : Edge x y) :
    (ev₁ X).app _ (pathVertex e) = y := by
  rw [pathVertex, evalAt_app_ihomObj₀Equiv_symm, ← yonedaEquiv_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]

/-- Every vertex of `Fun(Δ[1], X)` is the vertex given by an edge of `X`. -/
private lemma exists_pathVertex_mk'_eq (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    ∃ s : X _⦋1⦌, pathVertex (Edge.mk' s) = v :=
  ⟨yonedaEquiv (ihomObj₀Equiv Δ[1] X v), by
    rw [pathVertex, Edge.mk'_edge, Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩

private lemma bijective_map_ev₀ [KanComplex X] {v : ((ihom Δ[1]).obj X) _⦋0⦌} {x : X _⦋0⦌}
    (h : (ev₀ X).app _ v = x) : Function.Bijective (map (n := n) (ev₀ X) h) :=
  bijective_map_of_rlp_monomorphisms (rlp_monomorphisms_evalAt (anodyneExtensions_δ 1) X) v h

private lemma bijective_map_ev₁ [KanComplex X] {v : ((ihom Δ[1]).obj X) _⦋0⦌} {x : X _⦋0⦌}
    (h : (ev₁ X).app _ v = x) : Function.Bijective (map (n := n) (ev₁ X) h) :=
  bijective_map_of_rlp_monomorphisms (rlp_monomorphisms_evalAt (anodyneExtensions_δ 0) X) v h

/-- The basepoint of the source, under the hypotheses of `basepointChange_map_of_comp_eq`. -/
private lemma app_eq_of_comp_ev₀_eq {A : SSet.{u}} {f₀ : A ⟶ X} (g : A ⟶ (ihom Δ[1]).obj X)
    {a : A _⦋0⦌} {x y : X _⦋0⦌} (e : Edge x y) (hg : g.app _ a = pathVertex e)
    (h₀ : g ≫ ev₀ X = f₀) :
    f₀.app _ a = x := by
  rw [← h₀, NatTrans.comp_app, types_comp_apply, hg, ev₀_app_pathVertex]

/-- The basepoint of the target, under the hypotheses of `basepointChange_map_of_comp_eq`. -/
private lemma app_eq_of_comp_ev₁_eq {A : SSet.{u}} {f₁ : A ⟶ X} (g : A ⟶ (ihom Δ[1]).obj X)
    {a : A _⦋0⦌} {x y : X _⦋0⦌} (e : Edge x y) (hg : g.app _ a = pathVertex e)
    (h₁ : g ≫ ev₁ X = f₁) :
    f₁.app _ a = y := by
  rw [← h₁, NatTrans.comp_app, types_comp_apply, hg, ev₁_app_pathVertex]

/-- Restricting `Fun(Δ[2], X)` along a face `Δ[1] ⟶ Δ[2]` sends the vertex given by a
`2`-simplex to the vertex given by the corresponding face. -/
private lemma pre_δ_app {i : Fin 3} (s : X _⦋2⦌) {x₀ x₁ : X _⦋0⦌} (e : Edge x₀ x₁)
    (he : X.δ i s = e.edge) :
    ((pre (stdSimplex.δ i)).app X).app _ ((ihomObj₀Equiv Δ[2] X).symm (yonedaEquiv.symm s)) =
      pathVertex e := by
  rw [pre_app_app_ihomObj₀Equiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, he, pathVertex]

/-- Evaluating after restricting along a face of `Δ[2]` is evaluation at a vertex of `Δ[2]`. -/
private lemma pre_δ_comp_evalAt {i : Fin 3} {j : Fin 2} {v : Δ[0] ⟶ (Δ[2] : SSet.{u})}
    (h : stdSimplex.δ j ≫ stdSimplex.δ i = v) :
    (pre (stdSimplex.δ i)).app X ≫ evalAt (yonedaEquiv (stdSimplex.δ j)) X =
      evalAt (yonedaEquiv v) X := by
  rw [pre_app_comp_evalAt, ← yonedaEquiv_comp, h]

variable [KanComplex X] {x y z : X _⦋0⦌}

/-- **Change of basepoint** along an edge `e` from `x` to `y` of a Kan complex `X`: the bijection
`π n X x ≃ π n X y` obtained by lifting along the evaluation `Fun(Δ[1], X) ⟶ X` at `0`, a
trivial fibration, to the vertex of `Fun(Δ[1], X)` given by `e`, and then evaluating at `1`. -/
noncomputable def basepointChange (e : Edge x y) : π n X x ≃ π n X y :=
  spanEquiv (ev₀ X) (ev₁ X) (ev₀_app_pathVertex e) (ev₁_app_pathVertex e) (bijective_map_ev₀ _)
    (bijective_map_ev₁ _)

/-- A map `g : A ⟶ Fun(Δ[1], X)` sending a vertex `a` to the vertex given by an edge `e` is a
homotopy between its composites with the two evaluations, and change of basepoint along `e`
carries the map induced at `a` by the first to the one induced by the second. -/
private lemma basepointChange_map_of_comp_eq {A : SSet.{u}} {f₀ f₁ : A ⟶ X}
    (g : A ⟶ (ihom Δ[1]).obj X) {a : A _⦋0⦌} (e : Edge x y) (hg : g.app _ a = pathVertex e)
    (h₀ : g ≫ ev₀ X = f₀) (h₁ : g ≫ ev₁ X = f₁) (hx : f₀.app _ a = x) (hy : f₁.app _ a = y)
    (w : π n A a) :
    basepointChange e (map f₀ hx w) = map f₁ hy w := by
  subst h₀ h₁
  rw [← map_map g hg (ev₀ X) (ev₀_app_pathVertex e),
    ← map_map g hg (ev₁ X) (ev₁_app_pathVertex e)]
  exact spanEquiv_map _ _ _ _ _ _ _

/-- Let `H` be a homotopy from `f₀` to `f₁`, maps from `A` to a Kan complex, and `e` the edge
traced by `H` at a vertex `a` of `A`. Then change of basepoint along `e` carries the map on
homotopy classes induced by `f₀` at `a` to the one induced by `f₁`. -/
theorem basepointChange_map_of_homotopy {A : SSet.{u}} {f₀ f₁ : A ⟶ X} (H : Homotopy f₀ f₁)
    (a : A _⦋0⦌) (e : Edge x y) (he : (H.component a).edge = e.edge) (hx : f₀.app _ a = x)
    (hy : f₁.app _ a = y) (w : π n A a) :
    basepointChange e (map f₀ hx w) = map f₁ hy w := by
  subst hx hy
  obtain rfl : H.component a = e := Edge.ext he
  -- The homotopy is adjoint to a map `A ⟶ Fun(Δ[1], X)`, sending `a` to its component at `a`.
  refine basepointChange_map_of_comp_eq (curry ((β_ Δ[1] A).hom ≫ H.h)) _ ?_
    H.curry_comp_evalAt_zero H.curry_comp_evalAt_one rfl rfl w
  apply (ihomObj₀Equiv Δ[1] X).injective
  rw [pathVertex, Equiv.apply_symm_apply, ihomObj₀Equiv_app, uncurry_curry,
    Homotopy.component_edge, Equiv.symm_apply_apply, lift_braiding_hom_assoc]

/-- Let `p` and `q` be pointed `n`-simplices at `x` and `y`, and `H` a homotopy from `p` to `q`
whose restriction to `∂Δ[n] ⊗ Δ[1]` is the projection to `Δ[1]` followed by an edge `e` from `x`
to `y`. Then change of basepoint along `e` sends the class of `p` to the class of `q`. -/
theorem basepointChange_mk_of_homotopy (e : Edge x y) {p : X.PtSimplex n x}
    {q : X.PtSimplex n y} (H : Homotopy p.map q.map)
    (hH : (∂Δ[n]).ι ▷ Δ[1] ≫ H.h = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    basepointChange e (mk p) = mk q := by
  -- The homotopy is adjoint to a pointed simplex of `Fun(Δ[1], X)` at the vertex given by `e`.
  let P : ((ihom Δ[1]).obj X).PtSimplex n (pathVertex e) :=
    { map := curry ((β_ Δ[1] Δ[n]).hom ≫ H.h)
      comm := by
        rw [Subcomplex.ofSimplex_ι, comp_const, pathVertex, const_ihomObj₀Equiv_symm,
          ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, hH,
          braiding_hom_snd_assoc] }
  have h₀ : map (ev₀ X) (ev₀_app_pathVertex e) (mk P) = mk p := by
    rw [map_mk]
    congr 1
    ext : 1
    rw [RelativeMorphism.comp_map, RelativeMorphism.ofSimplex₀_map]
    exact H.curry_comp_evalAt_zero
  have h₁ : map (ev₁ X) (ev₁_app_pathVertex e) (mk P) = mk q := by
    rw [map_mk]
    congr 1
    ext : 1
    rw [RelativeMorphism.comp_map, RelativeMorphism.ofSimplex₀_map]
    exact H.curry_comp_evalAt_one
  rw [← h₀, ← h₁]
  exact spanEquiv_map _ _ _ _ _ _ _

/-- Change of basepoint preserves the distinguished class. -/
@[simp]
lemma basepointChange_one (e : Edge x y) : basepointChange (n := n) e 1 = 1 := by
  rw [← map_one (ev₀ X) (ev₀_app_pathVertex e), basepointChange, spanEquiv_map, map_one]

/-- In degree `0`, change of basepoint is the identity on connected components. -/
@[simp]
lemma zeroEquiv_basepointChange (e : Edge x y) (a : π 0 X x) :
    zeroEquiv X y (basepointChange e a) = zeroEquiv X x a := by
  obtain ⟨p, rfl⟩ := (bijective_map_ev₀ (n := 0) (ev₀_app_pathVertex e)).2 a
  rw [basepointChange, spanEquiv_map, zeroEquiv_map, zeroEquiv_map]
  induction zeroEquiv _ _ p using π₀.rec with | mk v => ?_
  -- The two evaluations of a vertex of `Fun(Δ[1], X)` are joined by the edge it gives.
  obtain ⟨s, rfl⟩ := exists_pathVertex_mk'_eq v
  rw [mapπ₀_mk, mapπ₀_mk, ev₀_app_pathVertex, ev₁_app_pathVertex]
  exact (π₀.sound (Edge.mk' s)).symm

/-- **Functoriality of change of basepoint**: a `2`-simplex with edges `e₀₁`, `e₁₂` and `e₀₂`
makes the change of basepoint along `e₀₂` the composite of those along `e₀₁` and `e₁₂`. -/
theorem basepointChange_trans {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
    (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (basepointChange (n := n) e₀₁).trans (basepointChange e₁₂) = basepointChange e₀₂ := by
  -- Work in `Fun(Δ[2], X)`, at the vertex `a` given by the `2`-simplex, with the evaluations
  -- `f₀`, `f₁`, `f₂` at the vertices of `Δ[2]`, of which `f₂` is a trivial fibration.
  let a := (ihomObj₀Equiv Δ[2] X).symm (yonedaEquiv.symm h.simplex)
  let f₀ := evalAt (yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 2)) X
  let f₁ := evalAt (yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 2)) X
  let f₂ := evalAt (yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 0)) X
  have h₀₁ := pre_δ_app (i := 2) h.simplex e₀₁ h.d₂
  have h₁₂ := pre_δ_app (i := 0) h.simplex e₁₂ h.d₀
  have h₀₂ := pre_δ_app (i := 1) h.simplex e₀₂ h.d₁
  have k₀ : (pre (stdSimplex.δ 2)).app X ≫ ev₀ X = f₀ := pre_δ_comp_evalAt rfl
  have k₁ : (pre (stdSimplex.δ 2)).app X ≫ ev₁ X = f₁ := pre_δ_comp_evalAt rfl
  have k₁' : (pre (stdSimplex.δ 0)).app X ≫ ev₀ X = f₁ :=
    pre_δ_comp_evalAt (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)).symm
  have k₂ : (pre (stdSimplex.δ 0)).app X ≫ ev₁ X = f₂ := pre_δ_comp_evalAt rfl
  have k₀' : (pre (stdSimplex.δ 1)).app X ≫ ev₀ X = f₀ :=
    pre_δ_comp_evalAt (stdSimplex.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl).symm
  have k₂' : (pre (stdSimplex.δ 1)).app X ≫ ev₁ X = f₂ :=
    pre_δ_comp_evalAt (stdSimplex.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl)
  have hx := app_eq_of_comp_ev₀_eq _ e₀₁ h₀₁ k₀
  have hy := app_eq_of_comp_ev₁_eq _ e₀₁ h₀₁ k₁
  have hz := app_eq_of_comp_ev₁_eq _ e₁₂ h₁₂ k₂
  -- The last vertex of `Δ[2]` is anodyne.
  have hv : anodyneExtensions (stdSimplex.δ 0 ≫ stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
    rw [stdSimplex.δ_zero_eq_const, const_comp]
    exact rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_const_last 2)
  ext w
  -- Write the image of `w` as the class of some pointed simplex of `Fun(Δ[2], X)` at `a`.
  obtain ⟨p, hp⟩ := (bijective_map_of_rlp_monomorphisms (n := n)
    (rlp_monomorphisms_evalAt hv X) a hz).2 (basepointChange e₀₂ w)
  have hw : map f₀ hx p = w := (basepointChange e₀₂).injective <| by
    rw [basepointChange_map_of_comp_eq _ e₀₂ h₀₂ k₀' k₂' hx hz, hp]
  rw [Equiv.trans_apply, ← hw, basepointChange_map_of_comp_eq _ e₀₁ h₀₁ k₀ k₁ hx hy,
    basepointChange_map_of_comp_eq _ e₁₂ h₁₂ k₁' k₂ hy hz,
    basepointChange_map_of_comp_eq _ e₀₂ h₀₂ k₀' k₂' hx hz]

/-- The composition law for `SSet.KanComplex.π.functor`, in the core of the category of types. -/
private lemma coreHom_basepointChange_comp {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
    (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    CategoryStruct.comp (X := Core.mk (π n X x)) (Y := Core.mk (π n X y)) (Z := Core.mk (π n X z))
      (CoreHom.mk (basepointChange e₀₁).toIso) (CoreHom.mk (basepointChange e₁₂).toIso) =
      CoreHom.mk (basepointChange e₀₂).toIso := by
  ext w
  simp [← basepointChange_trans h]

variable (n X) in
/-- The homotopy classes of pointed `n`-simplices of a Kan complex `X`, as a functor on the
fundamental groupoid of `X` acting by change of basepoint: the vertex `x` goes to `π n X x`, and
the class of an edge `e` to `SSet.KanComplex.π.basepointChange e`. -/
@[expose] noncomputable def functor : FundamentalGroupoid X ⥤ Type u :=
  FundamentalGroupoid.desc (D := Core (Type u)) (fun x ↦ ⟨π n X x⟩)
    (fun e ↦ CoreHom.mk (basepointChange e).toIso)
    (fun h ↦ by exact coreHom_basepointChange_comp h) ⋙
  Core.inclusion _

@[simp]
lemma functor_obj_mk (x : X _⦋0⦌) : (functor n X).obj (FundamentalGroupoid.mk x) = π n X x :=
  (rfl)

lemma functor_map_homMk (e : Edge x y) :
    (functor n X).map (FundamentalGroupoid.homMk e) = TypeCat.ofHom (basepointChange e) := by
  -- `functor` also occurs in the type of this equation, so it cannot be unfolded by rewriting:
  -- `change` unfolds it, and the composition with `Core.inclusion`, by definition.
  change (Core.inclusion _).map ((FundamentalGroupoid.desc _ _ _).map _) = _
  rw [FundamentalGroupoid.desc_map_homMk, Core.inclusion_map, Equiv.toIso]

@[simp]
lemma functor_map_homMk_apply (e : Edge x y) (w : π n X x) :
    (functor n X).map (FundamentalGroupoid.homMk e) w = basepointChange e w := by
  rw [functor_map_homMk]
  exact TypeCat.ofHom_apply (basepointChange e) w

/-- Change of basepoint only depends on the class of the edge in the fundamental groupoid. -/
theorem basepointChange_eq_of_homMk_eq {e e' : Edge x y}
    (h : FundamentalGroupoid.homMk e = FundamentalGroupoid.homMk e') :
    basepointChange (n := n) e = basepointChange e' := by
  ext w
  rw [← functor_map_homMk_apply, h, functor_map_homMk_apply]

/-- Change of basepoint along a degenerate edge is the identity. -/
@[simp]
theorem basepointChange_id (x : X _⦋0⦌) :
    basepointChange (n := n) (Edge.id x) = Equiv.refl (π n X x) := by
  ext w
  rw [← functor_map_homMk_apply, FundamentalGroupoid.homMk_id, CategoryTheory.Functor.map_id,
    Equiv.refl_apply]
  exact types_id_apply _ w

/-- Change of basepoint along an inverse edge is the inverse bijection. -/
@[simp]
theorem basepointChange_inv (e : Edge x y) :
    basepointChange (n := n) e.inv = (basepointChange e).symm := by
  ext w
  rw [Equiv.eq_symm_apply, ← Equiv.trans_apply, basepointChange_trans e.invStruct.invHomId,
    basepointChange_id, Equiv.refl_apply]

/-- **Naturality of change of basepoint**: a map `f` of Kan complexes intertwines change of
basepoint along an edge `e` with change of basepoint along its image. -/
theorem map_basepointChange [KanComplex Y] (f : X ⟶ Y) (e : Edge x y) (w : π n X x) :
    map f rfl (basepointChange e w) = basepointChange (e.map f) (map f rfl w) := by
  -- Write `w` as the image of a class `p` of pointed simplices of the path space `Fun(Δ[1], X)`,
  -- and push `p` forward along `Fun(Δ[1], f)`.
  obtain ⟨p, rfl⟩ := (bijective_map_ev₀ (n := n) (ev₀_app_pathVertex e)).2 w
  have hg : ((ihom Δ[1]).map f).app _ (pathVertex e) = pathVertex (e.map f) := by
    apply (ihomObj₀Equiv Δ[1] Y).injective
    rw [pathVertex, pathVertex, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Edge.map_edge, yonedaEquiv_symm_comp]
  rw [basepointChange, spanEquiv_map, map_map, map_map,
    basepointChange_map_of_comp_eq ((ihom Δ[1]).map f) (e.map f) hg (ihom_map_evalAt _ f)
      (ihom_map_evalAt _ f)]

/-- The naturality square for `SSet.KanComplex.π.functorMap`, in the category of types. -/
private lemma ofHom_basepointChange_comp_ofHom_map [KanComplex Y] (f : X ⟶ Y) (e : Edge x y) :
    TypeCat.ofHom (basepointChange (n := n) e) ≫ TypeCat.ofHom (map f rfl) =
      TypeCat.ofHom (map f rfl) ≫ TypeCat.ofHom (basepointChange (e.map f)) := by
  refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  rw [types_comp_apply, types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
    TypeCat.ofHom_apply, TypeCat.ofHom_apply, map_basepointChange]

/-- The naturality of `SSet.KanComplex.π.functor` with respect to a map `f` of Kan complexes,
given at a vertex `x` by the map `π n X x → π n Y (f x)` induced by `f`. -/
noncomputable def functorMap [KanComplex Y] (f : X ⟶ Y) :
    functor n X ⟶ SSet.mapFundamentalGroupoid f ⋙ functor n Y :=
  FundamentalGroupoid.natTransMk (fun x ↦ TypeCat.ofHom (map f rfl))
    fun e ↦ by
      rw [Functor.comp_map, mapFundamentalGroupoid_map_homMk, functor_map_homMk,
        functor_map_homMk]
      -- The goal is typed by the objects `(functor n X).obj (mk x)`, which are `π n X x` by
      -- definition (`functor_obj_mk`), so the square is applied up to this identification.
      exact ofHom_basepointChange_comp_ofHom_map f e

lemma functorMap_app_mk [KanComplex Y] (f : X ⟶ Y) (x : X _⦋0⦌) :
    (functorMap (n := n) f).app (FundamentalGroupoid.mk x) = TypeCat.ofHom (map f rfl) :=
  (rfl)

-- The codomain is given explicitly in the form to which `simp` brings it (with `Functor.comp_obj`
-- and `mapFundamentalGroupoid_obj_mk`): with the codomain read off from `functorMap`, this lemma
-- would not fire.
@[simp]
lemma functorMap_app_mk_apply [KanComplex Y] (f : X ⟶ Y) (x : X _⦋0⦌) (w : π n X x) :
    ConcreteCategory.hom (Y := (functor n Y).obj (FundamentalGroupoid.mk (f.app _ x)))
      ((functorMap (n := n) f).app (FundamentalGroupoid.mk x)) w = map f rfl w := by
  rw [functorMap_app_mk]
  exact TypeCat.ofHom_apply (map f rfl) w

/-- Change of basepoint along an edge `e` of a Kan complex, as an isomorphism of the homotopy
groups in positive degree. -/
noncomputable def basepointChangeMulEquiv (e : Edge x y) : π (n + 1) X x ≃* π (n + 1) X y where
  __ := basepointChange e
  map_mul' a b := by
    -- Lift `a` and `b` to the path space, where the evaluations are group homomorphisms.
    obtain ⟨p, rfl⟩ := (bijective_map_ev₀ (n := n + 1) (ev₀_app_pathVertex e)).2 a
    obtain ⟨q, rfl⟩ := (bijective_map_ev₀ (n := n + 1) (ev₀_app_pathVertex e)).2 b
    simp only [Equiv.toFun_as_coe, ← map_mul, basepointChange, spanEquiv_map]

@[simp]
lemma coe_basepointChangeMulEquiv (e : Edge x y) :
    ⇑(basepointChangeMulEquiv (n := n) e) = basepointChange e :=
  (rfl)

@[simp]
lemma coe_basepointChangeMulEquiv_symm (e : Edge x y) :
    ⇑(basepointChangeMulEquiv (n := n) e).symm = (basepointChange e).symm :=
  (rfl)

end SSet.KanComplex.π
