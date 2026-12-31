/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import TauCeti.AlgebraicTopology.CyclicObject.Realization.Paracyclic
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.CategoryTheory.Action.FunctorLift

/-!
# The action of the circle on the realization of a cyclic set

The geometric realization of the simplicial set underlying a cyclic set `X : Λᵒᵖ ⥤ Type u` carries
an action of the circle. It comes from the action of `ℝ` on the realization of a paracyclic set,
constructed in `TauCeti.AlgebraicTopology.CyclicObject.Realization.Paracyclic`: the element `1` of
`ℝ` acts through the operators `τ_n ^ (n + 1)`, which are identities in `Λ`, so for a cyclic set the
action factors through `ℝ / ℤ`.

The action is characterised by its values on the characteristic maps `realize x` of the simplices of
`X`, which are defined on the topological paracyclic simplices: the element `exp (2πiθ)` sends
`realize x F` to `realize x (θ +ᵥ F)`.

## Main definitions

* `TauCeti.ConnesCyclicObject.paracyclicHomeomorph`: the realization of a cyclic set is the
  realization of its underlying paracyclic set.
* `TauCeti.ConnesCyclicObject.realize`: the characteristic maps on the paracyclic simplices.
* The instances of `MulAction Circle` and `ContinuousSMul Circle` on the realization of a cyclic
  set.
* `TauCeti.ConnesCyclicObject.realization`: the realization as a functor to spaces with an action of
  the circle.
* `TauCeti.ConnesCyclicObject.realizationPoint`: the base point of the realization of a cyclic
  pointed set.

## Main results

* `TauCeti.ConnesCyclicObject.circleExp_smul_realize`: the formula for the action.
* `TauCeti.ConnesCyclicObject.paracyclicHomeomorph_circleExp_smul`: the comparison with the action
  of `ℝ` on the realization of the underlying paracyclic set.
* `TauCeti.ConnesCyclicObject.continuous_realization_ρ`: the action on the values of the functor
  `realization` is jointly continuous.
* `TauCeti.ConnesCyclicObject.toTop_map_smul`: morphisms of cyclic sets realize to equivariant maps.
* `TauCeti.ConnesCyclicObject.smul_eq_self_of_const`: the action on the realization of a constant
  cyclic set is trivial.
* `TauCeti.ConnesCyclicObject.smul_realizationPoint`: the base point of the realization of a cyclic
  pointed set is fixed.
* `TauCeti.ConnesCyclicObject.toTop_map_fromForgetIso_realizationPoint`: this base point is the one
  of the realization of the underlying pointed simplicial set.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018) 203-409,
  Appendix B.
-/

public section

open CategoryTheory Convexity Opposite Simplicial SSet Real

universe u

namespace TauCeti

namespace ConnesCyclicObject

open ParacyclicCategory (toCyclic)

variable {X Y : ConnesCyclicObject (Type u)} {m n : ℕ}

/-! ### The underlying paracyclic set -/

/-- The realization of a cyclic set is the realization of its underlying paracyclic set. This is the
realization of the equality of functors `toSimplicial_eq`. It is natural in `X`, and it identifies
the characteristic maps, and the actions of `Circle.exp (2 * π * θ)` and of `θ`. -/
noncomputable def paracyclicHomeomorph (X : ConnesCyclicObject (Type u)) :
    |(toSimplicial (Type u)).obj X| ≃ₜ |ParacyclicCategory.fromSimplex.op ⋙ toCyclic.op ⋙ X| :=
  TopCat.homeoOfIso (toTop.mapIso ((eqToIso (toSimplicial_eq (Type u))).app X))

/-- The homeomorphism `paracyclicHomeomorph` sends the point `w` of a simplex `x` to the point `w`
of the same simplex of the underlying paracyclic set. -/
@[simp]
lemma paracyclicHomeomorph_toTopObjMk (x : X.obj (op (CyclicCategory.mk n)))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    paracyclicHomeomorph X (toTopObjMk (X := (toSimplicial (Type u)).obj X) x w) =
      toTopObjMk (X := ParacyclicCategory.fromSimplex.op ⋙ toCyclic.op ⋙ X) x w :=
  -- On simplices, the isomorphism given by the equality of functors is the identity.
  toTop_map_toTopObjMk ((eqToIso (toSimplicial_eq (Type u))).hom.app X) (n := n) x w

/-- The homeomorphism `paracyclicHomeomorph` is natural in the cyclic set. -/
@[simp]
lemma paracyclicHomeomorph_toTop_map (f : X ⟶ Y) (p : |(toSimplicial (Type u)).obj X|) :
    paracyclicHomeomorph Y (toTop.map ((toSimplicial (Type u)).map f) p) =
      toTop.map (Functor.whiskerLeft ParacyclicCategory.fromSimplex.op
        (Functor.whiskerLeft toCyclic.op f)) (paracyclicHomeomorph X p) :=
  -- By definition, `paracyclicHomeomorph` is a component of the whiskered isomorphism, and
  -- restriction along `toSimplicial_eq` sends `f` to the whiskered transformation.
  ConcreteCategory.congr_hom
    (((Functor.isoWhiskerRight (eqToIso (toSimplicial_eq (Type u))) toTop).hom.naturality f)) p

/-! ### Characteristic maps -/

/-- The characteristic map of a simplex `x` of a cyclic set `X`, from the topological paracyclic
simplex to the realization of `X`. -/
-- The simplex `x` is also a simplex over `[n]` of the underlying paracyclic set, because the
-- functor `Λ_∞ ⥤ Λ` sends `[n]` to `[n]` by the definition of `CyclicCategory.mk`.
noncomputable def realize (x : X.obj (op (CyclicCategory.mk n))) (F : ParacyclicSimplex n) :
    |(toSimplicial (Type u)).obj X| :=
  (paracyclicHomeomorph X).symm (ParacyclicCategory.realize (X := toCyclic.op ⋙ X) x F)

/-- The homeomorphism `paracyclicHomeomorph` commutes with the characteristic maps. -/
@[simp]
lemma paracyclicHomeomorph_realize (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) :
    paracyclicHomeomorph X (realize x F) = ParacyclicCategory.realize (X := toCyclic.op ⋙ X) x F :=
  -- By definition, `realize` is `(paracyclicHomeomorph X).symm` applied to the paracyclic one.
  (paracyclicHomeomorph X).apply_symm_apply _

/-- The inverse of `paracyclicHomeomorph` commutes with the characteristic maps. -/
@[simp]
lemma paracyclicHomeomorph_symm_realize (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) :
    (paracyclicHomeomorph X).symm (ParacyclicCategory.realize (X := toCyclic.op ⋙ X) x F) =
      realize x F :=
  (rfl)

/-- The value of the characteristic map at `F`, computed by cutting at the origin in the interval
with index `j`. -/
lemma realize_eq (x : X.obj (op (CyclicCategory.mk n))) {F : ParacyclicSimplex n} {j : ℤ}
    (h : F.CutsAt j) :
    realize x F = toTopObjMk (X := (toSimplicial (Type u)).obj X) (n := n + 1)
      (X.map (toCyclic.map (ParacyclicSimplex.cutHom n j)).op x) (F.cut j h) :=
  -- By definition, `toCyclic.op ⋙ X` sends `f.op` to `X.map (toCyclic.map f).op`.
  (paracyclicHomeomorph X).injective <| (paracyclicHomeomorph_realize x F).trans <|
    (ParacyclicCategory.realize_eq (X := toCyclic.op ⋙ X) x h).trans
      (paracyclicHomeomorph_toTopObjMk _ _).symm

/-- On the topological simplex, `realize x` is the characteristic map of the simplicial set. -/
@[simp]
lemma realize_ofStdSimplex (x : X.obj (op (CyclicCategory.mk n)))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    realize x (.ofStdSimplex w) = toTopObjMk (X := (toSimplicial (Type u)).obj X) x w :=
  (paracyclicHomeomorph X).injective <| (paracyclicHomeomorph_realize x _).trans <|
    (ParacyclicCategory.realize_ofStdSimplex (X := toCyclic.op ⋙ X) x w).trans
      (paracyclicHomeomorph_toTopObjMk x w).symm

/-- The characteristic maps are natural in the paracyclic category. -/
@[simp]
lemma realize_map (f : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n)
    (x : X.obj (op (CyclicCategory.mk n))) (F : ParacyclicSimplex m) :
    realize (X.map (toCyclic.map f).op x) F = realize x (F.map f) :=
  -- By definition, `realize` is `(paracyclicHomeomorph X).symm` applied to the paracyclic one, and
  -- `toCyclic.op ⋙ X` sends `f.op` to `X.map (toCyclic.map f).op`.
  congrArg (paracyclicHomeomorph X).symm
    (ParacyclicCategory.realize_map (X := toCyclic.op ⋙ X) f x F)

/-- The characteristic maps are continuous. -/
@[fun_prop]
lemma continuous_realize (x : X.obj (op (CyclicCategory.mk n))) : Continuous (realize x) :=
  -- By definition, `realize` is `(paracyclicHomeomorph X).symm` applied to the paracyclic one.
  (paracyclicHomeomorph X).symm.continuous.comp
    (ParacyclicCategory.continuous_realize (X := toCyclic.op ⋙ X) x)

/-- Every point of the realization is a value of a characteristic map. -/
lemma exists_realize_eq (p : |(toSimplicial (Type u)).obj X|) :
    ∃ (n : ℕ) (x : X.obj (op (CyclicCategory.mk n))) (F : ParacyclicSimplex n),
      realize x F = p := by
  obtain ⟨n, x, F, h⟩ := ParacyclicCategory.exists_realize_eq (paracyclicHomeomorph X p)
  exact ⟨n, x, F, (paracyclicHomeomorph X).injective ((paracyclicHomeomorph_realize x F).trans h)⟩

/-- The realization of a morphism of cyclic sets commutes with the characteristic maps. -/
@[simp]
lemma toTop_map_realize (f : X ⟶ Y) (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) :
    toTop.map ((toSimplicial (Type u)).map f) (realize x F) = realize (f.app _ x) F := by
  apply (paracyclicHomeomorph Y).injective
  rw [paracyclicHomeomorph_toTop_map, paracyclicHomeomorph_realize, paracyclicHomeomorph_realize]
  -- The components of the whiskered transformation are those of `f` by definition.
  exact ParacyclicCategory.toTop_map_realize (Functor.whiskerLeft toCyclic.op f) x F

/-- The characteristic maps of a cyclic set are periodic: translation of the topological paracyclic
simplex by `1` does not change them. -/
@[simp]
lemma realize_one_vadd (x : X.obj (op (CyclicCategory.mk n))) (F : ParacyclicSimplex n) :
    realize x ((1 : ℝ) +ᵥ F) = realize x F := by
  have h : toCyclic.map (ParacyclicCategory.τZPow n ((n : ℤ) + 1)) = 𝟙 _ := by
    rw [← toCyclic.map_id, ParacyclicCategory.toCyclic_map_eq_iff]
    exact ⟨1, fun x ↦ by simp⟩
  rw [ParacyclicSimplex.one_vadd, ← realize_map, h, op_id, X.map_id]
  -- What is left is `(𝟙 _) x = x`, on objects of `Λ` that agree by unfolding `CyclicCategory.mk`.
  rfl

/-! ### The action of the circle -/

/-- Translation by `t / 2π` on the realization of the underlying paracyclic set, as a map on the
realization of a cyclic set. It only depends on `Circle.exp t`, by `rotate_eq_of_exp_eq`. -/
private noncomputable def rotate (t : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    |(toSimplicial (Type u)).obj X| :=
  (paracyclicHomeomorph X).symm ((t / (2 * π)) +ᵥ paracyclicHomeomorph X p)

private lemma rotate_realize (t : ℝ) (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) : rotate t (realize x F) = realize x ((t / (2 * π)) +ᵥ F) := by
  rw [rotate, paracyclicHomeomorph_realize]
  -- By definition, `realize` is `(paracyclicHomeomorph X).symm` applied to the paracyclic one.
  exact congrArg (paracyclicHomeomorph X).symm
    (ParacyclicCategory.vadd_realize (X := toCyclic.op ⋙ X) (t / (2 * π)) x F)

private lemma continuous_rotate :
    Continuous fun p : ℝ × |(toSimplicial (Type u)).obj X| ↦ rotate p.1 p.2 := by
  unfold rotate
  fun_prop

private lemma rotate_add (s t : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    rotate (s + t) p = rotate s (rotate t p) := by
  simp only [rotate, Homeomorph.apply_symm_apply, add_div, add_vadd]

private lemma rotate_zero (p : |(toSimplicial (Type u)).obj X|) : rotate 0 p = p := by
  simp only [rotate, zero_div, zero_vadd, Homeomorph.symm_apply_apply]

private lemma periodic_rotate (p : |(toSimplicial (Type u)).obj X|) :
    Function.Periodic (rotate · p) (2 * π) := fun t ↦ by
  obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
  simp only [rotate_realize, add_div, div_self two_pi_pos.ne', add_comm _ (1 : ℝ), add_vadd,
    realize_one_vadd]

private lemma rotate_eq_of_exp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t)
    (p : |(toSimplicial (Type u)).obj X|) : rotate s p = rotate t p := by
  obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 h
  exact (periodic_rotate p).int_mul k t

/-- **The action of the circle on the realization of a cyclic set.** The element `exp (2πiθ)` acts
by translation of the topological paracyclic simplices by `θ`
(`TauCeti.ConnesCyclicObject.circleExp_smul_realize`). -/
@[no_expose]
noncomputable instance : MulAction Circle |(toSimplicial (Type u)).obj X| where
  smul z p := rotate (Complex.arg z) p
  -- The remaining fields are proved for `rotate`, which is the action by definition.
  one_smul p := (rotate_eq_of_exp_eq (by simp) p).trans (rotate_zero p)
  mul_smul z w p := (rotate_eq_of_exp_eq (by simp only [Circle.exp_add, Circle.exp_arg]) p).trans
    (rotate_add _ _ p)

private lemma circleExp_smul (t : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    Circle.exp t • p = rotate t p :=
  -- The action of `z` is defined as `rotate (Complex.arg z)`.
  rotate_eq_of_exp_eq (Circle.exp_arg _) p

/-- The element `exp (it)` of the circle acts by translation by `t / 2π`. -/
@[simp]
lemma circleExp_smul_realize_div (t : ℝ) (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) :
    Circle.exp t • realize x F = realize x ((t / (2 * π)) +ᵥ F) :=
  (circleExp_smul t _).trans (rotate_realize t x F)

/-- The element `exp (2πiθ)` of the circle acts by translation by `θ`. -/
lemma circleExp_smul_realize (θ : ℝ) (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) :
    Circle.exp (2 * π * θ) • realize x F = realize x (θ +ᵥ F) := by
  rw [circleExp_smul_realize_div, mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- The homeomorphism `paracyclicHomeomorph` takes the action of `exp (it)` to translation by
`t / 2π`. -/
@[simp]
lemma paracyclicHomeomorph_circleExp_smul_div (t : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    paracyclicHomeomorph X (Circle.exp t • p) = (t / (2 * π)) +ᵥ paracyclicHomeomorph X p := by
  rw [circleExp_smul, rotate, Homeomorph.apply_symm_apply]

/-- The homeomorphism `paracyclicHomeomorph` takes the action of `exp (2πiθ)` to translation by
`θ`. -/
lemma paracyclicHomeomorph_circleExp_smul (θ : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    paracyclicHomeomorph X (Circle.exp (2 * π * θ) • p) = θ +ᵥ paracyclicHomeomorph X p := by
  rw [paracyclicHomeomorph_circleExp_smul_div, mul_div_cancel_left₀ _ two_pi_pos.ne']

instance : ContinuousSMul Circle |(toSimplicial (Type u)).obj X| where
  continuous_smul :=
    (Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.prodMap .id).continuous_comp_iff.1
      (continuous_rotate.congr fun p ↦ (circleExp_smul p.1 p.2).symm)

/-- The realization of a morphism of cyclic sets commutes with the actions of the circle. -/
@[simp]
lemma toTop_map_smul (f : X ⟶ Y) (z : Circle) (p : |(toSimplicial (Type u)).obj X|) :
    toTop.map ((toSimplicial (Type u)).map f) (z • p) =
      z • toTop.map ((toSimplicial (Type u)).map f) p := by
  obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [circleExp_smul_realize_div, toTop_map_realize, toTop_map_realize, circleExp_smul_realize_div]

/-- **The realization of cyclic sets, as a functor to spaces with an action of the circle.** The
action is jointly continuous, by `TauCeti.ConnesCyclicObject.continuous_realization_ρ`. -/
-- Exposed because the statements about the action and about the realizations of morphisms use that
-- the space underlying `realization.obj X` is `|(toSimplicial _).obj X|`.
@[expose]
noncomputable def realization : ConnesCyclicObject (Type u) ⥤ Action TopCat.{u} Circle :=
  -- In the proofs below, multiplication in `End` is composition, and the map given by `z` is
  -- `z • ·`, by definition.
  (toSimplicial (Type u) ⋙ toTop).toAction
    (fun X ↦
      { toFun z := End.of (TopCat.ofHom
          ⟨fun p : |(toSimplicial (Type u)).obj X| ↦ z • p, continuous_const_smul z⟩)
        map_one' := by ext p; exact one_smul Circle (α := |(toSimplicial (Type u)).obj X|) p
        map_mul' z w := by ext p; exact mul_smul (β := |(toSimplicial (Type u)).obj X|) z w p })
    fun z _ _ f ↦ by ext p; exact toTop_map_smul f z p

/-- The space underlying the realization of a cyclic set. -/
@[simp]
lemma realization_obj_V (X : ConnesCyclicObject (Type u)) :
    (realization.obj X).V = |(toSimplicial (Type u)).obj X| :=
  Functor.toAction_obj_V _ _ _ X

/-- The endomorphism of the realization given by an element `z` of the circle is the action of
`z`. -/
@[simp]
lemma realization_obj_ρ_apply (z : Circle) (p : |(toSimplicial (Type u)).obj X|) :
    (((realization.obj X).ρ z).asHom : |(toSimplicial (Type u)).obj X| ⟶ _) p = z • p :=
  (rfl)

/-- The map underlying the realization of a morphism of cyclic sets. -/
@[simp]
lemma realization_map_hom (f : X ⟶ Y) :
    (realization.map f).hom = toTop.map ((toSimplicial (Type u)).map f) :=
  Functor.toAction_map_hom _ _ _ f

/-- The space underlying the realization of a cyclic set is the realization of its underlying
simplicial set, functorially. -/
lemma realization_comp_forget :
    realization.{u} ⋙ Action.forget _ _ = toSimplicial (Type u) ⋙ toTop :=
  Functor.toAction_comp_forget _ _ _

/-- The action of the circle on the values of the functor `realization` is jointly continuous. -/
lemma continuous_realization_ρ (X : ConnesCyclicObject (Type u)) :
    Continuous fun p : Circle × (realization.obj X).V ↦ ((realization.obj X).ρ p.1).asHom p.2 :=
  (continuous_smul (M := Circle) (X := |(toSimplicial (Type u)).obj X|)).congr fun p ↦
    (realization_obj_ρ_apply p.1 p.2).symm

/-! ### Fixed points -/

section Fixed

variable {A : Type u}

/-- The circle acts trivially on the realization of a constant cyclic set. -/
@[simp]
lemma smul_eq_self_of_const (z : Circle)
    (p : |(toSimplicial (Type u)).obj ((Functor.const _).obj A)|) : z • p = p := by
  obtain ⟨n, a, F, rfl⟩ := exists_realize_eq p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨i, hi⟩ := ((t / (2 * π)) +ᵥ F).exists_cutsAt
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  rw [circleExp_smul_realize_div, realize_eq a hi, realize_eq a hj]
  -- The simplicial set underlying a constant cyclic set is constant, by definition of restriction.
  exact (toTopObjMk_const A a _).trans (toTopObjMk_const A a _).symm

/-- A morphism from a constant cyclic set realizes to a map into the fixed points of the circle. -/
lemma smul_toTop_map_const (s : (Functor.const _).obj A ⟶ X) (z : Circle)
    (p : |(toSimplicial (Type u)).obj ((Functor.const _).obj A)|) :
    z • toTop.map ((toSimplicial (Type u)).map s) p =
      toTop.map ((toSimplicial (Type u)).map s) p := by
  rw [← toTop_map_smul, smul_eq_self_of_const]

end Fixed

section Pointed

variable (Z : ConnesCyclicObject Pointed.{u})

/-- The base points of a cyclic pointed set, as a morphism from the constant cyclic set. -/
private def pointHom : (Functor.const _).obj PUnit.{u + 1} ⟶ Z ⋙ forget Pointed.{u} where
  app a := ↾fun _ ↦ (Z.obj a).point
  naturality _ _ f := by
    ext
    -- By definition, both sides are values of the map underlying `Z.map f` at base points.
    exact (Z.map f).map_point.symm

/-- The base point of the realization of a cyclic pointed set: the vertex given by the base point of
the pointed set of `0`-simplices. -/
noncomputable def realizationPoint : |(toSimplicial (Type u)).obj (Z ⋙ forget Pointed.{u})| :=
  toTopPoint (X := (toSimplicial (Type u)).obj (Z ⋙ forget Pointed.{u}))
    (Z.obj (op (CyclicCategory.mk 0))).point

/-- The base point of the realization is the point of the vertex given by the base point. -/
lemma realizationPoint_def : realizationPoint Z =
    toTopPoint (X := (toSimplicial (Type u)).obj (Z ⋙ forget Pointed.{u}))
      (Z.obj (op (CyclicCategory.mk 0))).point :=
  (rfl)

/-- The base point `realizationPoint Z` is the base point of the realization of the pointed
simplicial set underlying `Z`. -/
lemma toTop_map_fromForgetIso_realizationPoint :
    toTop.map (PointedSSet.fromForgetIso.hom.app ((toSimplicial Pointed.{u}).obj Z))
      (PointedSSet.fromSimplicialPointed.obj ((toSimplicial Pointed.{u}).obj Z)).realizationPoint =
        realizationPoint Z := by
  rw [PointedSSet.realizationPoint_def, realizationPoint_def]
  -- The simplicial set underlying `Z ⋙ forget Pointed` is, by definition, that of the simplicial
  -- pointed set underlying `Z`.
  exact (toTop_map_toTopPoint _ _).trans
    (congrArg toTopPoint (PointedSSet.fromForgetIso_hom_app_point _ _))

/-- **The base point of the realization of a cyclic pointed set is fixed by the circle.** -/
@[simp]
lemma smul_realizationPoint (z : Circle) : z • realizationPoint Z = realizationPoint Z := by
  have h : realizationPoint Z = toTop.map ((toSimplicial (Type u)).map (pointHom Z))
      (toTopPoint (X := (toSimplicial (Type u)).obj ((Functor.const _).obj PUnit)) PUnit.unit) := by
    rw [realizationPoint_def]
    -- By definition of `pointHom`, its value on `0`-simplices is the base point.
    exact (toTop_map_toTopPoint ((toSimplicial (Type u)).map (pointHom Z)) _).symm
  rw [h, smul_toTop_map_const]

variable {Z} in
/-- The realization of a morphism of cyclic pointed sets preserves the base points. -/
@[simp]
lemma toTop_map_realizationPoint {W : ConnesCyclicObject Pointed.{u}} (f : Z ⟶ W) :
    toTop.map ((toSimplicial (Type u)).map (Functor.whiskerRight f (forget Pointed.{u})))
      (realizationPoint Z) = realizationPoint W := by
  rw [realizationPoint_def, realizationPoint_def]
  -- By definition of whiskering, the map on `0`-simplices is the map underlying `f.app _`.
  exact (toTop_map_toTopPoint _ _).trans (congrArg toTopPoint (f.app _).map_point)

end Pointed

end ConnesCyclicObject

end TauCeti
