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

* `TauCeti.ConnesCyclicObject.realize`: the characteristic maps on the paracyclic simplices.
* The instances of `MulAction Circle` and `ContinuousSMul Circle` on the realization of a cyclic
  set.
* `TauCeti.ConnesCyclicObject.realization`: the realization as a functor to spaces with an action of
  the circle.
* `TauCeti.ConnesCyclicObject.realizationPoint`: the base point of the realization of a cyclic
  pointed set.

## Main results

* `TauCeti.ConnesCyclicObject.circleExp_smul_realize`: the formula for the action.
* `TauCeti.ConnesCyclicObject.toTop_map_smul`: morphisms of cyclic sets realize to equivariant maps.
* `TauCeti.ConnesCyclicObject.smul_eq_self_of_const`: the action on the realization of a constant
  cyclic set is trivial.
* `TauCeti.ConnesCyclicObject.smul_realizationPoint`: the base point of the realization of a cyclic
  pointed set is fixed.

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

/-! ### Characteristic maps -/

/-- The characteristic map of a simplex `x` of a cyclic set `X`, from the topological paracyclic
simplex to the realization of `X`. -/
noncomputable def realize (x : X.obj (op (CyclicCategory.mk n))) (F : ParacyclicSimplex n) :
    |(toSimplicial (Type u)).obj X| :=
  ParacyclicCategory.realize (X := toCyclic.op ⋙ X) x F

/-- On the topological simplex, `realize x` is the characteristic map of the simplicial set. -/
@[simp]
lemma realize_ofStdSimplex (x : X.obj (op (CyclicCategory.mk n)))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    realize x (.ofStdSimplex w) = toTopObjMk (X := (toSimplicial (Type u)).obj X) x w :=
  ParacyclicCategory.realize_ofStdSimplex (X := toCyclic.op ⋙ X) x w

/-- The characteristic maps are natural in the paracyclic category. -/
@[simp]
lemma realize_map (f : ParacyclicCategory.mk m ⟶ ParacyclicCategory.mk n)
    (x : X.obj (op (CyclicCategory.mk n))) (F : ParacyclicSimplex m) :
    realize (X.map (toCyclic.map f).op x) F = realize x (F.map f) :=
  ParacyclicCategory.realize_map (X := toCyclic.op ⋙ X) f x F

/-- The characteristic maps are continuous. -/
@[fun_prop]
lemma continuous_realize (x : X.obj (op (CyclicCategory.mk n))) : Continuous (realize x) :=
  ParacyclicCategory.continuous_realize (X := toCyclic.op ⋙ X) x

/-- Every point of the realization is a value of a characteristic map. -/
lemma exists_realize_eq (p : |(toSimplicial (Type u)).obj X|) :
    ∃ (n : ℕ) (x : X.obj (op (CyclicCategory.mk n))) (F : ParacyclicSimplex n), realize x F = p :=
  ParacyclicCategory.exists_realize_eq (X := toCyclic.op ⋙ X) p

/-- The realization of a morphism of cyclic sets commutes with the characteristic maps. -/
@[simp]
lemma toTop_map_realize (f : X ⟶ Y) (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) :
    toTop.map ((toSimplicial (Type u)).map f) (realize x F) = realize (f.app _ x) F :=
  ParacyclicCategory.toTop_map_realize (Functor.whiskerLeft toCyclic.op f) x F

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

/-- The action of `ℝ` on the realization of the underlying paracyclic set, as an action on the
realization of a cyclic set. The two spaces are equal by definition: restriction along `Δ ⥤ Λ` is
restriction along `Λ_∞ ⥤ Λ` followed by restriction along `Δ ⥤ Λ_∞`. -/
private noncomputable def translate (θ : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    |(toSimplicial (Type u)).obj X| :=
  (fun q : |ParacyclicCategory.fromSimplex.op ⋙ toCyclic.op ⋙ X| ↦ θ +ᵥ q) p

private lemma translate_realize (θ : ℝ) (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) : translate θ (realize x F) = realize x (θ +ᵥ F) :=
  ParacyclicCategory.vadd_realize (X := toCyclic.op ⋙ X) θ x F

private lemma continuous_translate :
    Continuous fun p : ℝ × |(toSimplicial (Type u)).obj X| ↦ translate p.1 p.2 :=
  continuous_vadd (M := ℝ) (X := |ParacyclicCategory.fromSimplex.op ⋙ toCyclic.op ⋙ X|)

private lemma translate_add (θ η : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    translate (θ + η) p = translate θ (translate η p) :=
  add_vadd (G := ℝ) (P := |ParacyclicCategory.fromSimplex.op ⋙ toCyclic.op ⋙ X|) θ η p

private lemma translate_zero (p : |(toSimplicial (Type u)).obj X|) : translate 0 p = p :=
  zero_vadd ℝ (α := |ParacyclicCategory.fromSimplex.op ⋙ toCyclic.op ⋙ X|) p

private lemma periodic_translate (p : |(toSimplicial (Type u)).obj X|) :
    Function.Periodic (translate · p) 1 := fun θ ↦ by
  obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
  simp only [translate_realize, add_comm θ, add_vadd, realize_one_vadd]

private lemma translate_eq_of_exp_eq {θ η : ℝ}
    (h : Circle.exp (2 * π * θ) = Circle.exp (2 * π * η)) (p : |(toSimplicial (Type u)).obj X|) :
    translate θ p = translate η p := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  obtain rfl : θ = η + k * 1 := mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)
  exact (periodic_translate p).int_mul k η

private lemma exp_two_pi_mul_arg_div (z : Circle) :
    Circle.exp (2 * π * (Complex.arg z / (2 * π))) = z := by
  rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]

/-- **The action of the circle on the realization of a cyclic set.** The element `exp (2πiθ)` acts
by translation of the topological paracyclic simplices by `θ`
(`TauCeti.ConnesCyclicObject.circleExp_smul_realize`). -/
@[no_expose]
noncomputable instance : MulAction Circle |(toSimplicial (Type u)).obj X| where
  smul z p := translate (Complex.arg z / (2 * π)) p
  one_smul p := (translate_eq_of_exp_eq (by simp) p).trans (translate_zero p)
  mul_smul z w p := by
    refine (translate_eq_of_exp_eq ?_ p).trans (translate_add _ _ p)
    rw [mul_add, Circle.exp_add]
    simp only [exp_two_pi_mul_arg_div]

private lemma circleExp_smul (θ : ℝ) (p : |(toSimplicial (Type u)).obj X|) :
    Circle.exp (2 * π * θ) • p = translate θ p :=
  translate_eq_of_exp_eq (exp_two_pi_mul_arg_div _) p

/-- The element `exp (2πiθ)` of the circle acts by translation by `θ`. -/
lemma circleExp_smul_realize (θ : ℝ) (x : X.obj (op (CyclicCategory.mk n)))
    (F : ParacyclicSimplex n) :
    Circle.exp (2 * π * θ) • realize x F = realize x (θ +ᵥ F) :=
  (circleExp_smul θ _).trans (translate_realize θ x F)

instance : ContinuousSMul Circle |(toSimplicial (Type u)).obj X| where
  continuous_smul := by
    have hq : IsOpenQuotientMap fun θ : ℝ ↦ Circle.exp (2 * π * θ) :=
      IsOpenQuotientMap.comp (g := Circle.exp)
        ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
        (Homeomorph.mulLeft₀ _ two_pi_pos.ne').isOpenQuotientMap
    refine (hq.prodMap .id).continuous_comp_iff.1 (continuous_translate.congr fun p ↦ ?_)
    exact (circleExp_smul p.1 p.2).symm

/-- The realization of a morphism of cyclic sets commutes with the actions of the circle. -/
@[simp]
lemma toTop_map_smul (f : X ⟶ Y) (z : Circle) (p : |(toSimplicial (Type u)).obj X|) :
    toTop.map ((toSimplicial (Type u)).map f) (z • p) =
      z • toTop.map ((toSimplicial (Type u)).map f) p := by
  obtain ⟨n, x, F, rfl⟩ := exists_realize_eq p
  rw [← exp_two_pi_mul_arg_div z, circleExp_smul_realize, toTop_map_realize, toTop_map_realize,
    circleExp_smul_realize]

/-- **The realization of cyclic sets, as a functor to spaces with an action of the circle.** The
action is jointly continuous, by the instance of `ContinuousSMul` above. -/
@[expose]
noncomputable def realization : ConnesCyclicObject (Type u) ⥤ Action TopCat.{u} Circle where
  obj X :=
    { V := |(toSimplicial (Type u)).obj X|
      ρ :=
        { toFun z := End.of (TopCat.ofHom ⟨(z • ·), continuous_const_smul z⟩)
          map_one' := by ext p; exact one_smul _ p
          map_mul' z w := by ext p; exact mul_smul z w p } }
  map f :=
    { hom := toTop.map ((toSimplicial (Type u)).map f)
      comm z := by ext p; exact toTop_map_smul f z p }

/-- The endomorphism of the realization given by an element `z` of the circle is the action of
`z`. -/
lemma realization_obj_ρ_apply (z : Circle) (p : |(toSimplicial (Type u)).obj X|) :
    (((realization.obj X).ρ z).asHom : |(toSimplicial (Type u)).obj X| ⟶ _) p = z • p :=
  rfl

/-- The space underlying the realization of a cyclic set is the realization of its underlying
simplicial set. -/
lemma realization_comp_forget :
    realization.{u} ⋙ Action.forget _ _ = toSimplicial (Type u) ⋙ toTop :=
  rfl

/-! ### Fixed points -/

section Fixed

variable {A : Type u}

/-- The points of a simplex of a constant simplicial set coincide. -/
private lemma toTopObjMk_const (a : A) (w w' : StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk (X := (toSimplicial (Type u)).obj ((Functor.const _).obj A)) (n := n) a w =
      toTopObjMk (X := (toSimplicial (Type u)).obj ((Functor.const _).obj A)) (n := n) a w' := by
  -- Both are points of the degeneracy of the vertex `a` along `[n] ⟶ [0]`.
  have h (v : StdSimplex ℝ (Fin (n + 1))) := toTopObjMk_map
    (X := (toSimplicial (Type u)).obj ((Functor.const _).obj A))
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) a v
  exact (h w).trans ((congrArg _ (Subsingleton.elim _ _)).trans (h w').symm)

/-- The circle acts trivially on the realization of a constant cyclic set. -/
@[simp]
lemma smul_eq_self_of_const (z : Circle)
    (p : |(toSimplicial (Type u)).obj ((Functor.const _).obj A)|) : z • p = p := by
  obtain ⟨n, a, F, rfl⟩ := exists_realize_eq p
  rw [← exp_two_pi_mul_arg_div z, circleExp_smul_realize]
  obtain ⟨i, hi⟩ := ((Complex.arg z / (2 * π)) +ᵥ F).exists_cutsAt
  obtain ⟨j, hj⟩ := F.exists_cutsAt
  exact (ParacyclicCategory.realize_eq (X := toCyclic.op ⋙ (Functor.const _).obj A) a hi).trans
    ((toTopObjMk_const a _ _).trans
      (ParacyclicCategory.realize_eq (X := toCyclic.op ⋙ (Functor.const _).obj A) a hj).symm)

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
    exact (Z.map f).map_point.symm

/-- The base point of the realization of a cyclic pointed set: the vertex given by the base point of
the pointed set of `0`-simplices. -/
noncomputable def realizationPoint : |(toSimplicial (Type u)).obj (Z ⋙ forget Pointed.{u})| :=
  toTopObjMk (X := (toSimplicial (Type u)).obj (Z ⋙ forget Pointed.{u})) (n := 0)
    (Z.obj (op (CyclicCategory.mk 0))).point default

/-- **The base point of the realization of a cyclic pointed set is fixed by the circle.** -/
@[simp]
lemma smul_realizationPoint (z : Circle) : z • realizationPoint Z = realizationPoint Z := by
  have h : realizationPoint Z = toTop.map ((toSimplicial (Type u)).map (pointHom Z))
      (toTopObjMk (X := (toSimplicial (Type u)).obj ((Functor.const _).obj PUnit)) (n := 0)
        PUnit.unit default) :=
    (toTop_map_toTopObjMk ((toSimplicial (Type u)).map (pointHom Z)) _ _).symm
  rw [h, smul_toTop_map_const]

variable {Z} in
/-- The realization of a morphism of cyclic pointed sets preserves the base points. -/
@[simp]
lemma toTop_map_realizationPoint {W : ConnesCyclicObject Pointed.{u}} (f : Z ⟶ W) :
    toTop.map ((toSimplicial (Type u)).map (Functor.whiskerRight f (forget Pointed.{u})))
      (realizationPoint Z) = realizationPoint W :=
  (toTop_map_toTopObjMk _ _ _).trans
    (congrArg (toTopObjMk (X := (toSimplicial (Type u)).obj (W ⋙ forget Pointed.{u})) (n := 0) ·
      default) (f.app _).map_point)

end Pointed

end ConnesCyclicObject

end TauCeti
