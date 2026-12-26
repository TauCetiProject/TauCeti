/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Graded
public import TauCeti.Algebra.Polynomial.Laurent.AEval
public import TauCeti.Algebra.Polynomial.Laurent.Specialization
import Mathlib.RingTheory.AlgebraTower

/-!
# The Laurent coefficient ring acting on the graded Grothendieck group

The grading shift `{1}` of a graded exact category acts on its exact Grothendieck group by the
automorphism `TauCeti.GradedExactStructure.shiftEquiv`, and iterating it gives the `ℤ`-action
`TauCeti.GradedExactStructure.shiftZPow`.  Repackaging that `ℤ`-action as a module structure over
`ℤ[q,q⁻¹] = LaurentPolynomial ℤ` is what turns graded `K₀` into the lattice on which a `q`-Euler
form can live.

`TauCeti.LaurentK0 E` is the graded Grothendieck group of a graded exact category `E` carrying that
module structure.  It is `TauCeti.LaurentAEval E.shiftEquiv`, the exact Grothendieck group
`TauCeti.ExactK0 E.toExactStructure` with the Laurent variable acting by the grading shift, moved
across by the additive equivalence `TauCeti.LaurentK0.ofExactK0`: no new group is constructed, and
no relation is added.  The separate type exists only because the module structure depends on the
grading shift, which the underlying exact structure does not remember.  The defining property is
`TauCeti.LaurentK0.T_smul`, the normalization `[M{n}] = qⁿ [M]`.

The universal property `TauCeti.LaurentK0.lift` is the `ℤ[q,q⁻¹]`-linear form of the graded
one: for a `ℤ[q,q⁻¹]`-module `N`, the `ℤ[q,q⁻¹]`-linear maps out of `LaurentK0 E` are exactly the
conflation-additive invariants `a` with `a(M{1}) = q · a(M)`, that is, the shift-compatible
invariants of `TauCeti.GradedExactStructure.ShiftInvariant` for the automorphism
`TauCeti.laurentTAut ℤ N` of multiplication by `q`.

Specializing at `q = ε` for a unit `ε : ℤˣ`, that is at `q = 1` or `q = -1`, is the base change
`TauCeti.LaurentSpecialization ε (LaurentK0 E)` along evaluation at `ε`.  There the grading shift
acts by the scalar `ε`, so at `q = -1` it changes the sign of a class and at `q = 1` it fixes it.

Forgetting the grading along a conflation-exact functor `F` into an ungraded exact category with
`{1} ⋙ F ≅ F` identifies the classes of `M` and `M{1}`, so it factors through the specialization
at `q = 1`: this is `TauCeti.LaurentK0.forgetGrading`.  The factored map need not be an
isomorphism; `TauCeti.LaurentK0.forgetGradingEquiv` gives sufficient hypotheses under which it is,
namely lifting of ungraded conflations up to isomorphism and equality at `q = 1` of the classes of
graded objects with isomorphic images.

## Main definitions

* `TauCeti.LaurentK0`: the graded exact Grothendieck group as a `ℤ[q,q⁻¹]`-module.
* `TauCeti.LaurentK0.ofExactK0`: the additive equivalence with the underlying exact `K₀`.
* `TauCeti.LaurentK0.of`: the class `[M]` of an object.
* `TauCeti.LaurentK0.exactK0Basis`: the `ℤ`-basis of exact `K₀` formed by all the shifts of a
  `ℤ[q,q⁻¹]`-basis of graded `K₀`.
* `TauCeti.LaurentK0.map`: the `ℤ[q,q⁻¹]`-linear map induced by a graded conflation-exact functor.
* `TauCeti.LaurentK0.mapEquiv`: the isomorphism induced by a graded exact equivalence.
* `TauCeti.LaurentK0.forgetGrading`: forgetting the grading, as a map out of graded `K₀` specialized
  at `q = 1`.
* `TauCeti.LaurentK0.forgetGradingEquiv`: the same map as an isomorphism, under sufficient
  hypotheses.

## Main results

* `TauCeti.LaurentK0.T_smul`: `qⁿ · [M] = [M{n}]`, and its generating cases
  `TauCeti.LaurentK0.T_one_smul_of` and `TauCeti.LaurentK0.T_neg_one_smul_of`.
* `TauCeti.LaurentK0.lift`: the universal property over the Laurent coefficient ring.
* `TauCeti.LaurentK0.of_conflation`: the defining relation `[M₂] = [M₁] + [M₃]` of a conflation.
* `TauCeti.LaurentK0.hom_ext`: a `ℤ[q,q⁻¹]`-linear map out of `LaurentK0 E` is determined by its
  values on object classes.
* `TauCeti.LaurentK0.map_surjective`: an essentially surjective graded conflation-exact functor
  induces a surjection of graded Grothendieck groups.
* `TauCeti.LaurentK0.mk_ofExactK0_shiftZPow`: the shift/sign formula `[M{n}] = εⁿ[M]` after
  specializing at `q = ε`; at `q = -1` a shift changes the sign of a class, at `q = 1` it does not
  change the class.
* `TauCeti.LaurentK0.hom_ext_laurentSpecialization`: a map out of specialized graded `K₀` is
  determined by its values on object classes.
* `TauCeti.LaurentK0.forgetGrading_mk_ofExactK0`: the map induced on exact `K₀` by forgetting the
  grading factors through the specialization at `q = 1`.
* `TauCeti.LaurentK0.forgetGrading_injective_iff`: the factored map is injective exactly when the
  classes killed by forgetting the grading are the differences `[x{1}] - [x]`.

## References

* Zsuzsanna Dancso and Anthony Licata, "Koszul algebras and flow lattices", *Journal of
  Combinatorial Theory, Series A* 185 (2022), Section 2.2, Definition 2.3, where the graded
  Grothendieck group is presented as a `ℤ[q,q⁻¹]`-module with `[M{1}] = q[M]`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits
open LaurentPolynomial hiding C

universe w w' w'' v v' v'' u u' u''

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- **The graded Grothendieck group of a graded exact category, over the Laurent coefficient
ring.**  The underlying additive group is the exact Grothendieck group of the underlying exact
structure; the grading shift makes it a module over `ℤ[q,q⁻¹]`, with `q` acting as `[M] ↦ [M{1}]`.

It is `TauCeti.LaurentAEval E.shiftEquiv`: a separate type is needed because a
`ℤ[q,q⁻¹]`-module structure is determined by an automorphism of the group, and
`ExactK0 E.toExactStructure` does not mention the grading shift.  Use
`TauCeti.LaurentK0.ofExactK0` to move between the two views. -/
@[expose] def LaurentK0 (E : GradedExactStructure C) : Type w := LaurentAEval E.shiftEquiv

namespace LaurentK0

variable (E : GradedExactStructure C)

instance : AddCommGroup (LaurentK0 E) :=
  inferInstanceAs (AddCommGroup (LaurentAEval E.shiftEquiv))

/-- **The Laurent coefficient ring acts on the graded Grothendieck group**, the variable acting
by the grading shift. -/
noncomputable instance : Module (LaurentPolynomial ℤ) (LaurentK0 E) :=
  inferInstanceAs (Module (LaurentPolynomial ℤ) (LaurentAEval E.shiftEquiv))

/-- **The graded Grothendieck group is the exact one.**  Moving a class across this equivalence
changes nothing but which module structure is in scope. -/
noncomputable def ofExactK0 : ExactK0 E.toExactStructure ≃+ LaurentK0 E :=
  LaurentAEval.of E.shiftEquiv

/-- **`qⁿ · [M] = [M{n}]`**: the Laurent variable acts on the graded Grothendieck group by the
grading shift, and its `n`-th power by the `n`-fold shift.  This normalization determines the
module structure. -/
@[simp]
theorem T_smul (n : ℤ) (x : ExactK0 E.toExactStructure) :
    (T n : LaurentPolynomial ℤ) • ofExactK0 E x = ofExactK0 E (E.shiftZPow n x) := by
  rw [GradedExactStructure.shiftZPow_apply]
  exact LaurentAEval.T_smul_of E.shiftEquiv n x

/-- The class `[M]` of an object in the graded Grothendieck group. -/
noncomputable def of (X : C) : LaurentK0 E :=
  ofExactK0 E (ExactK0.of X)

@[simp]
lemma ofExactK0_exactK0_of (X : C) : ofExactK0 E (ExactK0.of X) = of E X :=
  (rfl)

/-- Isomorphic objects have the same class. -/
theorem of_congr {X Y : C} (e : X ≅ Y) : of E X = of E Y := by
  rw [← ofExactK0_exactK0_of, ← ofExactK0_exactK0_of, ExactK0.of_congr e]

/-- **The defining relation of graded `K₀`**: the class of the middle term of a conflation is the
sum of the classes of its outer terms.  The grading plays no role, so this is
`ExactK0.of_conflation` moved across `TauCeti.LaurentK0.ofExactK0`. -/
theorem of_conflation {S : ShortComplex C} (hS : E.toExactStructure.Conflation S) :
    of E S.X₂ = of E S.X₁ + of E S.X₃ := by
  rw [← ofExactK0_exactK0_of, ExactK0.of_conflation hS, map_add, ofExactK0_exactK0_of,
    ofExactK0_exactK0_of]

/-- The class of a finite biproduct in graded `K₀` is the sum of the classes of its summands. -/
@[simp]
theorem of_biproduct {J : Type*} [Fintype J] (f : J → C) [HasBiproduct f] :
    of E (⨁ f) = ∑ j, of E (f j) := by
  rw [← ofExactK0_exactK0_of, ExactK0.of_biproduct, map_sum]
  simp_rw [ofExactK0_exactK0_of]

/-- **`q · [M] = [M{1}]`.** -/
@[simp]
theorem T_one_smul_of (X : C) :
    (T 1 : LaurentPolynomial ℤ) • of E X = of E (E.shift.functor.obj X) := by
  rw [← ofExactK0_exactK0_of, T_smul, GradedExactStructure.shiftZPow_one_apply_of,
    ofExactK0_exactK0_of]

/-- **`q⁻¹ · [M] = [M{-1}]`.** -/
@[simp]
theorem T_neg_one_smul_of (X : C) :
    (T (-1) : LaurentPolynomial ℤ) • of E X = of E (E.shift.inverse.obj X) := by
  rw [← ofExactK0_exactK0_of, T_smul, GradedExactStructure.shiftZPow_neg_one_apply_of,
    ofExactK0_exactK0_of]

/-- **A `ℤ[q,q⁻¹]`-linear map out of the graded Grothendieck group is determined by its values on
object classes**, because those classes generate the underlying group. -/
theorem hom_ext {N : Type*} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]
    {f g : LaurentK0 E →ₗ[LaurentPolynomial ℤ] N} (h : ∀ X : C, f (of E X) = g (of E X)) :
    f = g := by
  refine LinearMap.ext fun x => ?_
  have key : f.toAddMonoidHom.comp (ofExactK0 E).toAddMonoidHom =
      g.toAddMonoidHom.comp (ofExactK0 E).toAddMonoidHom :=
    ExactK0.hom_ext fun X => by simpa using h X
  simpa using DFunLike.congr_fun key ((ofExactK0 E).symm x)

section Basis

variable {E} {ι : Type*}

/-- **The shifts of a Laurent basis form an integral basis.**  If the classes `b i` form a basis of
the graded Grothendieck group over `ℤ[q,q⁻¹]`, then the classes `b i {n}`, for `n : ℤ`, form a
basis of the underlying abelian group. -/
noncomputable def exactK0Basis (b : Module.Basis ι (LaurentPolynomial ℤ) (LaurentK0 E)) :
    Module.Basis (ℤ × ι) ℤ (ExactK0 E.toExactStructure) :=
  ((AddMonoidAlgebra.basis ℤ ℤ).smulTower b).map (ofExactK0 E).symm.toIntLinearEquiv

/-- The vector of `TauCeti.LaurentK0.exactK0Basis` at `(n, i)` is the `n`-fold shift of `b i`. -/
@[simp]
theorem exactK0Basis_apply (b : Module.Basis ι (LaurentPolynomial ℤ) (LaurentK0 E))
    (i : ℤ × ι) :
    exactK0Basis b i = E.shiftZPow i.1 ((ofExactK0 E).symm (b i.2)) := by
  apply (ofExactK0 E).injective
  rw [← T_smul]
  simp [exactK0Basis, single_eq_C_mul_T]

/-- The coordinate at `(n, i)` is the coefficient of `qⁿ` in the Laurent coordinate at `i`. -/
@[simp]
theorem exactK0Basis_repr_apply (b : Module.Basis ι (LaurentPolynomial ℤ) (LaurentK0 E))
    (x : ExactK0 E.toExactStructure) (i : ℤ × ι) :
    (exactK0Basis b).repr x i = (b.repr (ofExactK0 E x) i.2).coeff i.1 := by
  -- Mathlib has no lemma for the coordinates in `AddMonoidAlgebra.basis`, hence the unfolding.
  simp [exactK0Basis, AddMonoidAlgebra.basis]

end Basis

section UniversalProperty

variable {E}
variable {N : Type*} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]

/-- An additive map out of the exact Grothendieck group which turns the grading shift into
multiplication by `q` turns the whole `ℤ`-action into multiplication by `qⁿ`. -/
theorem map_shiftZPow (f : ExactK0 E.toExactStructure →+ N)
    (hf : ∀ x, f (E.shiftEquiv x) = (T 1 : LaurentPolynomial ℤ) • f x) (n : ℤ)
    (x : ExactK0 E.toExactStructure) :
    f (E.shiftZPow n x) = (T n : LaurentPolynomial ℤ) • f x := by
  have hsymm : ∀ y, f (E.shiftEquiv.symm y) = (T (-1) : LaurentPolynomial ℤ) • f y := fun y => by
    have hy := hf (E.shiftEquiv.symm y)
    rw [AddEquiv.apply_symm_apply] at hy
    rw [hy, smul_smul, ← T_add]
    simp
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [GradedExactStructure.shiftZPow_add_one_apply, hf, ih, smul_smul, ← T_add,
        add_comm 1 (k : ℤ)]
  | pred k ih =>
      rw [GradedExactStructure.shiftZPow_sub_one_apply, hsymm, ih, smul_smul, ← T_add]
      have h : (-1 : ℤ) + (-(k : ℤ)) = -(k : ℤ) - 1 := by ring
      rw [h]

variable (E) in
/-- The `ℤ[q,q⁻¹]`-linear map underlying `TauCeti.LaurentK0.lift`. -/
private noncomputable def liftAux (a : GradedExactStructure.ShiftInvariant E (laurentTAut ℤ N)) :
    LaurentK0 E →ₗ[LaurentPolynomial ℤ] N :=
  LaurentAEval.lift a.lift fun x => by simpa using a.lift_shiftEquiv x

@[simp] private lemma liftAux_of (a : GradedExactStructure.ShiftInvariant E (laurentTAut ℤ N))
    (X : C) : liftAux E a (of E X) = a.obj X :=
  (LaurentAEval.lift_of _ _ (ExactK0.of X)).trans (a.lift_of X)

variable (E) in
/-- **The universal property of graded `K₀` over the Laurent coefficient ring.**  For a
`ℤ[q,q⁻¹]`-module `N`, the `ℤ[q,q⁻¹]`-linear maps out of `LaurentK0 E` correspond bijectively to
the conflation-additive invariants whose value on `M{1}` is `q` times the value on `M`.

This is the universal property `TauCeti.GradedExactStructure.ShiftInvariant.liftEquiv` of a
shift-compatible invariant, with the abstract automorphism of the target replaced by the one the
coefficient ring supplies. -/
noncomputable def lift :
    GradedExactStructure.ShiftInvariant E (laurentTAut ℤ N) ≃
      (LaurentK0 E →ₗ[LaurentPolynomial ℤ] N) where
  toFun := liftAux E
  invFun g :=
    (GradedExactStructure.ShiftInvariant.liftEquiv (laurentTAut ℤ N)).symm
      ⟨g.toAddMonoidHom.comp (ofExactK0 E).toAddMonoidHom, fun x => by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, laurentTAut_apply,
          LinearMap.toAddMonoidHom_coe]
        conv_rhs => rw [← map_smul g, T_smul]
        simp⟩
  left_inv a := by
    ext X
    simp
  right_inv g := hom_ext E fun X => by simp

@[simp]
lemma lift_of (a : GradedExactStructure.ShiftInvariant E (laurentTAut ℤ N)) (X : C) :
    lift E a (of E X) = a.obj X :=
  liftAux_of a X

@[simp]
lemma lift_symm_apply_obj (g : LaurentK0 E →ₗ[LaurentPolynomial ℤ] N) (X : C) :
    ((lift E).symm g).obj X = g (of E X) := by
  simp [lift]

end UniversalProperty

section Functoriality

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]
variable {E} {E' : GradedExactStructure D} {F : C ⥤ D} [F.Additive]

/-- **A graded conflation-exact functor induces a `ℤ[q,q⁻¹]`-linear map** of graded Grothendieck
groups: the shift-equivariance `TauCeti.GradedExactStructure.map_shiftEquiv` of the induced map
on exact `K₀` is exactly `q`-linearity. -/
noncomputable def map (h : GradedConflationExact E E' F) :
    LaurentK0 E →ₗ[LaurentPolynomial ℤ] LaurentK0 E' :=
  LaurentAEval.lift ((ofExactK0 E').toAddMonoidHom.comp (ExactK0.map F h.isConflationExact))
    fun x => by
    simp [GradedExactStructure.map_shiftEquiv h]

@[simp]
lemma map_of (h : GradedConflationExact E E' F) (X : C) :
    map h (of E X) = of E' (F.obj X) :=
  (LaurentAEval.lift_of _ _ (ExactK0.of X)).trans <| by
    rw [AddMonoidHom.comp_apply, ExactK0.map_of, AddEquiv.coe_toAddMonoidHom,
      ofExactK0_exactK0_of]

/-- On the underlying exact Grothendieck groups, the map induced by a graded conflation-exact
functor is the map induced by the underlying conflation-exact functor. -/
@[simp]
theorem map_ofExactK0 (h : GradedConflationExact E E' F) (x : ExactK0 E.toExactStructure) :
    map h (ofExactK0 E x) = ofExactK0 E' (ExactK0.map F h.isConflationExact x) :=
  LaurentAEval.lift_of _ _ x

/-- An essentially surjective graded conflation-exact functor induces a surjection of graded
Grothendieck groups. -/
theorem map_surjective [F.EssSurj] (h : GradedConflationExact E E' F) :
    Function.Surjective (map h) := by
  intro y
  obtain ⟨z, rfl⟩ := (ofExactK0 E').surjective y
  obtain ⟨x, rfl⟩ := ExactK0.map_surjective F h.isConflationExact z
  exact ⟨ofExactK0 E x, map_ofExactK0 h x⟩

/-- **The identity functor induces the identity map** of graded Grothendieck groups. -/
@[simp]
theorem map_id : map (GradedConflationExact.id E) = LinearMap.id :=
  hom_ext E fun X => by simp

variable {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
  [HasBinaryBiproducts K] [EssentiallySmall.{w''} K]

/-- **`LaurentK0.map` is functorial**: a composite of graded conflation-exact functors induces the
composite `ℤ[q,q⁻¹]`-linear map. -/
@[simp]
theorem map_comp {E'' : GradedExactStructure K} {H : D ⥤ K} [H.Additive]
    (h : GradedConflationExact E E' F) (h' : GradedConflationExact E' E'' H) :
    map (h.comp h') = (map h').comp (map h) :=
  hom_ext E fun X => by simp

end Functoriality

section Invariance

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]
variable {E} {E' : GradedExactStructure D}

/-- **A graded exact equivalence induces an isomorphism of `ℤ[q,q⁻¹]`-modules.**  Graded `K₀` over
the Laurent coefficient ring is therefore an invariant of the graded exact category, not of a
presentation of it. -/
noncomputable def mapEquiv (h : GradedExactEquiv E E') :
    LaurentK0 E ≃ₗ[LaurentPolynomial ℤ] LaurentK0 E' :=
  LinearEquiv.ofLinearMap (map h.toGradedConflationExact) (map h.symm.toGradedConflationExact)
    (hom_ext E' fun X => by
      simp only [LinearMap.comp_apply, map_of, GradedExactEquiv.symm_equiv,
        Equivalence.symm_functor, LinearMap.id_coe, id_eq]
      exact of_congr E' (h.equiv.counitIso.app X))
    (hom_ext E fun X => by
      simp only [LinearMap.comp_apply, map_of, GradedExactEquiv.symm_equiv,
        Equivalence.symm_functor, LinearMap.id_coe, id_eq]
      exact of_congr E (h.equiv.unitIso.app X).symm)

@[simp]
lemma mapEquiv_of (h : GradedExactEquiv E E') (X : C) :
    mapEquiv h (of E X) = of E' (h.equiv.functor.obj X) := by
  simp [mapEquiv, LinearEquiv.ofLinearMap]

@[simp]
lemma mapEquiv_symm_of (h : GradedExactEquiv E E') (X : D) :
    (mapEquiv h).symm (of E' X) = of E (h.equiv.inverse.obj X) := by
  simp [mapEquiv, LinearEquiv.ofLinearMap, GradedExactEquiv.symm_equiv]

end Invariance

section Specialization

variable {E} (ε : ℤˣ)

/-- **The shift/sign formula of specialized graded `K₀`.**  After specializing at `q = ε`, the
`n`-fold grading shift multiplies a class by `εⁿ`.  At `q = -1` this is the sign `(-1)ⁿ`, and at
`q = 1` all shifts of an object have the same specialized class. -/
theorem mk_ofExactK0_shiftZPow (n : ℤ) (x : ExactK0 E.toExactStructure) :
    LaurentSpecialization.mk ε (ofExactK0 E (E.shiftZPow n x)) =
      ((ε ^ n : ℤˣ) : ℤ) • LaurentSpecialization.mk ε (ofExactK0 E x) := by
  rw [← T_smul, map_smul, LaurentSpecialization.mk_smul, laurentEval_T]

/-- After specializing at `q = ε`, the class of `M{1}` is `ε` times the class of `M`. -/
@[simp]
theorem mk_of_shift_functor_obj (X : C) :
    LaurentSpecialization.mk ε (of E (E.shift.functor.obj X)) =
      (ε : ℤ) • LaurentSpecialization.mk ε (of E X) := by
  rw [← ofExactK0_exactK0_of, ← GradedExactStructure.shiftZPow_one_apply_of,
    mk_ofExactK0_shiftZPow, zpow_one, ofExactK0_exactK0_of]

/-- **A map out of specialized graded `K₀` is determined by its values on object classes.** -/
@[ext]
theorem hom_ext_laurentSpecialization {A : Type*} [AddCommGroup A]
    {f g : LaurentSpecialization ε (LaurentK0 E) →ₗ[ℤ] A}
    (h : ∀ X : C, f (LaurentSpecialization.mk ε (of E X)) =
      g (LaurentSpecialization.mk ε (of E X))) :
    f = g := by
  refine LaurentSpecialization.hom_ext ε fun x => ?_
  have key : (f.toAddMonoidHom.comp (LaurentSpecialization.mk ε).toAddMonoidHom).comp
        (ofExactK0 E).toAddMonoidHom =
      (g.toAddMonoidHom.comp (LaurentSpecialization.mk ε).toAddMonoidHom).comp
        (ofExactK0 E).toAddMonoidHom :=
    ExactK0.hom_ext fun X => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
        LinearMap.toAddMonoidHom_coe, ofExactK0_exactK0_of]
      exact h X
  have hx := DFunLike.congr_fun key ((ofExactK0 E).symm x)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearMap.toAddMonoidHom_coe] at hx
  rwa [AddEquiv.apply_symm_apply] at hx

end Specialization

section ForgetGrading

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]
variable {E} {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

/-- **Forgetting the grading, through the specialization at `q = 1`.**  A conflation-exact functor
`F` into an ungraded exact category with `{1} ⋙ F ≅ F` induces a map from graded `K₀`, specialized
at `q = 1`, to the ungraded `K₀`, sending the specialized class of `M` to the class of `F M`.

By `TauCeti.LaurentK0.forgetGrading_mk_ofExactK0` this factors the map `ExactK0.map F` induced on
the underlying exact `K₀` through the specialization; it is not an isomorphism in general, see
`TauCeti.LaurentK0.forgetGradingEquiv` for sufficient hypotheses. -/
noncomputable def forgetGrading (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) :
    LaurentSpecialization (1 : ℤˣ) (LaurentK0 E) →ₗ[ℤ] ExactK0 E' :=
  LaurentSpecialization.lift 1
    ((ExactK0.map F hF).comp (ofExactK0 E).symm.toAddMonoidHom).toIntLinearMap fun x => by
      obtain ⟨z, rfl⟩ := (ofExactK0 E).surjective x
      rw [T_smul]
      simp [GradedExactStructure.map_shiftEquiv_of_commShift hF comm]

/-- **The forgetful map on graded `K₀` factors through the specialization at `q = 1`**: forgetting
the grading of a specialized class is the map induced by `F` on the underlying exact `K₀`. -/
@[simp]
theorem forgetGrading_mk_ofExactK0 (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) (x : ExactK0 E.toExactStructure) :
    forgetGrading hF comm (LaurentSpecialization.mk 1 (ofExactK0 E x)) = ExactK0.map F hF x := by
  simp [forgetGrading]

/-- Forgetting the grading sends the specialized class of `M` to the class of `F M`. -/
@[simp]
theorem forgetGrading_mk_of (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) (X : C) :
    forgetGrading hF comm (LaurentSpecialization.mk 1 (of E X)) = ExactK0.of (F.obj X) := by
  rw [← ofExactK0_exactK0_of, forgetGrading_mk_ofExactK0, ExactK0.map_of]

/-- **When forgetting the grading is injective at `q = 1`.**  The map out of specialized graded `K₀`
is injective exactly when the kernel of the map before specialization consists of the differences
`[x{1}] - [x]`, which are always in it. -/
theorem forgetGrading_injective_iff (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F) :
    Function.Injective (forgetGrading hF comm) ↔
      (ExactK0.map F hF).ker = (E.shiftEquiv.toAddMonoidHom - AddMonoidHom.id _).range := by
  have hmk (x : ExactK0 E.toExactStructure) :
      LaurentSpecialization.mk (1 : ℤˣ) (ofExactK0 E x) = 0 ↔
        x ∈ (E.shiftEquiv.toAddMonoidHom - AddMonoidHom.id _).range := by
    rw [LaurentSpecialization.mk_eq_zero_iff, (ofExactK0 E).surjective.exists]
    simp [← map_sub]
  have hle : (E.shiftEquiv.toAddMonoidHom - AddMonoidHom.id _).range ≤
      (ExactK0.map F hF).ker := by
    rintro _ ⟨y, rfl⟩
    simp [GradedExactStructure.map_shiftEquiv_of_commShift hF comm]
  rw [injective_iff_map_eq_zero, (LaurentSpecialization.mk_surjective _).forall,
    (ofExactK0 E).surjective.forall]
  simp only [forgetGrading_mk_ofExactK0, hmk]
  exact ⟨fun h ↦ le_antisymm h hle, fun h x hx ↦ h ▸ hx⟩

/-- The inverse of `TauCeti.LaurentK0.forgetGrading`, as an additive invariant of the ungraded
category: an object `Y ≅ F M` is sent to the specialized class of `M`. -/
private noncomputable def forgetGradingInvInvariant [F.EssSurj]
    (hlift : ∀ S : ShortComplex D, E'.Conflation S → ∃ S' : ShortComplex C,
      E.Conflation S' ∧ Nonempty (F.obj S'.X₁ ≅ S.X₁) ∧ Nonempty (F.obj S'.X₂ ≅ S.X₂) ∧
        Nonempty (F.obj S'.X₃ ≅ S.X₃))
    (hclass : ∀ X X' : C, Nonempty (F.obj X ≅ F.obj X') →
      LaurentSpecialization.mk (1 : ℤˣ) (of E X) = LaurentSpecialization.mk 1 (of E X')) :
    ExactK0.AdditiveInvariant E' (LaurentSpecialization (1 : ℤˣ) (LaurentK0 E)) where
  obj Y := LaurentSpecialization.mk 1 (of E (F.objPreimage Y))
  map_conflation S hS := by
    obtain ⟨S', hS', ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := hlift S hS
    have key : ∀ (Y : D) (X : C), (F.obj X ≅ Y) →
        LaurentSpecialization.mk (1 : ℤˣ) (of E (F.objPreimage Y)) =
          LaurentSpecialization.mk 1 (of E X) := fun Y X e =>
      hclass _ _ ⟨F.objObjPreimageIso Y ≪≫ e.symm⟩
    rw [key _ _ e₁, key _ _ e₂, key _ _ e₃, of_conflation E hS', map_add]

/-- **Sufficient hypotheses for forgetting the grading to be an isomorphism at `q = 1`.**  Let `F`
be a conflation-exact functor into an ungraded exact category with `{1} ⋙ F ≅ F`.  Suppose that

* every conflation `Y₁ ↪ Y₂ ↠ Y₃` of the ungraded category lifts, up to isomorphism of each term,
  to a graded conflation `M₁ ↪ M₂ ↠ M₃` with `F Mᵢ ≅ Yᵢ` (applied to `0 ↪ Y ↠ Y`, this makes `F`
  essentially surjective), and
* two graded objects with isomorphic images under `F` have the same class at `q = 1`.

Then `TauCeti.LaurentK0.forgetGrading` is an isomorphism, whose inverse sends the class of `F M` to
the specialized class of `M`.  The second hypothesis is also necessary for injectivity. -/
noncomputable def forgetGradingEquiv (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F)
    (hlift : ∀ S : ShortComplex D, E'.Conflation S → ∃ S' : ShortComplex C,
      E.Conflation S' ∧ Nonempty (F.obj S'.X₁ ≅ S.X₁) ∧ Nonempty (F.obj S'.X₂ ≅ S.X₂) ∧
        Nonempty (F.obj S'.X₃ ≅ S.X₃))
    (hclass : ∀ X X' : C, Nonempty (F.obj X ≅ F.obj X') →
      LaurentSpecialization.mk (1 : ℤˣ) (of E X) = LaurentSpecialization.mk 1 (of E X')) :
    LaurentSpecialization (1 : ℤˣ) (LaurentK0 E) ≃ₗ[ℤ] ExactK0 E' :=
  haveI : F.EssSurj := ExactStructure.essSurj_of_lift_conflation fun S hS => by
    obtain ⟨S', _, _, h₂, _⟩ := hlift S hS
    exact ⟨S'.X₂, h₂⟩
  LinearEquiv.ofLinearMap (forgetGrading hF comm)
    (ExactK0.lift (forgetGradingInvInvariant hlift hclass)).toIntLinearMap
    (LinearMap.toAddMonoidHom_injective <| ExactK0.hom_ext fun Y => by
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
        AddMonoidHom.coe_toIntLinearMap, ExactK0.lift_of, LinearMap.id_coe, id_eq]
      exact (forgetGrading_mk_of hF comm _).trans (ExactK0.of_congr (F.objObjPreimageIso Y)))
    (hom_ext_laurentSpecialization 1 fun X => by
      simp only [LinearMap.coe_comp, Function.comp_apply, forgetGrading_mk_of,
        AddMonoidHom.coe_toIntLinearMap, ExactK0.lift_of, LinearMap.id_coe, id_eq]
      exact hclass _ _ ⟨F.objObjPreimageIso (F.obj X)⟩)

/-- The forward linear map of `TauCeti.LaurentK0.forgetGradingEquiv` is
`TauCeti.LaurentK0.forgetGrading`. -/
@[simp]
theorem forgetGradingEquiv_toLinearMap (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F)
    (hlift : ∀ S : ShortComplex D, E'.Conflation S → ∃ S' : ShortComplex C,
      E.Conflation S' ∧ Nonempty (F.obj S'.X₁ ≅ S.X₁) ∧ Nonempty (F.obj S'.X₂ ≅ S.X₂) ∧
        Nonempty (F.obj S'.X₃ ≅ S.X₃))
    (hclass : ∀ X X' : C, Nonempty (F.obj X ≅ F.obj X') →
      LaurentSpecialization.mk (1 : ℤˣ) (of E X) = LaurentSpecialization.mk 1 (of E X')) :
    (forgetGradingEquiv hF comm hlift hclass).toLinearMap = forgetGrading hF comm :=
  by simp [forgetGradingEquiv]

/-- The inverse of `TauCeti.LaurentK0.forgetGradingEquiv` sends the class of `F M` to the
specialized class of `M`. -/
@[simp]
lemma forgetGradingEquiv_symm_of (hF : E.toExactStructure.IsConflationExact E' F)
    (comm : E.shift.functor ⋙ F ≅ F)
    (hlift : ∀ S : ShortComplex D, E'.Conflation S → ∃ S' : ShortComplex C,
      E.Conflation S' ∧ Nonempty (F.obj S'.X₁ ≅ S.X₁) ∧ Nonempty (F.obj S'.X₂ ≅ S.X₂) ∧
        Nonempty (F.obj S'.X₃ ≅ S.X₃))
    (hclass : ∀ X X' : C, Nonempty (F.obj X ≅ F.obj X') →
      LaurentSpecialization.mk (1 : ℤˣ) (of E X) = LaurentSpecialization.mk 1 (of E X'))
    (X : C) :
    (forgetGradingEquiv hF comm hlift hclass).symm (ExactK0.of (F.obj X)) =
      LaurentSpecialization.mk 1 (of E X) := by
  rw [LinearEquiv.symm_apply_eq]
  exact (forgetGrading_mk_of hF comm X).symm

end ForgetGrading

end LaurentK0

end TauCeti
