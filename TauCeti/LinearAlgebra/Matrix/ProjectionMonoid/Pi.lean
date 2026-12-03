/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.StarRingHom
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.KZero

/-!
# The projection monoid and `K₀` of a finite product

Let `R : ι → Type*` be a finite family of star rings. A matrix over `∀ i, R i` is a family of
matrices over the `R i`, and a matrix projection `P` over `∀ i, R i` is the sum of its components
embedded through the single-coordinate inclusions `R i → ∀ i, R i`. These summands are pairwise
star-orthogonal, so their classes add up to the class of `P`
(`TauCeti.ProjectionMonoid.sum_map_single_map_eval`). Hence the evaluations `∀ i, R i → R i`
induce isomorphisms `V(∀ i, R i) ≃+ ∀ i, V(R i)` (`TauCeti.ProjectionMonoid.piEquiv`) and
`K₀(∀ i, R i) ≃+ ∀ i, K₀(R i)` (`TauCeti.ProjectionKZero.piEquiv`), with inverses the sums of the
maps induced by the inclusions. This is the finite-product form of
`TauCeti.ProjectionMonoid.prodEquiv` and `TauCeti.ProjectionKZero.prodEquiv`.

## Main statements

* `TauCeti.ProjectionMonoid.sum_map_single_map_eval`: every class in `V(∀ i, R i)` is the sum of
  the images under the inclusions of its images under the evaluations.
* `TauCeti.ProjectionMonoid.piEquiv`: `V(∀ i, R i) ≃+ ∀ i, V(R i)`.
* `TauCeti.ProjectionKZero.piEquiv`: `K₀(∀ i, R i) ≃+ ∀ i, K₀(R i)`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  §5.2.
-/

public section

open Matrix Algebra
open scoped Function StarRing

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, NonUnitalSemiring (R i)]
  [∀ i, StarRing (R i)]

namespace ProjectionMonoid

variable {m : Type*} [Fintype m]

/-- The evaluation at `i` undoes the inclusion of the coordinate `i` on `V`. -/
@[simp]
theorem map_eval_map_single_self (i : ι) (x : ProjectionMonoid (R i)) :
    map (NonUnitalStarRingHom.eval R i) (map (NonUnitalStarRingHom.single R i) x) = x := by
  rw [map_map, NonUnitalStarRingHom.eval_comp_single_self, map_id, AddMonoidHom.id_apply]

/-- The evaluation at `j` kills the image of the inclusion of a different coordinate `i` on `V`.
-/
@[simp]
theorem map_eval_map_single_of_ne {i j : ι} (h : j ≠ i) (x : ProjectionMonoid (R i)) :
    map (NonUnitalStarRingHom.eval R j) (map (NonUnitalStarRingHom.single R i) x) = 0 := by
  rw [map_map, NonUnitalStarRingHom.eval_comp_single_of_ne R h]
  exact map_eq_zero_of_forall_eq_zero NonUnitalStarRingHom.zero_apply x

variable [Fintype ι]

/-- Every class in `V(∀ i, R i)` is the sum of the images under the inclusions of its images under
the evaluations. -/
theorem sum_map_single_map_eval (x : ProjectionMonoid (∀ i, R i)) :
    ∑ i, map (NonUnitalStarRingHom.single R i) (map (NonUnitalStarRingHom.eval R i) x) = x := by
  induction x using ind with
  | mk _ p hp =>
    simp only [map_mk]
    -- The summands `(p.map (eval i)).map (single i)` are pairwise orthogonal and add up to `p`.
    have hq (i : ι) := (hp.matrix_map (NonUnitalStarRingHom.eval R i)).matrix_map
      (NonUnitalStarRingHom.single R i)
    have horth : ((Finset.univ : Finset ι) : Set ι).Pairwise
        ((· ⋆⟂ ·) on fun i ↦ (p.map (NonUnitalStarRingHom.eval R i)).map
          (NonUnitalStarRingHom.single R i)) := by
      intro i _ j _ hij
      rw [Function.onFun, ((hq i).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hq j).isSelfAdjoint)]
      ext a b k
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply,
        NonUnitalStarRingHom.eval_apply, NonUnitalStarRingHom.single_apply, Finset.sum_apply,
        Pi.mul_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hk : k = i
      · subst hk
        rw [Pi.single_eq_of_ne hij, mul_zero]
      · rw [Pi.single_eq_of_ne hk, zero_mul]
    have hsum : ∑ i, (p.map (NonUnitalStarRingHom.eval R i)).map
        (NonUnitalStarRingHom.single R i) = p := by
      ext a b k
      simp [Matrix.sum_apply, Finset.sum_apply]
    rw [← mk_sum_of_pairwise_isStarOrtho hq horth]
    simp only [hsum]

variable (R) in
/-- **The projection monoid of a finite product**: `V(∀ i, R i) ≃+ ∀ i, V(R i)`, induced by the
evaluations, with inverse the sum of the maps induced by the single-coordinate inclusions. -/
noncomputable def piEquiv : ProjectionMonoid (∀ i, R i) ≃+ ∀ i, ProjectionMonoid (R i) where
  toFun x i := map (NonUnitalStarRingHom.eval R i) x
  invFun y := ∑ i, map (NonUnitalStarRingHom.single R i) (y i)
  left_inv := sum_map_single_map_eval
  right_inv y := funext fun j ↦ by
    dsimp only
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij ↦ map_eval_map_single_of_ne hij.symm _)
      (by simp), map_eval_map_single_self]
  map_add' x y := funext fun i ↦ by simp

/-- The isomorphism `V(∀ i, R i) ≃+ ∀ i, V(R i)` is induced by the evaluations. -/
@[simp]
theorem piEquiv_apply (x : ProjectionMonoid (∀ i, R i)) (i : ι) :
    piEquiv R x i = map (NonUnitalStarRingHom.eval R i) x :=
  (rfl)

/-- The inverse of `V(∀ i, R i) ≃+ ∀ i, V(R i)` is the sum of the maps induced by the inclusions.
-/
@[simp]
theorem piEquiv_symm_apply (y : ∀ i, ProjectionMonoid (R i)) :
    (piEquiv R).symm y = ∑ i, map (NonUnitalStarRingHom.single R i) (y i) :=
  (rfl)

/-- The class in `∀ i, V(R i)` of a matrix projection over `∀ i, R i` is the family of the classes
of its components. -/
theorem piEquiv_mk {p : Matrix m m (∀ i, R i)} (hp : IsStarProjection p) (i : ι) :
    piEquiv R (mk p hp) i = mk (p.map (NonUnitalStarRingHom.eval R i)) (hp.matrix_map _) :=
  map_mk _ hp

end ProjectionMonoid

namespace ProjectionKZero

open ProjectionMonoid

/-- The evaluation at `i` undoes the inclusion of the coordinate `i` on `K₀`. -/
@[simp]
theorem map_eval_map_single_self (i : ι) (x : ProjectionKZero (R i)) :
    map (NonUnitalStarRingHom.eval R i) (map (NonUnitalStarRingHom.single R i) x) = x := by
  rw [map_map, NonUnitalStarRingHom.eval_comp_single_self, map_id, AddMonoidHom.id_apply]

/-- The evaluation at `j` kills the image of the inclusion of a different coordinate `i` on
`K₀`. -/
@[simp]
theorem map_eval_map_single_of_ne {i j : ι} (h : j ≠ i) (x : ProjectionKZero (R i)) :
    map (NonUnitalStarRingHom.eval R j) (map (NonUnitalStarRingHom.single R i) x) = 0 := by
  rw [map_map, NonUnitalStarRingHom.eval_comp_single_of_ne R h,
    map_eq_zero_of_forall_eq_zero NonUnitalStarRingHom.zero_apply, AddMonoidHom.zero_apply]

variable [Fintype ι]

/-- Every class in `K₀(∀ i, R i)` is the sum of the images under the inclusions of its images
under the evaluations. -/
theorem sum_map_single_map_eval (x : ProjectionKZero (∀ i, R i)) :
    ∑ i, map (NonUnitalStarRingHom.single R i) (map (NonUnitalStarRingHom.eval R i) x) = x := by
  have h : ∑ i, (map (NonUnitalStarRingHom.single R i)).comp (map (NonUnitalStarRingHom.eval R i))
      = AddMonoidHom.id _ :=
    GrothendieckAddGroup.addHom_ext fun y ↦ by
      simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, map_of, ← map_sum,
        ProjectionMonoid.sum_map_single_map_eval, AddMonoidHom.id_apply]
  simpa only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    using DFunLike.congr_fun h x

variable (R) in
/-- **`K₀` of a finite product**: `K₀(∀ i, R i) ≃+ ∀ i, K₀(R i)`, induced by the evaluations,
with inverse the sum of the maps induced by the single-coordinate inclusions. -/
noncomputable def piEquiv : ProjectionKZero (∀ i, R i) ≃+ ∀ i, ProjectionKZero (R i) where
  toFun x i := map (NonUnitalStarRingHom.eval R i) x
  invFun y := ∑ i, map (NonUnitalStarRingHom.single R i) (y i)
  left_inv := sum_map_single_map_eval
  right_inv y := funext fun j ↦ by
    dsimp only
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij ↦ map_eval_map_single_of_ne hij.symm _)
      (by simp), map_eval_map_single_self]
  map_add' x y := funext fun i ↦ by simp

/-- The isomorphism `K₀(∀ i, R i) ≃+ ∀ i, K₀(R i)` is induced by the evaluations. -/
@[simp]
theorem piEquiv_apply (x : ProjectionKZero (∀ i, R i)) (i : ι) :
    piEquiv R x i = map (NonUnitalStarRingHom.eval R i) x :=
  (rfl)

/-- The inverse of `K₀(∀ i, R i) ≃+ ∀ i, K₀(R i)` is the sum of the maps induced by the
inclusions. -/
@[simp]
theorem piEquiv_symm_apply (y : ∀ i, ProjectionKZero (R i)) :
    (piEquiv R).symm y = ∑ i, map (NonUnitalStarRingHom.single R i) (y i) :=
  (rfl)

-- Not `@[simp]`: the simp normal form of `Algebra.GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, as for `TauCeti.ProjectionKZero.map_of_mk`.
/-- The class in `∀ i, K₀(R i)` of a matrix projection over `∀ i, R i` is the family of the
classes of its components. -/
theorem piEquiv_of_mk {m : Type*} [Fintype m] {p : Matrix m m (∀ i, R i)}
    (hp : IsStarProjection p) (i : ι) :
    piEquiv R (GrothendieckAddGroup.of (mk p hp)) i =
      GrothendieckAddGroup.of (mk (p.map (NonUnitalStarRingHom.eval R i)) (hp.matrix_map _)) :=
  map_of_mk _ hp

end ProjectionKZero

end TauCeti
