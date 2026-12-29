/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.DirectSum.FiniteSupport

/-!
# Composable tensor squares and quadratic relations

For the degree-one spaces `V i j` of a graded linear quiver, the square from `i` to `j`
is the direct sum of `V x j ⊗ V i x` over the middle vertex `x`. We write the last
arrow first, as in the composable words of a graded linear quiver. The construction
also works for any family of modules, independently of identities or higher weights.
The order agrees with the multiplication in Mazorchuk–Ovsienko–Stroppel,
*Quadratic duals, Koszul dual functors, and applications*, §4.1.

Composition in degree two induces a map out of this sum. Quadratic relations form
its kernel on the **whole** sum, allowing cancellation between different paths.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.Quadratic

noncomputable section

variable (R : Type*) [CommSemiring R] {ι : Type*}
  (V : ι → ι → Type*) [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]

/-- Length-two tensors of arrows from `i` to `j`, through an arbitrary intermediate vertex. -/
abbrev Square (i j : ι) : Type _ := ⨁ x, V x j ⊗[R] V i x

namespace Square

variable {V} {i j : ι}

/-- Include a composable pair, with the later arrow on the left. -/
def path (x : ι) (a : V x j) (b : V i x) : Square R V i j :=
  letI := Classical.typeDecidableEq ι
  lof R ι (fun x => V x j ⊗[R] V i x) x (a ⊗ₜ[R] b)

theorem path_eq_lof [d : DecidableEq ι] (x : ι) (a : V x j) (b : V i x) :
    path R x a b = lof R ι (fun x => V x j ⊗[R] V i x) x (a ⊗ₜ[R] b) := by
  unfold path
  rw [Subsingleton.elim d (Classical.typeDecidableEq ι)]

@[simp]
theorem path_zero_left (x : ι) (b : V i x) :
    path R x (0 : V x j) b = 0 := by
  classical
  simp only [path_eq_lof, zero_tmul, map_zero]

@[simp]
theorem path_zero_right (x : ι) (a : V x j) :
    path R x a (0 : V i x) = 0 := by
  classical
  simp only [path_eq_lof, tmul_zero, map_zero]

theorem path_add_left (x : ι) (a a' : V x j) (b : V i x) :
    path R x (a + a') b = path R x a b + path R x a' b := by
  classical
  simp only [path_eq_lof, add_tmul, map_add]

theorem path_add_right (x : ι) (a : V x j) (b b' : V i x) :
    path R x a (b + b') = path R x a b + path R x a b' := by
  classical
  simp only [path_eq_lof, tmul_add, map_add]

theorem path_smul_left (x : ι) (r : R) (a : V x j) (b : V i x) :
    path R x (r • a) b = r • path R x a b := by
  classical
  simp only [path_eq_lof, ← smul_tmul', map_smul]

theorem path_smul_right (x : ι) (r : R) (a : V x j) (b : V i x) :
    path R x a (r • b) = r • path R x a b := by
  classical
  simp only [path_eq_lof, tmul_smul, map_smul]

variable {R} {P : Type*} [AddCommMonoid P] [Module R P]

theorem path_ext {f g : Square R V i j →ₗ[R] P}
    (h : ∀ x (a : V x j) (b : V i x), f (path R x a b) = g (path R x a b)) : f = g := by
  classical
  refine linearMap_ext R fun x => TensorProduct.ext' fun a b => ?_
  simpa only [LinearMap.comp_apply, path_eq_lof] using h x a b

/-- Induction on sums of composable pure tensors. -/
@[elab_as_elim]
theorem path_induction_on {p : Square R V i j → Prop}
    (t : Square R V i j) (zero : p 0)
    (pair : ∀ x (a : V x j) (b : V i x), p (path R x a b))
    (add : ∀ x y, p x → p y → p (x + y)) : p t := by
  classical
  refine DirectSum.induction_on t zero (fun x z => ?_) add
  induction z using TensorProduct.inductionOn with
  | tmul a b => simpa only [path_eq_lof, lof_eq_of] using pair x a b
  | add z w hz hw => rw [map_add]; exact add _ _ hz hw

/-- The linear map induced by a family of bilinear operations on composable arrows. -/
def lift (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P) : Square R V i j →ₗ[R] P :=
  letI := Classical.typeDecidableEq ι
  toModule R ι P fun x => TensorProduct.lift (m x)

@[simp]
theorem lift_path (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P)
    (x : ι) (a : V x j) (b : V i x) :
    lift m (path R x a b) = m x a b := by
  let _ := Classical.typeDecidableEq ι
  rw [lift, path_eq_lof, toModule_lof, TensorProduct.lift.tmul]

/-- Linear maps out of the square are families of bilinear maps, without a
support condition on the family. -/
def liftEquiv :
    (∀ x, V x j →ₗ[R] V i x →ₗ[R] P) ≃ₗ[R] (Square R V i j →ₗ[R] P) :=
  letI := Classical.typeDecidableEq ι
  LinearEquiv.piCongrRight (fun x => TensorProduct.lift.equiv (.id R) (V x j) (V i x) P) ≪≫ₗ
    DFinsupp.lsum R

@[simp]
theorem liftEquiv_apply (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P) :
    liftEquiv m = lift m := by
  -- DirectSum.toModule is the forward map of DFinsupp.lsum.
  rfl

@[simp]
theorem liftEquiv_symm_apply (f : Square R V i j →ₗ[R] P)
    (x : ι) (a : V x j) (b : V i x) :
    liftEquiv.symm f x a b = f (path R x a b) := by
  rw [← lift_path (liftEquiv.symm f) x a b, ← liftEquiv_apply, LinearEquiv.apply_symm_apply]

/-- All quadratic relations for a multiplication with fixed endpoints. -/
def relations (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P) : Submodule R (Square R V i j) :=
  LinearMap.ker (lift m)

theorem relations_eq_ker (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P) :
    relations m = LinearMap.ker (lift m) := (rfl)

@[simp]
theorem mem_relations_iff (m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P) (t : Square R V i j) :
    t ∈ relations m ↔ lift m t = 0 := LinearMap.mem_ker

/-- Finite outgoing support at the source already bounds the possible middle vertices. -/
theorem finite_middle_of_outgoing
    (j : ι) (h : {x | Nontrivial (V i x)}.Finite) :
    {x | Nontrivial (V x j ⊗[R] V i x)}.Finite := by
  refine h.subset fun x hx => ?_
  by_contra hn
  have : Subsingleton (V i x) := not_nontrivial_iff_subsingleton.mp hn
  exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hx

/-- Finiteness of the square is local to the two endpoints. -/
theorem finite_square [∀ x, Module.Finite R (V x j)] [∀ x, Module.Finite R (V i x)]
    (h : {x | Nontrivial (V x j ⊗[R] V i x)}.Finite) :
    Module.Finite R (Square R V i j) := by
  classical
  apply DirectSum.finite_of_subsingleton_notMem (fun x => V x j ⊗[R] V i x) h.toFinset
  intro x hx
  exact not_nontrivial_iff_subsingleton.mp (by simpa using hx)

end Square

end

end TauCeti.Quadratic
