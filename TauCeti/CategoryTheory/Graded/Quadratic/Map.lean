/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Dual

/-!
# Maps on composable squares

An arrow map fixing the vertices acts on both factors of a composable pair.
Dualizing a map reverses its direction and gives the adjoint for the ordered
pairing. In particular the pairing for the reversed quiver, pulled back by
arrow evaluation, is the transpose of the original pairing.
-/

public section

open DirectSum TensorProduct Module

namespace TauCeti.Quadratic

noncomputable section

variable {R : Type*} [CommSemiring R] {ι : Type*}
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  {W : ι → ι → Type*} [∀ i j, AddCommMonoid (W i j)] [∀ i j, Module R (W i j)]
  {U : ι → ι → Type*} [∀ i j, AddCommMonoid (U i j)] [∀ i j, Module R (U i j)]
  (f : ∀ i j, V i j →ₗ[R] W i j) {i j : ι}

/-- Apply an arrow map at each of the two positions of a path. -/
def map (i j : ι) : Square R V i j →ₗ[R] Square R W i j :=
  lmap (M := fun x => V x j ⊗[R] V i x) (N := fun x => W x j ⊗[R] W i x)
    fun x => TensorProduct.map (f x j) (f i x)

@[simp]
theorem map_path (x : ι) (a : V x j) (b : V i x) :
    map f i j (path R x a b) = path R x (f x j a) (f i x b) := by
  classical
  rw [map, path_eq_lof, lmap_lof, TensorProduct.map_tmul, path_eq_lof]

@[simp]
theorem map_id (i j : ι) :
    map (fun u v => LinearMap.id (M := V u v) (R := R)) i j = LinearMap.id := by
  simp only [map, TensorProduct.map_id, DirectSum.lmap_id]

theorem map_comp (g : ∀ i j, W i j →ₗ[R] U i j) (i j : ι) :
    map (fun u v => g u v ∘ₗ f u v) i j = map g i j ∘ₗ map f i j := by
  simp only [map, TensorProduct.map_comp, DirectSum.lmap_comp]

/-- A map intertwining two multiplications takes relations to relations. -/
theorem map_relations_le {P Q : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] (g : P →ₗ[R] Q)
    {m : ∀ x, V x j →ₗ[R] V i x →ₗ[R] P} {n : ∀ x, W x j →ₗ[R] W i x →ₗ[R] Q}
    (h : ∀ x a b, g (m x a b) = n x (f x j a) (f i x b)) :
    (relations m).map (map f i j) ≤ relations n := by
  have e : lift n ∘ₗ map f i j = g ∘ₗ lift m := by
    apply path_ext
    intro x a b
    simp [h]
  rintro _ ⟨z, hz, rfl⟩
  apply (mem_relations_iff n _).2
  rw [← LinearMap.comp_apply]
  rw [e, LinearMap.comp_apply, (mem_relations_iff m z).1 hz, map_zero]

/-- Pull a path functional back by dualizing both arrows. -/
theorem pairing_map_dualMap (z : Square R (reverseDual R W) j i) (t : Square R V i j) :
    pairing R V i j
      (map (V := reverseDual R W) (W := reverseDual R V)
        (fun u v => (f v u).dualMap) j i z) t =
    pairing R W i j z (map f i j t) := by
  have e : pairing R V i j
      (map (V := reverseDual R W) (W := reverseDual R V)
        (fun u v => (f v u).dualMap) j i z) =
      pairing R W i j z ∘ₗ map f i j := by
    apply path_ext
    intro x a b
    rw [LinearMap.comp_apply, map_path, pairing_path, pairing_path, map, lmap_apply,
      ← TensorProduct.map_comm]
    simpa only [LinearMap.comp_apply, LinearMap.dualMap_apply, TensorProduct.map_tmul] using
      congr($(LinearMap.dualDistrib_comp_map_dualMap (f x j) (f i x))
        (TensorProduct.comm R _ _ (z x)) (a ⊗ₜ[R] b))
  rw [e, LinearMap.comp_apply]

/-- Evaluate each arrow in its bidual, preserving the original endpoints. -/
def evalMap (R : Type*) [CommSemiring R] (V : ι → ι → Type*)
    [∀ x y, AddCommMonoid (V x y)] [∀ x y, Module R (V x y)] (i j : ι) :
    Square R V i j →ₗ[R] Square R (reverseDual R (reverseDual R V)) i j :=
  map (W := reverseDual R (reverseDual R V)) (fun _ _ => Dual.eval R _) i j

@[simp]
theorem evalMap_path (x : ι) (a : V x j) (b : V i x) :
    evalMap R V i j (path R x a b) =
      path (V := reverseDual R (reverseDual R V)) R x (Dual.eval R _ a) (Dual.eval R _ b) :=
  map_path _ _ _ _

/-- Reflexivity at the incident arrows suffices for evaluation to be invertible,
even for an infinite set of middle vertices. -/
theorem evalMap_bijective [∀ x, IsReflexive R (V x j)] [∀ x, IsReflexive R (V i x)] :
    Function.Bijective (evalMap R V i j) := by
  have hb (x : ι) := TensorProduct.map_bijective (bijective_dual_eval R (V x j))
    (bijective_dual_eval R (V i x))
  unfold evalMap map
  exact ⟨(lmap_injective _).2 fun x => (hb x).1, (lmap_surjective _).2 fun x => (hb x).2⟩

/-- Evaluating both arrows pulls the reversed pairing back to the transpose
of the original pairing, without reflexivity assumptions. -/
theorem pairing_evalMap (t : Square R V i j) (z : Square R (reverseDual R V) j i) :
    pairing R (reverseDual R V) j i (evalMap R V i j t) z = pairing R V i j z t := by
  have e : pairing R (reverseDual R V) j i ∘ₗ evalMap R V i j = (pairing R V i j).flip := by
    apply path_ext
    intro x a b
    apply path_ext
    intro y c d
    by_cases h : x = y
    · subst y
      simp [mul_comm]
    · simp [h, Ne.symm h]
  exact DFunLike.congr_fun (DFunLike.congr_fun e t) z

end

end TauCeti.Quadratic
