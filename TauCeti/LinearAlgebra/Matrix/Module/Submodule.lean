/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Submodules and the action of matrices on tuples

Square matrices act on tuples `m → V` of elements of a module `V`.

A linear system with an invertible matrix can be solved in every module: if the right-hand sides
lie in a submodule, so do the unknowns.

A submodule of `m → V` stable under all matrices consists of the tuples with entries in one
submodule of `V`: this is the part of Morita equivalence that concerns submodules. For a product of
matrix algebras acting on `ι → m → V` through its factors, a stable submodule is a product of such
submodules, one for each factor.

## Main results

* `Matrix.mem_of_forall_sum_smul_mem`: the unknowns of a linear system with invertible matrix lie in
  every submodule that contains the right-hand sides.
* `Submodule.eq_pi_pi_comap_single_of_forall_smul_mem`: the submodules of `ι → m → V` stable under
  a family which spans the product of matrix algebras `ι → Matrix m m R`.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {A : Matrix n n R}

/-- If a square matrix is invertible, then a vector with entries in a module has its entries in a
submodule as soon as the image of the vector under the matrix does. -/
theorem mem_of_forall_sum_smul_mem {M : Type*} [AddCommMonoid M] [Module R M] {N : Submodule R M}
    (hA : IsUnit A.det) {y : n → M} (h : ∀ i, ∑ j, A i j • y j ∈ N) (i : n) : y i ∈ N := by
  have hy : y i = ∑ j, A⁻¹ i j • ∑ m, A j m • y m := by
    rw [← sum_mul_apply_smul, nonsing_inv_mul A hA]
    simp [Matrix.one_apply, ite_smul]
  rw [hy]
  exact sum_mem fun j _ => N.smul_mem _ (h j)

end Matrix

open scoped Matrix.Module in
/-- **Submodules stable under a product of matrix algebras.** If the family `ρ` spans the product
of matrix algebras `ι → Matrix m m R`, a submodule `N` of `ι → m → V` stable under `ρ` is a product
over `ι` and `m` of submodules of `V` which do not depend on the index in `m`. They are the
intersections of `N` with the axes at any fixed index `a₀` of `m`.

The coefficients of `N` may be a larger algebra `A` than those of the matrices. -/
theorem Submodule.eq_pi_pi_comap_single_of_forall_smul_mem {R A m ι V κ : Type*} [CommRing R]
    [Ring A] [Algebra R A] [Fintype m] [DecidableEq m] [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module A V] [Module R V] [IsScalarTower R A V] {ρ : κ → ι → Matrix m m R}
    (hρ : Submodule.span R (Set.range ρ) = ⊤) {N : Submodule A (ι → m → V)}
    (hN : ∀ k, ∀ x ∈ N, ρ k • x ∈ N) (a₀ : m) :
    N = Submodule.pi Set.univ fun i ↦ Submodule.pi Set.univ fun _ ↦
      (N.comap (LinearMap.single A (fun _ ↦ m → V) i)).comap
        (LinearMap.single A (fun _ ↦ V) a₀) := by
  have _ := Fintype.ofFinite ι
  have h (y : ι → Matrix m m R) (x) (hx : x ∈ N) : y • x ∈ N := by
    have hy : y ∈ Submodule.span R (Set.range ρ) := hρ ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hN k x hx
    | zero => simp
    | add y z _ _ hy hz => rw [add_smul]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_assoc]; exact N.smul_of_tower_mem r hy
  have key (i : ι) (a b : m) (x : ι → m → V) :
      (Pi.single i (Matrix.single a b (1 : R)) : ι → Matrix m m R) • x =
        Pi.single i (Pi.single a (x i b)) := by
    ext j : 1
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  ext x
  simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, Submodule.mem_comap,
    LinearMap.coe_single]
  refine ⟨fun hx i a ↦ key i a₀ a x ▸ h _ x hx, fun hx ↦ ?_⟩
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ ↦ ?_
  rw [← Finset.univ_sum_single (x i), ← LinearMap.coe_single A (fun _ ↦ m → V), map_sum]
  refine sum_mem fun a _ ↦ ?_
  simpa [key] using h (Pi.single i (Matrix.single a a₀ (1 : R))) _ (hx i a)
