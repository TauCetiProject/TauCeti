/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Submodules and the action of matrices on tuples

Square matrices act on tuples `m → V` of elements of a module `V`.

A linear system with an invertible matrix can be solved in every module: if the right-hand sides
lie in a submodule, so do the unknowns.

The tuples with entries in one submodule of `V` are stable under all matrices, and every stable
submodule of `m → V` is of this form: this is the part of Morita equivalence that concerns
submodules. For a product of matrix algebras, of sizes `m i`, acting on `∀ i, m i → V i` through its
factors, a stable submodule is a product of such submodules, one for each factor.

## Main results

* `Matrix.nonsing_inv_sum_smul`: inverse-matrix cancellation on a family in a module.
* `Matrix.mem_of_forall_sum_smul_mem`: the unknowns of a linear system with invertible matrix lie in
  every submodule that contains the right-hand sides.
* `Matrix.Module.smul_apply_mem`: a matrix preserves the tuples with entries in a submodule.
* `Submodule.eq_pi_pi_comap_single_of_forall_smul_mem`: the submodules of `∀ i, m i → V i` stable
  under a family which spans the product of matrix algebras `∀ i, Matrix (m i) (m i) R`.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {A : Matrix n n R}

/-- Applying an invertible square matrix and then its nonsingular inverse to a family in
an `R`-module recovers every entry. -/
theorem nonsing_inv_sum_smul {M : Type*} [AddCommMonoid M] [Module R M]
    (hA : IsUnit A.det) (v : n → M) (i : n) :
    ∑ j, A⁻¹ i j • ∑ l, A j l • v l = v i := by
  rw [← sum_mul_apply_smul, nonsing_inv_mul A hA]
  simp [Matrix.one_apply, ite_smul]

/-- If a square matrix is invertible, then a vector with entries in a module has its entries in a
submodule as soon as the image of the vector under the matrix does. -/
theorem mem_of_forall_sum_smul_mem {M : Type*} [AddCommMonoid M] [Module R M] {N : Submodule R M}
    (hA : IsUnit A.det) {y : n → M} (h : ∀ i, ∑ j, A i j • y j ∈ N) (i : n) : y i ∈ N := by
  rw [← nonsing_inv_sum_smul hA y i]
  exact sum_mem fun j _ => N.smul_mem _ (h j)

/-- A square matrix acting on tuples preserves those with entries in a submodule. The coefficients
of the submodule may be a larger algebra `A` than those of the matrix. -/
theorem Module.smul_apply_mem {R A m V : Type*} [Ring R] [Semiring A] [SMul R A] [Fintype m]
    [DecidableEq m] [AddCommGroup V] [Module A V] [Module R V] [IsScalarTower R A V]
    {P : Submodule A V} (y : Matrix m m R) {x : m → V} (hx : ∀ a, x a ∈ P) (a : m) :
    (y • x) a ∈ P := by
  rw [Module.smul_apply]
  exact sum_mem fun b _ ↦ P.smul_of_tower_mem (y a b) (hx b)

end Matrix

open scoped Matrix.Module in
/-- **Submodules stable under a product of matrix algebras.** If the family `ρ` spans the product
of matrix algebras `∀ i, Matrix (m i) (m i) R`, a submodule `N` of `∀ i, m i → V i` stable under `ρ`
is a product over `i` and `m i` of submodules of `V i` which do not depend on the index in `m i`.
They are the intersections of `N` with the axes at any fixed indices `a₀ i` of `m i`.

The coefficients of `N` may be a larger algebra `A` than those of the matrices. -/
theorem Submodule.eq_pi_pi_comap_single_of_forall_smul_mem {R A ι κ : Type*} [Ring R]
    [Semiring A] [SMul R A] [Finite ι] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, Module R (V i)] [∀ i, IsScalarTower R A (V i)] {ρ : κ → ∀ i, Matrix (m i) (m i) R}
    (hρ : Submodule.span R (Set.range ρ) = ⊤) {N : Submodule A (∀ i, m i → V i)}
    (hN : ∀ k, ∀ x ∈ N, ρ k • x ∈ N) (a₀ : ∀ i, m i) :
    N = Submodule.pi Set.univ fun i ↦ Submodule.pi Set.univ fun _ ↦
      (N.comap (LinearMap.single A (fun i ↦ m i → V i) i)).comap
        (LinearMap.single A (fun _ ↦ V i) (a₀ i)) := by
  have _ := Fintype.ofFinite ι
  have h (y : ∀ i, Matrix (m i) (m i) R) (x) (hx : x ∈ N) : y • x ∈ N := by
    have hy : y ∈ Submodule.span R (Set.range ρ) := hρ ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hN k x hx
    | zero => simp
    | add y z _ _ hy hz => rw [add_smul]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_assoc]; exact N.smul_of_tower_mem r hy
  have key (i : ι) (a b : m i) (x : ∀ i, m i → V i) :
      (Pi.single i (Matrix.single a b (1 : R)) : ∀ i, Matrix (m i) (m i) R) • x =
        Pi.single i (Pi.single a (x i b)) := by
    ext j : 1
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  ext x
  simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, Submodule.mem_comap,
    LinearMap.coe_single]
  refine ⟨fun hx i a ↦ key i (a₀ i) a x ▸ h _ x hx, fun hx ↦ ?_⟩
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ ↦ ?_
  rw [← Finset.univ_sum_single (x i), ← LinearMap.coe_single A (fun i ↦ m i → V i), map_sum]
  refine sum_mem fun a _ ↦ ?_
  simpa [key] using h (Pi.single i (Matrix.single a (a₀ i) (1 : R))) _ (hx i a)
