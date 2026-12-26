/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Common kernels of raising operators

Let `H` be an endomorphism of a vector space over a field of characteristic zero, and let the
endomorphisms `E i` raise the eigenvalues of `H` by positive integers `c i`, that is
`⁅H, E i⁆ = c i • E i`. Then every nonzero finite-dimensional subspace stable under `H` and the
`E i` contains a nonzero vector killed by all the `E i`. This produces the highest vectors of
representations of reductive Lie algebras. The eigenvalues of `H` need not lie in the field.

## Main results

* `Module.End.exists_ne_zero_forall_apply_eq_zero_of_lie_eq_smul`: on a nonzero finite-dimensional
  space, the raising operators have a common nonzero kernel vector.
* `Submodule.exists_mem_ne_zero_forall_apply_eq_zero_of_lie_eq_smul`: a nonzero
  finite-dimensional stable subspace meets the common kernel of the raising operators.
-/

public section

open Module

variable {K M κ : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- **Raising operators have a common kernel.** In characteristic zero, let `⁅H, E i⁆ = c i • E i`
with integers `c i > 0`, for endomorphisms `H` and `E i` of a nonzero finite-dimensional space.
Then there is a nonzero vector killed by all the `E i`. -/
theorem Module.End.exists_ne_zero_forall_apply_eq_zero_of_lie_eq_smul [FiniteDimensional K M]
    [Nontrivial M] {H : End K M} {E : κ → End K M} {c : κ → ℤ} (hc : ∀ i, 0 < c i)
    (hE : ∀ i, ⁅H, E i⁆ = (c i : K) • E i) : ∃ x : M, x ≠ 0 ∧ ∀ i, E i x = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  -- the integral eigenvalues of `ad H` with an eigenvector `T` that does not kill `v`
  set S : Set ℤ := {k | ∃ T : End K M, ⁅H, T⁆ = (k : K) • T ∧ T v ≠ 0}
  have hS : S.Finite := by
    refine ((End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H)).preimage
      Int.cast_injective.injOn).subset ?_
    rintro k ⟨T, hT, hTv⟩
    refine End.hasEigenvalue_of_hasEigenvector (x := T) (End.hasEigenvector_iff.2
      ⟨End.mem_eigenspace_iff.2 hT, ?_⟩)
    rintro rfl
    exact hTv rfl
  obtain ⟨k, ⟨T, hT, hTv⟩, hmax⟩ := hS.exists_maximal ⟨0, 1, by simp [Ring.lie_def], by simpa⟩
  refine ⟨T v, hTv, fun i ↦ by_contra fun hi ↦ ?_⟩
  -- otherwise `E i * T` has the larger eigenvalue `c i + k`
  have hmem : c i + k ∈ S := ⟨E i * T, by
    rw [Ring.lie_def] at hT ⊢
    have hEi := hE i
    rw [Ring.lie_def] at hEi
    calc H * (E i * T) - E i * T * H
        = (H * E i - E i * H) * T + E i * (H * T - T * H) := by noncomm_ring
      _ = ((c i + k : ℤ) : K) • (E i * T) := by
        rw [hEi, hT, smul_mul_assoc, mul_smul_comm, Int.cast_add, add_smul], hi⟩
  have := hmax hmem (by linarith [hc i])
  linarith [hc i]

/-- **Raising operators have a common kernel on finite-dimensional subspaces.** In characteristic
zero, let `⁅H, E i⁆ = c i • E i` with integers `c i > 0`. A nonzero finite-dimensional subspace
stable under `H` and all the `E i` contains a nonzero vector killed by all the `E i`. -/
theorem Submodule.exists_mem_ne_zero_forall_apply_eq_zero_of_lie_eq_smul {V : Submodule K M}
    [FiniteDimensional K V] (hV : V ≠ ⊥) {H : End K M} {E : κ → End K M} {c : κ → ℤ}
    (hc : ∀ i, 0 < c i) (hE : ∀ i, ⁅H, E i⁆ = (c i : K) • E i) (hHV : Set.MapsTo H V V)
    (hEV : ∀ i, Set.MapsTo (E i) V V) : ∃ x ∈ V, x ≠ 0 ∧ ∀ i, E i x = 0 := by
  have := V.nontrivial_iff_ne_bot.2 hV
  obtain ⟨x, hx0, hx⟩ := End.exists_ne_zero_forall_apply_eq_zero_of_lie_eq_smul
    (H := H.restrict hHV) (E := fun i ↦ (E i).restrict (hEV i)) hc fun i ↦
      LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hE i) (x : M))
  exact ⟨x, x.property, by simpa using hx0, fun i ↦ congrArg Subtype.val (hx i)⟩
