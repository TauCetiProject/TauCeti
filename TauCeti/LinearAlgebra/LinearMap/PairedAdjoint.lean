/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Linear maps adjoint for a pairing

Let `S : X → Y` and `S' : Y → Z` be linear maps of vector spaces that are adjoint for a pairing
`βY` of `Y` with itself and a pairing `βZ` of `Z` with `X`, that is `βZ (S' y) x = βY y (S x)`. The
model is a differential operator `S` of order one between Sobolev spaces, `H^{s+1} → H^s`, and its
formal adjoint `S' : H^s → H^{s-1}`, with the pairings that extend the `L²` inner products. Here
`X ≠ Z`, and `ι : X → Z` is the inclusion.

Assume that `βY` is anisotropic, `βY y y ≠ 0` for `y ≠ 0`. Then the range of `S` meets the kernel
of `S'` trivially, and `S' ∘ S` has the kernel of `S`. If moreover `βZ (ι x) x ≠ 0` for `x ≠ 0`,
and `S' ∘ S` has finite-dimensional cokernel and index zero, then

* `Z = range (S' ∘ S) ⊕ ι (ker S)` (`LinearMap.isCompl_range_comp_map_ker_of_index_eq_zero`);
* `S' ∘ S u = z` is solvable exactly when `βZ z x = 0` for every `x ∈ ker S`
  (`LinearMap.mem_range_comp_iff_of_index_eq_zero`);
* `Y = range S ⊕ ker S'` (`LinearMap.isCompl_range_ker_of_index_eq_zero`).

No regularity theory for `S' ∘ S` is used, so the statements apply to operators with rough
coefficients. For a continuous pairing `βY` of a Banach space `Y` the last splitting is topological
(`ContinuousLinearMap.isTopCompl_range_ker_of_index_eq_zero`).
-/

public section

open Module

namespace LinearMap

variable {𝕜 X Y Z : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
  [AddCommGroup Z] [Module 𝕜 Z] {S : X →ₗ[𝕜] Y} {S' : Y →ₗ[𝕜] Z}
  {βY : Y →ₗ[𝕜] Y →ₗ[𝕜] 𝕜} {βZ : Z →ₗ[𝕜] X →ₗ[𝕜] 𝕜}

/-- An element of the range of `S'` pairs to zero with the kernel of `S`, for adjoint `S` and
`S'`. -/
private theorem pairing_apply_eq_zero_of_mem_ker (hadj : ∀ y x, βZ (S' y) x = βY y (S x)) (y : Y)
    {x : X} (hx : x ∈ ker S) : βZ (S' y) x = 0 := by
  rw [hadj, mem_ker.1 hx, map_zero]

/-- If `S` and `S'` are adjoint for a pairing `βZ` and an anisotropic pairing `βY`, the range of `S`
meets the kernel of `S'` trivially. -/
theorem disjoint_range_ker_of_pairing (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) : Disjoint (range S) (ker S') := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ hx
  exact hY _ ((hadj (S x) x).symm.trans (by rw [mem_ker.1 hx, map_zero, LinearMap.zero_apply]))

/-- If `S` and `S'` are adjoint for a pairing `βZ` and an anisotropic pairing `βY`, then `S' ∘ S`
has the kernel of `S`. -/
theorem ker_comp_eq_ker_of_pairing (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) : ker (S' ∘ₗ S) = ker S :=
  ker_comp_eq_ker_of_disjoint (disjoint_range_ker_of_pairing hadj hY)

variable {ι : X →ₗ[𝕜] Z}

/-- **The cokernel of `S' ∘ S`.** Let `S` and `S'` be adjoint for a pairing `βZ` and an anisotropic
pairing `βY`, and let `ι : X → Z` satisfy `βZ (ι x) x ≠ 0` for `x ≠ 0`. If `S' ∘ S` has
finite-dimensional cokernel and index zero, the image of `ker S` in `Z` is a complement of its
range. -/
theorem isCompl_range_comp_map_ker_of_index_eq_zero (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) (hι : ∀ x, βZ (ι x) x = 0 → x = 0)
    [FiniteDimensional 𝕜 (Z ⧸ range (S' ∘ₗ S))] (hi : (S' ∘ₗ S).index = 0) :
    IsCompl (range (S' ∘ₗ S)) ((ker S).map ι) := by
  have hinj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun x hx ↦
    hι x (by simp [hx])
  refine (Submodule.isCompl_of_disjoint_of_finrank_le ?_ ?_).symm
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨v, hv⟩
    rw [comp_apply] at hv
    rw [hι x (hv ▸ pairing_apply_eq_zero_of_mem_ker hadj (S v) hx), map_zero]
  · rw [← ((ker S).equivMapOfInjective ι hinj).finrank_eq]
    rw [index_eq_finrank_sub, ker_comp_eq_ker_of_pairing hadj hY] at hi
    omega

/-- **The solvability criterion.** Under the hypotheses of
`LinearMap.isCompl_range_comp_map_ker_of_index_eq_zero`, the equation `S' (S u) = z` has a solution
exactly when `z` pairs to zero with the kernel of `S`. -/
theorem mem_range_comp_iff_of_index_eq_zero (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) (hι : ∀ x, βZ (ι x) x = 0 → x = 0)
    [FiniteDimensional 𝕜 (Z ⧸ range (S' ∘ₗ S))] (hi : (S' ∘ₗ S).index = 0) {z : Z} :
    z ∈ range (S' ∘ₗ S) ↔ ∀ x ∈ ker S, βZ z x = 0 := by
  refine ⟨fun ⟨v, hv⟩ x hx ↦ hv ▸ pairing_apply_eq_zero_of_mem_ker hadj (S v) hx, fun hz ↦ ?_⟩
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_range_comp_map_ker_of_index_eq_zero hadj hY hι hi).sup_eq_top ▸
      Submodule.mem_top (x := z))
  have hx0 : x = 0 := hι x <| by
    have h := hz x hx
    rwa [map_add, LinearMap.add_apply, comp_apply, pairing_apply_eq_zero_of_mem_ker hadj (S v) hx,
      zero_add] at h
  exact ⟨v, by rw [hx0, map_zero, add_zero]⟩

/-- **The algebraic splitting `Y = range S ⊕ ker S'`.** Under the hypotheses of
`LinearMap.isCompl_range_comp_map_ker_of_index_eq_zero`, the kernel of `S'` is a complement of the
range of `S`. -/
theorem isCompl_range_ker_of_index_eq_zero (hadj : ∀ y x, βZ (S' y) x = βY y (S x))
    (hY : ∀ y, βY y y = 0 → y = 0) (hι : ∀ x, βZ (ι x) x = 0 → x = 0)
    [FiniteDimensional 𝕜 (Z ⧸ range (S' ∘ₗ S))] (hi : (S' ∘ₗ S).index = 0) :
    IsCompl (range S) (ker S') := by
  refine ⟨disjoint_range_ker_of_pairing hadj hY,
    Submodule.map_eq_range_iff.1 (le_antisymm map_le_range ?_)⟩
  rintro _ ⟨y, rfl⟩
  -- `S' y` pairs to zero with `ker S`, so it lies in the range of `S' ∘ S`.
  obtain ⟨u, hu⟩ := (mem_range_comp_iff_of_index_eq_zero hadj hY hι hi).2 fun x hx ↦
    pairing_apply_eq_zero_of_mem_ker hadj y hx
  exact ⟨S u, ⟨u, rfl⟩, hu⟩

end LinearMap
