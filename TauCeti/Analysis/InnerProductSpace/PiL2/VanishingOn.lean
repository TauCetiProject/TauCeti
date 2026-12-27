/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean vectors vanishing on a set of coordinates

For a set `s` of coordinates, `EuclideanSpace.vanishingOn 𝕜 s` is the subspace of the vectors of
`EuclideanSpace 𝕜 ι` whose coordinates in `s` vanish.

## Main results

* `EuclideanSpace.orthogonal_vanishingOn`: its orthogonal complement consists of the vectors
  vanishing outside `s`.
* `EuclideanSpace.finrank_vanishingOn`: for a finset `s` it has dimension `card ι - #s`.
* `EuclideanSpace.sum_ite_mul_sq_eq_neg_norm_sq`: on the vectors of `ℝⁿ` vanishing from the
  coordinate `k` onwards, the diagonal quadratic form with coefficient `-1` on the first `k`
  coordinates and `1` on the others is minus the square of the norm.
-/

public section

noncomputable section

namespace EuclideanSpace

variable {𝕜 ι : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The subspace of the vectors of `EuclideanSpace 𝕜 ι` whose coordinates in `s` vanish:
Mathlib's `Submodule.pi s ⊥`, read in Euclidean space. -/
def vanishingOn (s : Set ι) : Submodule 𝕜 (EuclideanSpace 𝕜 ι) :=
  (Submodule.pi s fun _ ↦ ⊥).comap (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap

@[simp]
theorem mem_vanishingOn {s : Set ι} {x : EuclideanSpace 𝕜 ι} :
    x ∈ vanishingOn 𝕜 s ↔ ∀ i ∈ s, x i = 0 := by simp [vanishingOn, Submodule.mem_pi]

/-- Vectors vanishing on a set of coordinates vanish on its subsets. -/
theorem vanishingOn_anti : Antitone (vanishingOn 𝕜 : Set ι → Submodule 𝕜 _) :=
  fun _ _ hst _ hx ↦ mem_vanishingOn.2 fun i hi ↦ mem_vanishingOn.1 hx i (hst hi)

/-- Every vector vanishes on the empty set of coordinates. -/
@[simp] theorem vanishingOn_empty : vanishingOn 𝕜 (∅ : Set ι) = ⊤ := by ext; simp

/-- A vector vanishes on `s ∪ t` exactly when it vanishes on `s` and on `t`. -/
theorem vanishingOn_union (s t : Set ι) :
    vanishingOn 𝕜 (s ∪ t) = vanishingOn 𝕜 s ⊓ vanishingOn 𝕜 t := by ext; simp [or_imp, forall_and]

variable [Fintype ι]

/-- The orthogonal complement of the vectors vanishing on `s` is `vanishingOn 𝕜 sᶜ`. -/
theorem orthogonal_vanishingOn (s : Set ι) : (vanishingOn 𝕜 s)ᗮ = vanishingOn 𝕜 sᶜ := by
  classical
  ext x
  simp only [Submodule.mem_orthogonal, mem_vanishingOn, Set.mem_compl_iff]
  refine ⟨fun h i hi ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [inner_single_left] using h (single i 1) fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hi]
  · rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i ∈ s <;> simp [*]

/-- The vectors of `EuclideanSpace 𝕜 ι` vanishing on a finset `s` of coordinates form a subspace
of dimension `card ι - #s`. -/
theorem finrank_vanishingOn (s : Finset ι) :
    Module.finrank 𝕜 (vanishingOn 𝕜 (s : Set ι)) = Fintype.card ι - s.card := by
  classical
  -- The vectors vanishing on `s` are the kernel of the surjective restriction to `s`.
  let f : EuclideanSpace 𝕜 ι →ₗ[𝕜] (s → 𝕜) :=
    LinearMap.pi fun i ↦ (proj (i : ι) : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).toLinearMap
  have hker : LinearMap.ker f = vanishingOn 𝕜 (s : Set ι) := by ext x; simp [f, funext_iff]
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun a ↦
    ⟨WithLp.toLp 2 fun j ↦ if h : j ∈ s then a ⟨j, h⟩ else 0, by ext i; simp [f]⟩
  have := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    finrank_euclideanSpace] at this
  omega

/-- On the real vectors whose coordinates from `k` onwards vanish, the diagonal quadratic form with
coefficient `-1` on the first `k` coordinates and `1` on the others is minus the square of the
norm. -/
theorem sum_ite_mul_sq_eq_neg_norm_sq {n k : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : Fin n, k ≤ j.val → v j = 0) :
    ∑ i, (if i.val < k then -1 else 1) * v i ^ 2 = -‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · ring
  · simp [hv i (not_lt.1 h)]

end EuclideanSpace
