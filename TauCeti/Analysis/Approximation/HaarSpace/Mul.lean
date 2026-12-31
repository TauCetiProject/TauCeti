/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Approximation.HaarSpace.Basic

/-!
# Haar spaces and nowhere vanishing factors

Multiplying the elements of a Haar space by a fixed continuous function without zeros gives a Haar
space of the same dimension: data at given points are divided by the values of the factor there.

## Main results

* `TauCeti.IsHaarSpace.map_mulLeft`: `{h * v | v ∈ V}` is a Haar space if `V` is one and `h` has no
  zeros.
-/

public section

namespace TauCeti

/-- If `V` is a Haar space of dimension `N` and the continuous function `h` has no zeros, then the
products `h * v`, `v ∈ V`, form a Haar space of dimension `N`. -/
theorem IsHaarSpace.map_mulLeft {K : Type*} [TopologicalSpace K] {V : Submodule ℝ C(K, ℝ)} {N : ℕ}
    (hV : IsHaarSpace V N) {h : C(K, ℝ)} (hh : ∀ x, h x ≠ 0) :
    IsHaarSpace (V.map (LinearMap.mulLeft ℝ h)) N := by
  refine (isHaarSpace_iff _ _).2 fun x y hx ↦ ?_
  obtain ⟨⟨v, hv⟩, hvy, huniq⟩ := (isHaarSpace_iff _ _).1 hV x (fun i ↦ y i / h (x i)) hx
  refine ⟨⟨h * v, Submodule.mem_map.2 ⟨v, hv, rfl⟩⟩, fun i ↦ ?_, ?_⟩
  · simp only [mul_apply] at hvy ⊢
    rw [hvy i, mul_div_cancel₀ _ (hh _)]
  · rintro ⟨_, hw⟩ hwy
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hw
    have := huniq ⟨u, hu⟩ fun i ↦ by
      rw [eq_div_iff (hh _), mul_comm]
      simpa using hwy i
    exact Subtype.ext (congrArg (h * ·) (congrArg Subtype.val this))

end TauCeti
