/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal projection onto the constant vectors

In a finite Euclidean space, orthogonal projection onto the constant vectors replaces every
coordinate by the finite mean and preserves that mean. The orthogonal complement has dimension
one less than the number of coordinates, with truncated subtraction for the empty index type.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- The span of the all-ones vector in a real Euclidean space. -/
abbrev constantSpace (ι : Type*) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  ℝ ∙ (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ))

variable {ι : Type*}

/-- Membership in the constant subspace is equivalent to a single common coordinate. -/
theorem mem_constantSpace_iff {v : EuclideanSpace ℝ ι} :
    v ∈ constantSpace ι ↔ ∃ c : ℝ, v = WithLp.toLp 2 fun _ ↦ c := by
  rw [constantSpace, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext; simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext; simp⟩

/-- The constant space has dimension `1` when the observation type is nonempty. -/
@[simp]
theorem finrank_constantSpace [Nonempty ι] :
    Module.finrank ℝ (constantSpace ι) = 1 := by
  obtain ⟨r₀⟩ := ‹Nonempty ι›
  have hne : (WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ) : EuclideanSpace ℝ ι) ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v r₀) h0
    simp at this
  exact finrank_span_singleton hne

end TauCeti

namespace EuclideanSpace

open TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Taking the inner product with the all-ones vector on the left sums the coordinates. -/
theorem inner_const_one_left (x : EuclideanSpace 𝕜 ι) :
    ⟪(WithLp.toLp 2 (fun _ ↦ 1) : EuclideanSpace 𝕜 ι), x⟫_𝕜 = ∑ i, x i := by
  simp [PiLp.inner_apply]

/-- Orthogonal projection onto the constant vectors replaces each entry by the finite mean. -/
theorem starProjection_span_const (x : EuclideanSpace 𝕜 ι) :
    (𝕜 ∙ WithLp.toLp 2 (fun _ ↦ 1)).starProjection x =
      finiteMean 𝕜 x.ofLp • WithLp.toLp 2 (fun _ ↦ 1) := by
  rw [Submodule.starProjection_singleton, inner_const_one_left]
  simp [finiteMean_eq_inv_smul_sum, EuclideanSpace.norm_sq_eq, div_eq_mul_inv, mul_comm]

/-- The orthogonal complement of the constant vectors has dimension `card ι - 1`. -/
theorem finrank_orthogonal_span_const :
    Module.finrank 𝕜 (𝕜 ∙ (WithLp.toLp 2 (fun _ ↦ 1) : EuclideanSpace 𝕜 ι))ᗮ =
      Fintype.card ι - 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Module.finrank_zero_of_subsingleton]
  · have hv : (WithLp.toLp 2 (fun _ ↦ 1) : EuclideanSpace 𝕜 ι) ≠ 0 := by
      obtain ⟨i⟩ := h
      intro he
      have := congrArg (fun (x : EuclideanSpace 𝕜 ι) ↦ x i) he
      simp at this
    simpa only [finrank_euclideanSpace] using
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one (𝕜 := 𝕜) hv

/-- Orthogonal projection onto the constant vectors preserves the finite mean. -/
theorem finiteMean_starProjection_span_const (x : EuclideanSpace 𝕜 ι) :
    finiteMean 𝕜 ((𝕜 ∙ WithLp.toLp 2 (fun _ ↦ 1)).starProjection x).ofLp =
      finiteMean 𝕜 x.ofLp := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · have hc : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [starProjection_span_const]
    simp [finiteMean_eq_inv_smul_sum, hc, mul_comm, mul_left_comm]

end EuclideanSpace
