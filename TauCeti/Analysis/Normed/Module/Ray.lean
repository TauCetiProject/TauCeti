/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.Ray
public import TauCeti.LinearAlgebra.Ray
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Analysis.Convex.Topology
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Norm estimates and partitions of rays

`TauCeti.sameRay_of_partition` chains ray relations along a finite ordered partition of an
interval in a linear order, provided a map `w` vanishes at a point of the interval only if it
vanishes at every earlier point. For a map into a normed additive group, this vanishing condition
follows from monotonicity of the norm. No compatibility between the norm and scalar
multiplication is needed.

For vectors on distinct rays, the norm of the difference of nonnegative multiples controls the
sum of the coefficients, with a constant depending only on the two vectors.

In a real normed space, the segment between two points of a ray keeps any lower bound on the norm
of its ends, since the norm is additive along a ray (`SameRay.norm_add`).

Near its endpoint `c`, a segment `[c, a]` coincides with the ray from `c` through `a`.

A nonzero vector and its normalization span the same ray, so either may be used in `SameRay`.

If vectors and nonnegative multiples of them converge to nonzero limits, then the limits lie on the
same ray and the factors converge.

## Main results

* `TauCeti.sameRay_of_partition_of_monotoneOn_norm`: rays chain through a partition when the norm
  is nondecreasing.
* `TauCeti.exists_mul_add_le_norm_sub_of_not_sameRay`: distinct rays have a uniform
  lower bound for differences of nonnegative multiples.
* `TauCeti.eventually_mem_segment_iff_sameRay`: near its endpoint `c`, a segment from `c` is the ray
  from `c` through its other endpoint.
* `TauCeti.not_sameRay_of_segment_inter_subset`: two segments from `c` meeting only at `c` have
  different directions.
* `SameRay.le_norm_smul_add_smul`: a convex combination of two points of a ray of norm at least
  `r` has norm at least `r`.
* `NormedSpace.sameRay_normalize_left_iff` and `NormedSpace.sameRay_normalize_right_iff`: a vector
  may be replaced by its normalization in `SameRay`.
* `Filter.Tendsto.exists_pos_tendsto_and_eq_smul`: if `u i → u₀ ≠ 0` and `c i • u i → w₀ ≠ 0` with
  `c i ≥ 0`, then the factors `c i` converge to some `t > 0`, and `w₀ = t • u₀`.
-/

public section

open Set

namespace TauCeti

variable {R α F : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [LinearOrder α] [NormedAddCommGroup F] [Module R F] {w : α → F}

/-- **Rays chain through a partition, normed form.** If a map `w` into a normed additive group with
an ordered scalar module structure lies, on each piece of an ordered partition, on the ray of its
value at the end of that piece, and its norm is nondecreasing, then every value lies on the ray of
the final value. -/
theorem sameRay_of_partition_of_monotoneOn_norm {k : ℕ} (τ : Fin (k + 2) → α)
    (hτ : ∀ i : Fin (k + 1), τ i.castSucc ≤ τ i.succ)
    (hpiece : ∀ i : Fin (k + 1), ∀ t ∈ Icc (τ i.castSucc) (τ i.succ),
      SameRay R (w t) (w (τ i.succ)))
    (hmono : MonotoneOn (fun t ↦ ‖w t‖) (Icc (τ 0) (τ (Fin.last (k + 1)))))
    {t : α} (ht : t ∈ Icc (τ 0) (τ (Fin.last (k + 1)))) :
    SameRay R (w t) (w (τ (Fin.last (k + 1)))) :=
  sameRay_of_partition τ hτ hpiece (fun _ hs _ hu hsu hu0 ↦ by simpa [hu0] using hmono hs hu hsu)
    ht

section Separation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The difference of nonnegative multiples of vectors on distinct rays has norm bounded
below by a positive constant times the sum of the coefficients.

Adapted from Ayush Khaitan's Meeks–Yau corner formalization. -/
theorem exists_mul_add_le_norm_sub_of_not_sameRay {v₁ v₂ : E} (h : ¬ SameRay ℝ v₁ v₂) :
    ∃ m > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → m * (a + b) ≤ ‖a • v₁ - b • v₂‖ := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_segment ℝ v₁ (-v₂)).exists_isMinOn
    ⟨v₁, left_mem_segment ℝ v₁ (-v₂)⟩ continuous_norm.continuousOn
  have hz0 : z ≠ 0 := by
    intro heq
    have hr : SameRay ℝ (-v₁) (-v₂) := by
      simpa [heq] using mem_segment_iff_sameRay.1 hz
    exact h hr.of_neg
  refine ⟨‖z‖, norm_pos_iff.2 hz0, fun a b ha hb ↦ ?_⟩
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · rw [← hab, mul_zero]
    exact norm_nonneg _
  have hv : (a / (a + b)) • v₁ + (b / (a + b)) • (-v₂) ∈ segment ℝ v₁ (-v₂) :=
    mem_segment_iff_div.2 ⟨a, b, ha, hb, hab, rfl⟩
  have heq : a • v₁ - b • v₂ =
      (a + b) • ((a / (a + b)) • v₁ + (b / (a + b)) • (-v₂)) := by
    simp [smul_add, smul_smul, mul_div_cancel₀, hab.ne', sub_eq_add_neg]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hab]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hmin hv) hab.le)

end Separation

section Germ

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a c : E}

/-- **Near its endpoint `c`, the segment `[c, a]` is the ray from `c` through `a`.** -/
theorem eventually_mem_segment_iff_sameRay (ha : a ≠ c) :
    ∀ᶠ z in 𝓝 c, z ∈ segment ℝ c a ↔ SameRay ℝ (z - c) (a - c) := by
  filter_upwards [Metric.ball_mem_nhds c (norm_pos_iff.2 (sub_ne_zero.2 ha))] with z hz
  rw [← mem_segment_translate ℝ (-c), neg_add_cancel, neg_add_eq_sub, neg_add_eq_sub,
    mem_segment_zero_left_iff_sameRay_and_norm_le, and_iff_left (mem_ball_iff_norm.1 hz).le]

/-- Two segments from `c` meeting only at `c` have different directions. -/
theorem not_sameRay_of_segment_inter_subset {b : E} (ha : a ≠ c) (hb : b ≠ c)
    (hab : segment ℝ c a ∩ segment ℝ c b ⊆ {c}) : ¬ SameRay ℝ (a - c) (b - c) := by
  intro h
  have hT := tendsto_add_smul_nhdsGT_nhdsNE (R := ℝ) (c := c) (sub_ne_zero.2 ha)
  have hT' := hT.mono_right nhdsWithin_le_nhds
  obtain ⟨t, h₁, h₂, h₃, ht⟩ := ((hT'.eventually (eventually_mem_segment_iff_sameRay ha)).and
    ((hT'.eventually (eventually_mem_segment_iff_sameRay hb)).and ((hT.eventually
      self_mem_nhdsWithin).and self_mem_nhdsWithin))).exists
  have hray : SameRay ℝ (c + t • (a - c) - c) (a - c) := by
    rw [add_sub_cancel_left]
    exact SameRay.sameRay_nonneg_smul_left _ (le_of_lt ht)
  exact h₃ (hab ⟨h₁.2 hray, h₂.2 (hray.trans h fun h0 => absurd h0 (sub_ne_zero.2 ha))⟩)

end Germ

end TauCeti

namespace SameRay

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x y : E} {a b r : ℝ}

/-- **The segment between two points of a ray keeps a lower bound on the norm.** If `x` and `y`
lie on the same ray and both have norm at least `r`, then so does every convex combination
`a • x + b • y`. -/
theorem le_norm_smul_add_smul (h : SameRay ℝ x y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) : r ≤ ‖a • x + b • y‖ := by
  rw [((h.nonneg_smul_left ha).nonneg_smul_right hb).norm_add, norm_smul_of_nonneg ha,
    norm_smul_of_nonneg hb]
  have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
  have h₁ := mul_le_mul_of_nonneg_left hx ha
  have h₂ := mul_le_mul_of_nonneg_left hy hb
  linarith

end SameRay

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}

/-- The normalization of `x` lies on the same ray as `y` exactly when `x` does. -/
@[simp]
theorem sameRay_normalize_left_iff : SameRay ℝ (normalize x) y ↔ SameRay ℝ x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.nonneg_smul_left (inv_nonneg.2 (norm_nonneg x))⟩
  simpa only [norm_smul_normalize] using h.nonneg_smul_left (norm_nonneg x)

/-- The normalization of `y` lies on the same ray as `x` exactly when `y` does. -/
@[simp]
theorem sameRay_normalize_right_iff : SameRay ℝ x (normalize y) ↔ SameRay ℝ x y := by
  rw [SameRay.sameRay_comm, sameRay_normalize_left_iff, SameRay.sameRay_comm]

end NormedSpace

open Filter Topology in
/-- **The ray through a limit is the limit of the rays.** If `u` and its nonnegative multiples
`c i • u i` converge to nonzero vectors `u₀` and `w₀`, then the factors `c i` converge to a positive
number `t`, and `w₀ = t • u₀`. -/
theorem Filter.Tendsto.exists_pos_tendsto_and_eq_smul {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {l : Filter α} [l.NeBot] {u : α → E} {c : α → ℝ} {u₀ w₀ : E}
    (hu : Tendsto u l (𝓝 u₀)) (hcu : Tendsto (fun a ↦ c a • u a) l (𝓝 w₀)) (hc : ∀ᶠ a in l, 0 ≤ c a)
    (hu₀ : u₀ ≠ 0) (hw₀ : w₀ ≠ 0) : ∃ t : ℝ, 0 < t ∧ Tendsto c l (𝓝 t) ∧ w₀ = t • u₀ := by
  -- Where `u a` is nonzero, `c a` is the quotient of the norms.
  have hlim : Tendsto c l (𝓝 (‖w₀‖ / ‖u₀‖)) := by
    refine (hcu.norm.div hu.norm (norm_ne_zero_iff.2 hu₀)).congr' ?_
    filter_upwards [hc, hu.eventually_ne hu₀] with a ha hua
    rw [Pi.div_apply, norm_smul, Real.norm_of_nonneg ha,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hua)]
  exact ⟨_, by positivity, hlim, tendsto_nhds_unique hcu (hlim.smul hu)⟩
