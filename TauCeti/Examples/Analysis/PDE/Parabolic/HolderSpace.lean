/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.PlaneWave
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.TimeReversal
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder
import TauCeti.Analysis.Holder.Algebra
import TauCeti.Analysis.Holder.Trigonometric
import TauCeti.Analysis.PDE.Parabolic.Holder.Examples
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.LowOrder

/-!
# The parabolic distance, Hölder seminorms and traces on explicit functions

The bounded parabolic Hölder spaces on a slab `E × [a, b]` measure regularity with the parabolic
distance `d((x, t), (y, s)) = ‖x - y‖ + √|t - s|`, compare it with separate spatial and temporal
seminorms, and come with trace maps `u ↦ u(·, t)` into the spatial spaces `C_b^{k,α}`. This file
tests each of these ingredients on explicit functions, showing what the definitions measure and
which of their features are load-bearing.

* **The distance.** Points at a common position and times `1` and `4` apart are at parabolic
  distance `1` and `2` (`dist_ofCoords_add_one`, `dist_ofCoords_add_four`), so the coordinate
  homeomorphism with ordinary space-time `E × ℝ` is not an isometry
  (`not_isometry_coordsHomeomorph`). The time component `√|t - s|` is a snowflake metric of
  exponent `1 / 2`; for an exponent `β > 1`, such as `3 / 2`, the function `|t - s| ^ β` violates
  the triangle inequality (`not_forall_abs_sub_rpow_le_add_of_one_lt`). The parabolic unit ball
  about `(x, t)` contains `(x, t + 1 / 2)` but not `(x, t + 1)`
  (`ofCoords_add_half_mem_ball`, `ofCoords_add_one_notMem_ball`), although the second point lies
  at time distance `1`, on the boundary of the time interval of the cylinder
  `B(x, 1) × (t - 1, t + 1)` containing the ball.
* **The seminorms of `u = t`.** On a slab `E × [a, b]`, `a < b`, and for `α ≤ 2`, the map
  `u(x, t) = t` has parabolic `α`-seminorm and temporal `α / 2`-seminorm both equal to
  `(b - a) ^ (1 - α / 2)`, and spatial `α`-seminorm `0` (`eHolderNorm_time`,
  `timeEHolderNorm_time`, `spaceEHolderNorm_time`). So the comparison
  `[u]_{α,par} ≤ [u]_{x,α} + [u]_{t,α/2}`
  (`TauCeti.ParabolicSpaceTime.eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm`) is an
  equality here.
* **The seminorms of `u = sin ℓ(x)`.** For a continuous linear functional `ℓ` of norm at most `1`,
  such as a coordinate `x ↦ x₁` of `ℝⁿ`, and `α ≤ 1`, the map `u(x, t) = sin ℓ(x)` lies in
  `C_b^{α,α/2}` with parabolic `α`-seminorm at most `2 ^ (1 - α) ≤ 2` and temporal
  `α / 2`-seminorm `0`
  (`exists_holderSpace_eq_sin`).
* **The trace map is not injective.** The map `u(x, t) = √t sin ℓ(x)` lies in `C_b^{α,α/2}` on
  `E × [0, T]` for `α ≤ 1`, and its initial trace vanishes
  (`exists_parabolicCkHolderSpace_eq_sqrt_mul_sin_and_spatialTraceL_eq_zero`); it is not zero when
  `ℓ ≠ 0` and `T > 0`. Already `u = √t` shows that the initial trace map of order zero is not
  injective (`not_injective_spatialTraceL_zero`).
* **The traces of a plane wave.** The heat flow `u = e^{-t ‖ξ‖²} cos ⟪ξ, x⟫` of a plane wave lies in
  `C_{par,b}^{k+α}` on `E × [0, T]` for every `k`, with initial trace `cos ⟪ξ, ·⟫` and terminal
  trace `e^{-T ‖ξ‖²} cos ⟪ξ, ·⟫`; under the time reversal `R (x, s) = (x, T - s)` the terminal trace
  of `u ∘ R` is the initial trace `cos ⟪ξ, ·⟫` of `u` (`exists_spatialTrace_eq_cos_inner`). For
  `ξ = e₁` in `ℝⁿ` this is `u = e^{-t} cos x₁`.
* **The interpolation inequality is sharp.** The spatial interpolation inequality
  `‖D_x u‖_∞ ≤ A ε⁻¹ ‖u‖_∞ + B ε ‖D_x² u‖_∞`, `ε > 0`, holds with `A = 2` and `B = 1`
  (`TauCeti.ParabolicC2HolderSpace.norm_spatialFDerivL_le`). Testing it on `u = cos` shows that
  any constants for which it holds on the line satisfy `1 ≤ 4 A B`
  (`one_le_four_mul_mul_of_forall_abs_deriv_le`); with `A = B = C` this is `1 / 2 ≤ C`
  (`one_half_le_of_forall_abs_deriv_le`). For `cos (ω x)` the three supremum norms are `1`, `ω` and
  `ω²`, and at `ε = 1 / ω` the two sides of the inequality with `A = B = 1 / 2` agree.

## References

* N. V. Krylov, *Lectures on elliptic and parabolic equations in Hölder spaces*, AMS, 1996,
  Chapter 8.
* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 3.
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicHolderSpace

open Set Metric Real ParabolicSpaceTime
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

/-! ### The parabolic distance -/

section Distance

variable {E : Type*} [PseudoMetricSpace E]

/-- Two points at a common position whose times differ by `1` are at parabolic distance `1`. -/
theorem dist_ofCoords_add_one (x : E) (t : ℝ) : dist (ofCoords x t) (ofCoords x (t + 1)) = 1 := by
  simp

/-- Two points at a common position whose times differ by `4` are at parabolic distance `2`, not
`4`: the time difference enters through its square root. -/
theorem dist_ofCoords_add_four (x : E) (t : ℝ) :
    dist (ofCoords x t) (ofCoords x (t + 4)) = 2 := by
  rw [dist_ofCoords_ofCoords_same_space, show |t - (t + 4)| = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

/-- **The parabolic distance is not the product distance.** The coordinate homeomorphism of
parabolic space-time with ordinary space-time `E × ℝ` is not an isometry: the points `(x, t)` and
`(x, t + 4)` are at parabolic distance `2` and at distance `4` in `E × ℝ`. -/
theorem not_isometry_coordsHomeomorph [Nonempty E] :
    ¬ Isometry (coordsHomeomorph : ParabolicSpaceTime E ≃ₜ E × ℝ) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty E›
  have := h.dist_eq (ofCoords x 0) (ofCoords x 4)
  rw [show (4 : ℝ) = 0 + 4 by norm_num, dist_ofCoords_add_four] at this
  simp [coordsHomeomorph_apply, Prod.dist_eq] at this

/-- **Snowflake exponents above `1` give no metric.** For `β > 1` the function `|t - s| ^ β`
violates the triangle inequality: `|0 - 2| ^ β = 2 ^ β > 2 = |0 - 1| ^ β + |1 - 2| ^ β`. For
`β = 3 / 2` this is `2 √2 > 2`. The time component `√|t - s|` of the parabolic distance uses the
exponent `1 / 2`, at which the triangle inequality holds. -/
theorem not_forall_abs_sub_rpow_le_add_of_one_lt {β : ℝ} (hβ : 1 < β) :
    ¬ ∀ t s r : ℝ, |t - r| ^ β ≤ |t - s| ^ β + |s - r| ^ β := by
  intro h
  have h₁ := h 0 1 2
  norm_num at h₁
  have h₂ : (2 : ℝ) ^ (1 : ℝ) < 2 ^ β := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hβ
  rw [Real.rpow_one] at h₂
  linarith

/-- The parabolic ball of radius `1` about `(x, t)` contains `(x, t + 1 / 2)`, at parabolic
distance `√(1 / 2) < 1`. -/
theorem ofCoords_add_half_mem_ball (x : E) (t : ℝ) :
    ofCoords x (t + 1 / 2) ∈ ball (ofCoords x t) 1 := by
  rw [mem_ball, dist_ofCoords_ofCoords_same_space, show |t + 1 / 2 - t| = 1 / 2 by norm_num,
    Real.sqrt_lt' one_pos]
  norm_num

/-- The parabolic ball of radius `1` about `(x, t)` does not contain `(x, t + 1)`, at parabolic
distance `1`. This point lies on the boundary of the cylinder `B(x, 1) × (t - 1, t + 1)` that
contains the ball
(`TauCeti.ParabolicSpaceTime.ball_ofCoords_subset_preimage_ball_inter_preimage_Ioo`). -/
theorem ofCoords_add_one_notMem_ball (x : E) (t : ℝ) :
    ofCoords x (t + 1) ∉ ball (ofCoords x t) 1 := by
  rw [mem_ball, dist_comm, dist_ofCoords_add_one]
  exact lt_irrefl 1

end Distance

/-! ### The seminorms of `u = t` -/

section Time

variable {E : Type*} [MetricSpace E] {a b : ℝ} {α : ℝ≥0}

/-- **The spatial seminorm of `u = t`.** The map `u(x, t) = t` is constant on every time slice, so
its spatial `α`-seminorm vanishes. -/
theorem spaceEHolderNorm_time :
    spaceEHolderNorm α (fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).time) = 0 :=
  le_antisymm (spaceEHolderNorm_le_iff.2 fun t x y ↦ by simp) bot_le

omit [MetricSpace E] in
/-- The temporal `α / 2`-seminorm of `u(x, t) = t` is at most `(b - a) ^ (1 - α / 2)` for
`α ≤ 2`: `|t - s| = |t - s| ^ (1 - α / 2) |t - s| ^ (α / 2)`. -/
private theorem timeEHolderNorm_time_le (hα : α ≤ 2) :
    timeEHolderNorm (α / 2) (fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).time) ≤
      ENNReal.ofReal ((b - a) ^ (1 - (α : ℝ) / 2)) := by
  have hα' : (α : ℝ) ≤ 2 := hα
  refine timeEHolderNorm_le_iff.2 fun x t s ↦ ?_
  have hba : 0 ≤ b - a := by linarith [t.property.1, t.property.2]
  have hts : |(t : ℝ) - s| ≤ b - a := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [t.property.1, t.property.2, s.property.1, s.property.2]
  rw [time_slabMk, time_slabMk, edist_dist, Subtype.edist_eq, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← ENNReal.ofReal_mul
      (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat]
  calc |(t : ℝ) - s| = |(t : ℝ) - s| ^ (1 - (α : ℝ) / 2) * |(t : ℝ) - s| ^ ((α : ℝ) / 2) := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by positivity),
          sub_add_cancel, Real.rpow_one]
    _ ≤ (b - a) ^ (1 - (α : ℝ) / 2) * |(t : ℝ) - s| ^ ((α : ℝ) / 2) := by
        gcongr
        linarith

/-- **The parabolic seminorm of `u = t`.** On the slab `E × [a, b]`, `a < b`, and for `α ≤ 2`, the
parabolic `α`-Hölder seminorm of `u(x, t) = t` is `(b - a) ^ (1 - α / 2)`, attained by two points
at a common position at the initial and terminal times. -/
theorem eHolderNorm_time [Nonempty E] (hab : a < b) (hα : α ≤ 2) :
    eHolderNorm α (fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).time) =
      ENNReal.ofReal ((b - a) ^ (1 - (α : ℝ) / 2)) := by
  set u := fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).time
  refine le_antisymm ?_ ?_
  · -- The spatial seminorm vanishes, so the comparison with the separate seminorms closes.
    calc eHolderNorm α u ≤ spaceEHolderNorm α u + timeEHolderNorm (α / 2) u :=
          eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α u
      _ ≤ _ := by rw [spaceEHolderNorm_time, zero_add]; exact timeEHolderNorm_time_le hα
  · -- Test the Hölder inequality at `(x, a)` and `(x, b)`.
    obtain ⟨x⟩ := ‹Nonempty E›
    have hba : 0 < b - a := sub_pos.2 hab
    have h := edist_le_eHolderNorm_mul α u (slabMk x ⟨a, left_mem_Icc.2 hab.le⟩)
      (slabMk x ⟨b, right_mem_Icc.2 hab.le⟩)
    rw [edist_slabMk_same_space_rpow, Subtype.edist_eq, edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)] at h
    simp only [u, time_slabMk, Real.dist_eq, abs_sub_comm a b, abs_of_pos hba, NNReal.coe_div,
      NNReal.coe_ofNat] at h
    have hX : ENNReal.ofReal ((b - a) ^ ((α : ℝ) / 2)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.2 (by positivity)
    refine (ENNReal.mul_le_mul_iff_left hX ENNReal.ofReal_ne_top).1 ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hba, sub_add_cancel, Real.rpow_one]
    exact h

/-- **The temporal seminorm of `u = t`.** On the slab `E × [a, b]`, `a < b`, and for `α ≤ 2`, the
temporal `α / 2`-seminorm of `u(x, t) = t` equals its parabolic `α`-seminorm
`(b - a) ^ (1 - α / 2)`. -/
theorem timeEHolderNorm_time [Nonempty E] (hab : a < b) (hα : α ≤ 2) :
    timeEHolderNorm (α / 2) (fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).time) =
      ENNReal.ofReal ((b - a) ^ (1 - (α : ℝ) / 2)) := by
  refine le_antisymm (timeEHolderNorm_time_le hα) ?_
  rw [← eHolderNorm_time (E := E) hab hα]
  simpa [spaceEHolderNorm_time] using eHolderNorm_le_spaceEHolderNorm_add_timeEHolderNorm α
    (fun p : slab (E := E) a b ↦ (p : ParabolicSpaceTime E).time)

end Time

/-! ### The seminorms of `u = sin ℓ(x)` and the initial trace -/

section Sine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}

/-- **`sin ℓ(x)` is parabolically Hölder.** For `α ≤ 1` and a continuous linear functional `ℓ` of
norm at most `1`, such as a coordinate `x ↦ x₁` of `ℝⁿ`, the map `(x, t) ↦ sin ℓ(x)` lies in
`C_b^{α,α/2}` on every slab `E × [a, b]`, with parabolic `α`-seminorm at most `2 ^ (1 - α)`, hence
at most `2`, and temporal `α / 2`-seminorm `0`. -/
theorem exists_holderSpace_eq_sin (hα : α ≤ 1) {ℓ : StrongDual ℝ E} (hℓ : ‖ℓ‖ ≤ 1) (a b : ℝ) :
    ∃ f : HolderSpace α (slab (E := E) a b) ℝ,
      (∀ p, f p = sin (ℓ (p : ParabolicSpaceTime E).space)) ∧
        eHolderNorm α (f : slab (E := E) a b → ℝ) ≤ ((2 : ℝ≥0) ^ (1 - (α : ℝ)) : ℝ≥0) ∧
        timeEHolderNorm (α / 2) (f : slab (E := E) a b → ℝ) = 0 := by
  set v := fun p : slab (E := E) a b ↦ sin (ℓ (p : ParabolicSpaceTime E).space)
  -- The position `p ↦ ℓ(x)` is `1`-Lipschitz for the parabolic distance.
  have hℓ' : LipschitzWith 1 fun p : slab (E := E) a b ↦ ℓ (p : ParabolicSpaceTime E).space := by
    have h := (ℓ.lipschitzWith.weaken (by exact_mod_cast hℓ : ‖ℓ‖₊ ≤ 1)).comp
      (lipschitzWith_slabSpace (E := E) (a := a) (b := b))
    rw [one_mul] at h
    exact h
  -- The sine is `α`-Hölder with constant `2 ^ (1 - α)`.
  have hsin : HolderWith ((2 : ℝ≥0) ^ (1 - (α : ℝ))) α sin := by
    have h := holderWith_iteratedFDeriv_sin hα 0
    rwa [iteratedFDeriv_zero_eq_comp, (LinearIsometryEquiv.isometry _).holderWith_comp_iff] at h
  have hv : HolderWith ((2 : ℝ≥0) ^ (1 - (α : ℝ))) α v := by
    have h := hsin.comp (holderWith_one.2 hℓ')
    rw [NNReal.one_rpow, mul_one, mul_one] at h
    exact h
  let g : slab (E := E) a b →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨v, continuous_sin.comp hℓ'.continuous⟩ 2 fun p q ↦ by
      simp only [ContinuousMap.coe_mk, v, Real.dist_eq]
      linarith [abs_sub (sin (ℓ (p : ParabolicSpaceTime E).space))
        (sin (ℓ (q : ParabolicSpaceTime E).space)),
        abs_sin_le_one (ℓ (p : ParabolicSpaceTime E).space),
        abs_sin_le_one (ℓ (q : ParabolicSpaceTime E).space)]
  have hg : MemHolder α (g : slab (E := E) a b → ℝ) := ⟨_, hv⟩
  have hcoe : ⇑(HolderSpace.ofBoundedContinuousFunction g hg) = v :=
    funext fun p ↦ HolderSpace.ofBoundedContinuousFunction_apply g hg p
  refine ⟨HolderSpace.ofBoundedContinuousFunction g hg, fun p ↦ congrFun hcoe p, ?_, ?_⟩
  · rw [hcoe]
    exact hv.eHolderNorm_le
  · rw [hcoe]
    exact le_antisymm (timeEHolderNorm_le_iff.2 fun x t s ↦ by simp [v]) bot_le

/-- **A map of order zero with zero initial trace.** For `α ≤ 1`, a continuous linear functional
`ℓ` of norm at most `1` and `T > 0`, the map `u(x, t) = √t sin ℓ(x)` lies in `C_b^{α,α/2}` on
`E × [0, T]` and has initial trace `0`; it is not zero when `ℓ ≠ 0`. So the initial trace does not
determine a map of order zero. -/
theorem exists_parabolicCkHolderSpace_eq_sqrt_mul_sin_and_spatialTraceL_eq_zero (hα : α ≤ 1)
    {ℓ : StrongDual ℝ E} (hℓ : ‖ℓ‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    ∃ u : ParabolicCkHolderSpace 0 α E ℝ hT,
      (∀ p, u p = √(p : ParabolicSpaceTime E).time * sin (ℓ (p : ParabolicSpaceTime E).space)) ∧
        ParabolicCkHolderSpace.spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ u = 0 ∧
        (ℓ ≠ 0 → u ≠ 0) := by
  obtain ⟨s, hs⟩ := exists_holderSpace_eq_sqrt_time (E := E) hα T
  obtain ⟨g, hg, -⟩ := exists_holderSpace_eq_sin hα hℓ 0 T
  have hu : ∀ p, (ParabolicCkHolderSpace.equivHolderSpace (hab := hT)).symm (s * g) p =
      √(p : ParabolicSpaceTime E).time * sin (ℓ (p : ParabolicSpaceTime E).space) := fun p ↦ by
    rw [ParabolicCkHolderSpace.coe_equivHolderSpace_symm, HolderSpace.mul_apply, hs, hg]
  refine ⟨_, hu, CkHolderSpace.ext fun x ↦ ?_, fun hℓ0 hu0 ↦ ?_⟩
  · simp [hu, CkHolderSpace.coe_zero]
  · -- Some `y` has `ℓ(y) = π / 2`, and `u(y, T) = √T ≠ 0`.
    obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
      by_contra! h
      exact hℓ0 (ContinuousLinearMap.ext h)
    have h := hu (slabMk ((π / 2 / ℓ x) • x) ⟨T, right_mem_Icc.2 hT.le⟩)
    simp only [hu0, ParabolicCkHolderSpace.coe_zero, Pi.zero_apply, space_slabMk, time_slabMk,
      map_smul, smul_eq_mul, div_mul_cancel₀ _ hx, sin_pi_div_two, mul_one] at h
    exact (Real.sqrt_pos.2 hT).ne' h.symm

/-- **The initial trace map is not injective.** For `α ≤ 1` and `T > 0`, the initial trace
`u ↦ u(·, 0)` of the bounded parabolic Hölder maps of order zero on `E × [0, T]` is not
injective: `u = √t` lies in `C_b^{α,α/2}`, is not zero and has initial trace `0`. -/
theorem not_injective_spatialTraceL_zero (hα : α ≤ 1) {T : ℝ} (hT : 0 < T) :
    ¬ Function.Injective (ParabolicCkHolderSpace.spatialTraceL (k := 0) (α := α) (E := E)
      (F := ℝ) (hab := hT) ⟨0, left_mem_Icc.2 hT.le⟩) := by
  obtain ⟨s, hs⟩ := exists_holderSpace_eq_sqrt_time (E := E) hα T
  intro hinj
  have h0 := hinj (a₁ := (ParabolicCkHolderSpace.equivHolderSpace (hab := hT)).symm s) (a₂ := 0)
    (CkHolderSpace.ext fun x ↦ by simp [hs, CkHolderSpace.coe_zero])
  have h := congrArg (fun u : ParabolicCkHolderSpace 0 α E ℝ hT ↦
    u (slabMk 0 ⟨T, right_mem_Icc.2 hT.le⟩)) h0
  simp only [ParabolicCkHolderSpace.coe_equivHolderSpace_symm, hs, time_slabMk,
    ParabolicCkHolderSpace.coe_zero, Pi.zero_apply] at h
  exact (Real.sqrt_pos.2 hT).ne' h

end Sine

/-! ### The traces of a plane wave -/

section PlaneWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {α : ℝ≥0}

/-- **The traces of a plane wave.** For `α ≤ 1`, `T > 0`, every order `k` and every `ξ ∈ E`, the
heat flow `u(x, t) = e^{-t ‖ξ‖²} cos ⟪ξ, x⟫` of a plane wave lies in `C_{par,b}^{k+α}` on
`E × [0, T]`. Its initial trace is `cos ⟪ξ, ·⟫ ∈ C_b^{k,α}`, its terminal trace is
`e^{-T ‖ξ‖²} cos ⟪ξ, ·⟫`, and the terminal trace of its time reversal `u ∘ R`,
`R (x, s) = (x, T - s)`, is its initial trace `cos ⟪ξ, ·⟫`. The norm of each trace is at most `‖u‖`
(`TauCeti.ParabolicCkHolderSpace.norm_spatialTrace_le`). For `ξ = e₁` in `ℝⁿ` and `k = 2` this is
`u = e^{-t} cos x₁` in `C_b^{2+α,1+α/2}`. -/
theorem exists_spatialTrace_eq_cos_inner (hα : α ≤ 1) {T : ℝ} (hT : 0 < T) (ξ : E) :
    ∃ u : ParabolicCkHolderSpace k α E ℝ hT,
      (∀ p, u p = exp (-((p : ParabolicSpaceTime E).time * ‖ξ‖ ^ 2)) *
        cos ⟪ξ, (p : ParabolicSpaceTime E).space⟫) ∧
      (∀ x, u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ x = cos ⟪ξ, x⟫) ∧
      (∀ x, u.spatialTrace ⟨T, right_mem_Icc.2 hT.le⟩ x = exp (-(T * ‖ξ‖ ^ 2)) * cos ⟪ξ, x⟫) ∧
      ∀ x, (ParabolicCkHolderSpace.timeReverseLIE T (sub_self T).symm (sub_zero T).symm
        u).spatialTrace ⟨T, right_mem_Icc.2 hT.le⟩ x = cos ⟪ξ, x⟫ := by
  obtain ⟨u, hu, -⟩ :=
    ParabolicCkHolderSpace.exists_coe_eq_exp_neg_mul_cos_inner (k := k) hα hT le_rfl ξ
  exact ⟨u, hu, fun x ↦ by simp [hu], fun x ↦ by simp [hu], fun x ↦ by simp [hu]⟩

end PlaneWave

/-! ### Sharpness of the interpolation inequality -/

section Interpolation

/-- If `1 ≤ A / ε + B ε` for every `ε > 0`, then `B > 0` and `1 ≤ 4 A B`. -/
private theorem pos_and_one_le_four_mul_mul {A B : ℝ} (h : ∀ ε > 0, 1 ≤ A / ε + B * ε) :
    0 < B ∧ 1 ≤ 4 * A * B := by
  have hB : 0 < B := by
    -- For `B ≤ 0` the right side is below `1` at `ε = |A| + 1`.
    by_contra! hB
    have h₁ := h (|A| + 1) (by positivity)
    have h₂ : A / (|A| + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith [le_abs_self A])
    nlinarith [abs_nonneg A]
  refine ⟨hB, ?_⟩
  -- At `ε = 1 / (2 B)` the right side is `2 A B + 1 / 2`.
  have h₁ := h (1 / (2 * B)) (by positivity)
  rw [div_div_eq_mul_div, div_one, show B * (1 / (2 * B)) = 1 / 2 by field_simp] at h₁
  linarith

/-- The cosine tests the interpolation inequality: if it holds with constants `A` and `B` for
`u = cos`, then `1 ≤ A / ε + B ε` for every `ε > 0`. -/
private theorem one_le_div_add_mul_of_forall_abs_deriv_le {A B : ℝ}
    (h : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → ∀ M₀ M₂ : ℝ, (∀ x, |u x| ≤ M₀) →
      (∀ x, |deriv (deriv u) x| ≤ M₂) → ∀ ε > 0, ∀ x, |deriv u x| ≤ A * M₀ / ε + B * ε * M₂)
    (ε : ℝ) (hε : 0 < ε) : 1 ≤ A / ε + B * ε := by
  have h₁ := h cos contDiff_cos 1 1 abs_cos_le_one (fun x ↦ by simp [abs_cos_le_one]) ε hε
    (π / 2)
  simpa [Real.deriv_cos'] using h₁

/-- **The interpolation inequality is sharp up to constants.** If the interpolation inequality
`‖u'‖_∞ ≤ A ε⁻¹ ‖u‖_∞ + B ε ‖u''‖_∞` holds for every `C²` function `u` on the line and every
`ε > 0`, then `1 ≤ 4 A B`. The test function is `u = cos`; for `cos (ω x)` the supremum norms are
`1`, `ω` and `ω²`, and the inequality reads `ω ≤ A / ε + B ε ω²`. The parabolic interpolation
inequality `TauCeti.ParabolicC2HolderSpace.norm_spatialFDerivL_le` has `A = 2` and `B = 1`. -/
theorem one_le_four_mul_mul_of_forall_abs_deriv_le {A B : ℝ}
    (h : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → ∀ M₀ M₂ : ℝ, (∀ x, |u x| ≤ M₀) →
      (∀ x, |deriv (deriv u) x| ≤ M₂) → ∀ ε > 0, ∀ x, |deriv u x| ≤ A * M₀ / ε + B * ε * M₂) :
    1 ≤ 4 * A * B :=
  (pos_and_one_le_four_mul_mul (one_le_div_add_mul_of_forall_abs_deriv_le h)).2

/-- **The interpolation constant is at least `1 / 2`.** If
`‖u'‖_∞ ≤ C (ε⁻¹ ‖u‖_∞ + ε ‖u''‖_∞)` for every `C²` function `u` on the line and every `ε > 0`,
then `1 / 2 ≤ C`: for `cos (ω x)` at `ε = 1 / ω` the two sides are `ω` and `2 C ω`. -/
theorem one_half_le_of_forall_abs_deriv_le {C : ℝ}
    (h : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → ∀ M₀ M₂ : ℝ, (∀ x, |u x| ≤ M₀) →
      (∀ x, |deriv (deriv u) x| ≤ M₂) → ∀ ε > 0, ∀ x, |deriv u x| ≤ C * M₀ / ε + C * ε * M₂) :
    1 / 2 ≤ C := by
  obtain ⟨hC, h₁⟩ := pos_and_one_le_four_mul_mul (one_le_div_add_mul_of_forall_abs_deriv_le h)
  nlinarith

end Interpolation

end TauCeti.Examples.ParabolicHolderSpace
