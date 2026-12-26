/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import TauCeti.Analysis.InnerProductSpace.PiL2.VanishingOn
import TauCeti.Geometry.Manifold.Morse.Stable.Embedding

/-!
# Stable and unstable manifolds in Morse charts near the level of the critical point

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted
pseudo-gradient `X`, and let `x` be a critical point of index `k`. In a Morse chart at `x` in which
`X` is linear, the stable manifold `W^s(x)` contains the stable slice of the chart near `x`. A
trajectory converging to `x` may also cross the chart far from this slice, but only above some level
`f x + δ`. So the part of `W^s(x)` below that level is contained in the stable slice, and similarly
the part of the unstable manifold `W^u(x)` above some level `f x - δ` is contained in the unstable
slice.

Consequently there are normalized charts `ψ` at `x`, with
`f = f x - ∑_{i < k} yᵢ² + ∑_{i ≥ k} yᵢ²`, in which the part of `W^u(x)` above the level `f x - δ`
is exactly the disc `‖y‖² < δ` of the first `k` coordinates.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.coord_eq_zero_of_mem_stableSet_of_lt`,
  `TauCeti.IsAdaptedPseudoGradient.coord_eq_zero_of_mem_unstableSet_of_lt`: near the level of its
  critical point, the stable or unstable manifold lies in the corresponding slice of a Morse chart.
* `TauCeti.IsAdaptedPseudoGradient.exists_normalizedChart_mem_unstableSet_iff`: normalized charts
  in which the unstable manifold near the level of `x` is a disc.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3.
-/

public section

open Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### The stable manifold just above its critical point -/

/-- On the stable slice of a Morse chart in which `X` is linear, the flow at time `-s` multiplies
the coordinates by `e^s`, for as long as they stay in a cube contained in the chart. -/
private theorem coord_flow_neg_eq_exp_smul (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρT : ∀ z, ‖z‖ < ρ → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hy : y ∈ φ.toChart.source) (hyρ : ‖φ.coord (φ.toChart y)‖ < ρ)
    (hy0 : ∀ i, φ.weight i < 0 → φ.coord (φ.toChart y) i = 0) {s : ℝ}
    (hs : Real.exp s * ‖φ.coord (φ.toChart y)‖ < ρ) :
    hX.flow (-s) y ∈ φ.toChart.source ∧
      φ.coord (φ.toChart (hX.flow (-s) y)) = Real.exp s • φ.coord (φ.toChart y) := by
  have hn : ‖Real.exp s • φ.coord (φ.toChart y)‖ < ρ := by
    rwa [norm_smul_of_nonneg (Real.exp_pos _).le]
  have ht := hρT _ hn
  have hc : φ.coord (φ.toChart (φ.toChart.symm
      (φ.coord.symm (Real.exp s • φ.coord (φ.toChart y))))) =
        Real.exp s • φ.coord (φ.toChart y) := by
    rw [φ.toChart.right_inv ht, LinearEquiv.apply_symm_apply]
  rw [hX.flow_eq_of_linearFlow_eq φ hφ hρT hy hyρ (φ.toChart.map_target ht) (by rwa [hc])]
  · exact ⟨φ.toChart.map_target ht, hc⟩
  rw [hc]
  funext i
  rcases φ.weight_eq_neg_one_or_eq_one i with hi | hi
  · simp [hy0 i (by rw [hi]; norm_num)]
  · rw [φ.linearFlow_of_weight_eq_one hi, neg_neg, Pi.smul_apply, smul_eq_mul]

/-- **The stable manifold just above its critical point is the stable slice of a Morse chart.** Let
`X` be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart `φ` at `x`, and let the coordinate cube
of radius `ρ` lie in the chart. A point of the stable manifold `W^s(x)` below the level
`f x + ρ² / 8` lies in this cube, and its coordinates of negative weight vanish. The stable manifold
may well return to the chart, but only above this level. -/
theorem coord_eq_zero_of_mem_stableSet_of_lt (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρ : 0 < ρ) (hρT : ∀ z, ‖z‖ < ρ → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hy : y ∈ hX.flow.stableSet x) (hfy : f y < f x + ρ ^ 2 / 8) :
    y ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart y)‖ < ρ ∧
      ∀ i, φ.weight i < 0 → φ.coord (φ.toChart y) i = 0 := by
  obtain ⟨ε, hε, hloc⟩ := hX.exists_forall_mem_stableSet_iff φ hφ
  -- At some time `T ≥ 0` the orbit of `y` is close to `x`, on the stable slice.
  obtain ⟨T, ⟨hTs, hTε, -⟩, _⟩ := (((Flow.mem_stableSet.1 hy).eventually
    ((φ.isOpen_smallCube (min ε (ρ / 2)) 1).mem_nhds
      (φ.mem_smallCube (lt_min hε (half_pos hρ)) one_pos))).and
        (Filter.eventually_ge_atTop 0)).exists
  have hz0 := (hloc _ hTs (hTε.trans_le (min_le_left _ _))).1
    ((Flow.apply_mem_stableSet_iff _ _).2 hy)
  have hzρ := hTε.trans_le (min_le_right _ _)
  -- For as long as it is small, `e^s z` is the coordinates of the orbit at time `T - s`.
  have key (s : ℝ) (hs : Real.exp s * ‖φ.coord (φ.toChart (hX.flow T y))‖ < ρ) :
      hX.flow (T - s) y ∈ φ.toChart.source ∧ φ.coord (φ.toChart (hX.flow (T - s) y)) =
        Real.exp s • φ.coord (φ.toChart (hX.flow T y)) := by
    have := hX.coord_flow_neg_eq_exp_smul φ hφ hρT hTs (by linarith) hz0 hs
    rwa [← Flow.map_add, neg_add_eq_sub] at this
  set z := φ.coord (φ.toChart (hX.flow T y))
  by_cases hlt : Real.exp T * ‖z‖ < ρ
  · obtain ⟨h₁, h₂⟩ := key T hlt
    rw [sub_self, Flow.map_zero_apply] at h₁ h₂
    refine ⟨h₁, by rwa [h₂, norm_smul_of_nonneg (Real.exp_pos _).le], fun i hi ↦ ?_⟩
    rw [h₂, Pi.smul_apply, hz0 i hi, smul_zero]
  -- Otherwise the orbit leaves the cube of radius `ρ / 2` at some time, too high above `x`.
  push Not at hlt
  have hzpos : 0 < ‖z‖ := by
    by_contra! h
    nlinarith [Real.exp_pos T, norm_nonneg z]
  have hexp : Real.exp (Real.log (ρ / 2 / ‖z‖)) * ‖z‖ = ρ / 2 := by
    rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hzpos.ne']
  obtain ⟨h₁, h₂⟩ := key _ (by linarith)
  have hsT : Real.log (ρ / 2 / ‖z‖) ≤ T :=
    Real.exp_le_exp.1 (le_of_mul_le_mul_right (by linarith) hzpos)
  have hle : f (hX.flow (T - Real.log (ρ / 2 / ‖z‖)) y) ≤ f y := by
    simpa using hX.antitone_flow y (sub_nonneg.2 hsT)
  have hq := φ.norm_coord_sq_div_two_le h₁ fun i hi ↦ by rw [h₂, Pi.smul_apply, hz0 i hi, smul_zero]
  rw [h₂, norm_smul_of_nonneg (Real.exp_pos _).le, hexp] at hq
  nlinarith

/-- **The unstable manifold just below its critical point is the unstable slice of a Morse chart.**
Let `X` be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart `φ` at `x`, and let the coordinate
cube of radius `ρ` lie in the chart. A point of the unstable manifold `W^u(x)` above the level
`f x - ρ² / 8` lies in this cube, and its coordinates of positive weight vanish. -/
theorem coord_eq_zero_of_mem_unstableSet_of_lt (hf : IsMorse 𝓘(ℝ, E) f) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρ : ℝ} (hρ : 0 < ρ) (hρT : ∀ z, ‖z‖ < ρ → φ.coord.symm z ∈ φ.toChart.target)
    {y : M} (hy : y ∈ hX.flow.unstableSet x) (hfy : f x - ρ ^ 2 / 8 < f y) :
    y ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart y)‖ < ρ ∧
      ∀ i, 0 < φ.weight i → φ.coord (φ.toChart y) i = 0 := by
  have h := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero φ.mfderiv_self
  rw [hX.unstableSet_eq_stableSet_neg hf] at hy
  simpa using (hX.neg hf).coord_eq_zero_of_mem_stableSet_of_lt (φ.neg h)
    (φ.coord_mfderiv_neg hφ h) hρ (by simpa using hρT) hy
    (by simp only [Pi.neg_apply]; linarith)

/-! ### Normalized charts adapted to the unstable manifold -/

/-- **Normalized charts adapted to the unstable manifold.** At a critical point `x` of a Morse
function and in every neighbourhood `U` of `x` there is a normalized Morse chart `ψ`, in which
`f = f x - ∑_{i < k} yᵢ² + ∑_{i ≥ k} yᵢ²` for the Morse index `k`, and a width `δ₀ > 0`, such that
for every `δ ≤ δ₀` the whole part of the unstable manifold `W^u(x)` above the level `f x - δ` is the
disc `‖y‖² < δ` of the first `k` coordinates. -/
theorem exists_normalizedChart_mem_unstableSet_iff (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      x ∈ ψ.source ∧ ψ.source ⊆ U ∧ ψ x = 0 ∧
      (∀ y ∈ ψ.source, f y = f x +
        ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) * ψ y i ^ 2) ∧
      ∃ δ₀ > 0, ∀ δ ≤ δ₀, closedBall 0 √(2 * δ) ⊆ ψ.target ∧ ∀ y,
        (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
          y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧
            ∀ j : Fin (Module.finrank ℝ E), manifoldMorseIndex 𝓘(ℝ, E) f x ≤ j.val → ψ y j = 0 := by
  obtain ⟨φ₀, hφ₀⟩ := hX.exists_morseChart x hx
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  set φ := φ₀.restr hV hxV
  have hφ := φ₀.coord_mfderiv_restr hφ₀ hV hxV fun _ _ ↦ rfl
  have hφU : φ.toChart.source ⊆ U := by
    rw [MorseChart.restr_source]
    exact inter_subset_right.trans hVU
  have hsrc : φ.normalizedChart.source = φ.toChart.source := φ.normalizedChart_source
  have hxs : x ∈ φ.normalizedChart.source := hsrc ▸ φ.mem_source
  obtain ⟨ρ, hρ, hρT⟩ := φ.exists_pos_forall_norm_lt_mem_target
  have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hx
  -- Near `x`, the unstable manifold contains the unstable slice.
  obtain ⟨ε, hε, hloc⟩ := (hX.neg hf).exists_forall_mem_stableSet_iff (φ.neg hnd)
    (φ.coord_mfderiv_neg hφ hnd)
  simp only [← hX.unstableSet_eq_stableSet_neg hf, φ.neg_toChart, φ.neg_coord, φ.neg_weight,
    Pi.neg_apply, neg_lt_zero] at hloc
  have h0 : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ φ.normalizedChart.target := by
    rw [← φ.normalizedChart_apply_self]
    exact φ.normalizedChart.map_source hxs
  obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.normalizedChart.open_target.mem_nhds h0)
  have hψ : ∀ y ∈ φ.normalizedChart.source, f y = f x +
      ∑ i, (if i.val < manifoldMorseIndex 𝓘(ℝ, E) f x then -1 else 1) *
        φ.normalizedChart y i ^ 2 := fun y hy ↦ φ.eq_quadratic_normalizedChart (hsrc ▸ hy)
  refine ⟨φ.normalizedChart, hxs, hsrc ▸ hφU, φ.normalizedChart_apply_self, hψ,
    min (r ^ 2 / 2) (min (ρ ^ 2 / 8) (ε ^ 2 / 2)), by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨hδr, hδρ, hδε⟩ := by simpa only [le_min_iff] using hδ
  refine ⟨(closedBall_subset_closedBall (Real.sqrt_le_iff.2 ⟨hr.le, by linarith⟩)).trans hrT,
    fun y ↦ ⟨fun ⟨hy, _⟩ ↦ ?_, fun ⟨hys, _, hy0⟩ ↦ ?_⟩⟩
  · obtain ⟨hys, -, hy0⟩ := hX.coord_eq_zero_of_mem_unstableSet_of_lt hf φ hφ hρ hρT hy
      (by linarith)
    rw [φ.forall_coord_eq_zero_iff_normalizedChart] at hy0
    have hys' := hsrc ▸ hys
    refine ⟨hys', ?_, hy0⟩
    linarith [hψ y hys', EuclideanSpace.sum_ite_mul_sq_eq_neg_norm_sq hy0]
  · refine ⟨(hloc y (hsrc ▸ hys)
      ((φ.norm_coord_le_sqrt_two_mul_norm_normalizedChart y).trans_lt ?_)).2
        ((φ.forall_coord_eq_zero_iff_normalizedChart y).2 hy0), ?_⟩
    · refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    · linarith [hψ y hys, EuclideanSpace.sum_ite_mul_sq_eq_neg_norm_sq hy0]

end IsAdaptedPseudoGradient

end TauCeti
