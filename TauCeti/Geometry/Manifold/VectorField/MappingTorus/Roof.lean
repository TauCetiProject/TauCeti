/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Boundaryless
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Lift
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.Flow.Generator.GlobalFlow
import TauCeti.Dynamics.Flow.Generator.TimeChange
import TauCeti.Geometry.Manifold.Flow.Complete

/-!
# Suspension flows with a variable roof on the smooth mapping torus

Let `φ` be a smooth diffeomorphism of a compact manifold `M` and `R : M → ℝ` a positive `C^n`
function, `1 ≤ n ≤ ∞`, the *roof*. The space `{(s, x) | 0 ≤ s ≤ R x}` with `(R x, x)` glued to
`(0, φ x)` depends on `R`, and it is not evident what its smooth structure is. Instead, this file
realizes the suspension of `φ` with roof `R` as a flow on the smooth mapping torus
`Y_φ = (ℝ × M) / ((s + 1, x) ∼ (s, φ x))`, a time change of the suspension flow with roof `1`.

Fix `0 < c ≤ R` and a smooth `ρ ≥ 0` on `ℝ` with support in `(0, 1)` and `∫₀¹ ρ = 1`; such a pair
is a `TauCeti.RoofProfile R`. The function
`w([s, x]) = c + (R x - c) ρ(s)`, for `0 ≤ s ≤ 1`, on the mapping torus is well defined, positive
and `C^n`, since it is constant near the fibre over `0`. The flow of the field `w⁻¹ ∂_t` moves
`[0, x]` up to `[1, x] = [0, φ x]` in the time `∫₀¹ w([s, x]) ds = R x`, and not earlier. So its
first return map to the fibre over `0` is `φ`, with return time `R`.

## Main definitions

* `TauCeti.RoofProfile R`: a constant `c` and a function `ρ` as above.
* `TauCeti.RoofProfile.slowness`, `TauCeti.RoofProfile.speed`: the functions `w` and `w⁻¹` on the
  mapping torus.
* `TauCeti.RoofProfile.suspensionFlow`: the flow of `w⁻¹ ∂_t`.

## Main results

* `TauCeti.RoofProfile.exists_base_lt`: a positive continuous roof on a compact space has a profile.
* `TauCeti.RoofProfile.contMDiff_speed`: the speed is `C^n` when the roof is.
* `TauCeti.RoofProfile.contMDiff_uncurry_suspensionFlow`: the flow is jointly `C^n`.
* `TauCeti.RoofProfile.suspensionFlow_roof_mk_zero`, `TauCeti.RoofProfile.isLeast_return`: the
  first return map to the fibre over `0` is `φ`, and the first return time is `R`.
* `TauCeti.RoofProfile.suspensionFlow_birkhoffSum_mk_zero`: the later returns happen at the Birkhoff
  sums of `R`.
* `TauCeti.RoofProfile.minimalPeriod_suspensionFlow_mk`: if `x` has least period `n` under
  `φ`, then the least period of `[t, x]` is the Birkhoff sum of `R` over the orbit of `x`.

## Implementation notes

The mapping torus and the field `∂_t` do not depend on the roof. The flow depends on the profile,
but its returns to the fibre over `0` do not. The measurable counterpart on the space under the roof
is `TauCeti.SuspensionSpace`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
* R. Bowen, D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975), Section 1,
  p. 182, and Section 2, pp. 183–184.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace TauCeti

open SmoothMappingTorus

/-! ### Profiles of a roof -/

/-- A profile of the roof `R`: a constant `0 < c ≤ R` and a smooth function `ρ ≥ 0` on `ℝ` with
closed support in `(0, 1)` and integral `1`. It distributes the return time `R x` over the vertical
segment `{[s, x] | 0 ≤ s ≤ 1}` of the mapping torus as the density `c + (R x - c) ρ(s)`. -/
@[ext]
structure RoofProfile {M : Type*} (R : M → ℝ) where
  /-- The constant `c`, the density near the ends of the segment. -/
  base : ℝ
  /-- The function `ρ`. -/
  bump : ℝ → ℝ
  base_pos : 0 < base
  base_le : ∀ x, base ≤ R x
  contDiff_bump : ContDiff ℝ ∞ bump
  bump_nonneg : ∀ s, 0 ≤ bump s
  tsupport_bump_subset : tsupport bump ⊆ Ioo 0 1
  integral_bump : ∫ s in (0 : ℝ)..1, bump s = 1

namespace RoofProfile

section Profile

variable {M : Type*} {R : M → ℝ}

/-- Every positive lower bound of the roof is the constant of a profile. -/
theorem exists_base_eq {c : ℝ} (hc : 0 < c) (hcR : ∀ x, c ≤ R x) :
    ∃ P : RoofProfile R, P.base = c := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hsupp : tsupport (f.normed volume) ⊆ Ioo 0 1 := by
    rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num [f]) (by norm_num [f])
  refine ⟨⟨c, f.normed volume, hc, hcR, f.contDiff_normed, f.nonneg_normed, hsupp, ?_⟩, rfl⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    ((subset_tsupport _).trans (hsupp.trans Ioo_subset_Ioc_self)), f.integral_normed]

/-- A positive continuous roof on a compact space has a profile whose constant is strictly below
the roof. -/
theorem exists_base_lt [TopologicalSpace M] [CompactSpace M] (hR : Continuous R)
    (hpos : ∀ x, 0 < R x) : ∃ P : RoofProfile R, ∀ x, P.base < R x := by
  obtain ⟨m, hm, hmR⟩ := isCompact_univ.exists_forall_le' hR.continuousOn fun x _ ↦ hpos x
  obtain ⟨P, hP⟩ := exists_base_eq (half_pos hm) fun x ↦
    (half_le_self hm.le).trans (hmR x (mem_univ x))
  exact ⟨P, fun x ↦ hP ▸ (half_lt_self hm).trans_le (hmR x (mem_univ x))⟩

/-- A roof with a profile is positive. -/
theorem roof_pos (P : RoofProfile R) (x : M) : 0 < R x := P.base_pos.trans_le (P.base_le x)

variable (P : RoofProfile R)

/-- The function `ρ` vanishes outside `(0, 1)`. -/
theorem bump_eq_zero {s : ℝ} (hs : s ∉ Ioo (0 : ℝ) 1) : P.bump s = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hs (P.tsupport_bump_subset h)

/-- The periodic extension of `ρ` from `[0, 1)` vanishes near every integer. -/
private theorem eventually_bump_fract_eq_zero (k : ℤ) :
    ∀ᶠ s in 𝓝 (k : ℝ), P.bump (Int.fract s) = 0 := by
  have hev {a : ℝ} (ha : a ∉ Ioo (0 : ℝ) 1) : ∀ᶠ s in 𝓝 a, P.bump s = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h ↦ ha (P.tsupport_bump_subset h)
  rw [← nhdsLT_sup_nhdsGE, eventually_sup]
  exact ⟨(tendsto_fract_left' k).eventually (hev (by simp)),
    (tendsto_fract_right' k).eventually (hev (by simp))⟩

end Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : M → ℝ} (P : RoofProfile R)

/-! ### The slowness and the speed -/

section Speed

variable {m : ℕ∞ω} (φ : M ≃ₘ^m⟮I, I⟯ M)

/-- The function `w` on the mapping torus with `w([s, x]) = c + (R x - c) ρ(s)` for `0 ≤ s ≤ 1`
(`TauCeti.RoofProfile.slowness_mk_of_mem_Icc`): the time per unit of height that the suspension flow
with roof `R` spends at `[s, x]`. -/
def slowness : SmoothMappingTorus φ → ℝ :=
  lift φ (fun s x ↦ P.base + (R ((φ ^ ⌊s⌋) x) - P.base) * P.bump (Int.fract s)) fun s x ↦ by
    rw [Int.floor_add_one, Int.fract_add_one, zpow_add_one, Diffeomorph.mul_apply]

/-- The slowness at `[s, x]`, for any real height `s`. -/
@[simp]
theorem slowness_mk (s : ℝ) (x : M) : P.slowness φ (SmoothMappingTorus.mk φ s x) =
    P.base + (R ((φ ^ ⌊s⌋) x) - P.base) * P.bump (Int.fract s) := by
  rw [slowness, lift_mk]

/-- The slowness at `[s, x]` is `c + (R x - c) ρ(s)` for `0 ≤ s ≤ 1`. -/
theorem slowness_mk_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : M) :
    P.slowness φ (SmoothMappingTorus.mk φ s x) = P.base + (R x - P.base) * P.bump s := by
  rcases hs.2.eq_or_lt with rfl | hs₁
  · simp [P.bump_eq_zero]
  · rw [slowness_mk, Int.floor_eq_zero_iff.2 ⟨hs.1, hs₁⟩, Int.fract_eq_self.2 ⟨hs.1, hs₁⟩,
      zpow_zero, Diffeomorph.one_apply]

/-- The slowness is at least the constant `c` of the profile. -/
theorem base_le_slowness (y : SmoothMappingTorus φ) : P.base ≤ P.slowness φ y := by
  obtain ⟨⟨s, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  rw [uncurry_apply_pair, slowness_mk]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (P.base_le _)) (P.bump_nonneg _))

/-- The slowness is positive. -/
theorem slowness_pos (y : SmoothMappingTorus φ) : 0 < P.slowness φ y :=
  P.base_pos.trans_le (P.base_le_slowness φ y)

/-- The function `h` on the mapping torus with `h([s, x]) = 1 / (c + (R x - c) ρ(s))` for
`0 ≤ s ≤ 1` (`TauCeti.RoofProfile.speed_mk_of_mem_Icc`): the speed at `[s, x]` of the suspension
flow with roof `R`. -/
def speed (y : SmoothMappingTorus φ) : ℝ := (P.slowness φ y)⁻¹

/-- The speed is the inverse of the slowness. -/
theorem speed_def (y : SmoothMappingTorus φ) : P.speed φ y = (P.slowness φ y)⁻¹ := (rfl)

/-- The speed at `[s, x]`, for any real height `s`. -/
@[simp]
theorem speed_mk (s : ℝ) (x : M) : P.speed φ (SmoothMappingTorus.mk φ s x) =
    (P.base + (R ((φ ^ ⌊s⌋) x) - P.base) * P.bump (Int.fract s))⁻¹ := by
  rw [speed_def, slowness_mk]

/-- The slowness is the inverse of the speed. -/
@[simp]
theorem inv_speed (y : SmoothMappingTorus φ) : (P.speed φ y)⁻¹ = P.slowness φ y := by
  rw [speed_def, inv_inv]

/-- The speed at `[s, x]` is `1 / (c + (R x - c) ρ(s))` for `0 ≤ s ≤ 1`. -/
theorem speed_mk_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : M) :
    P.speed φ (SmoothMappingTorus.mk φ s x) = (P.base + (R x - P.base) * P.bump s)⁻¹ := by
  rw [speed_def, slowness_mk_of_mem_Icc P φ hs]

/-- The speed is positive. -/
theorem speed_pos (y : SmoothMappingTorus φ) : 0 < P.speed φ y :=
  inv_pos.2 (P.slowness_pos φ y)

section Manifold

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I m M]

/-- Near the fibre over `0` the speed is the constant `1 / c`. -/
theorem speed_eventuallyEq (x : M) :
    P.speed φ =ᶠ[𝓝 (SmoothMappingTorus.mk φ 0 x)] fun _ ↦ P.base⁻¹ := by
  have hmap := (isLocalDiffeomorph_uncurry_mk φ).isLocalHomeomorph.map_nhds_eq (0, x)
  rw [uncurry_apply_pair] at hmap
  rw [EventuallyEq, ← hmap, eventually_map]
  have hfst : Tendsto (Prod.fst : ℝ × M → ℝ) (𝓝 (0, x)) (𝓝 ((0 : ℤ) : ℝ)) := by
    simpa using (continuous_fst (X := ℝ) (Y := M)).tendsto (0, x)
  filter_upwards [hfst.eventually (P.eventually_bump_fract_eq_zero 0)] with p hp
  rw [uncurry_def, speed_mk, hp, mul_zero, add_zero]

/-- The slowness is `C^n` when the roof is. -/
theorem contMDiff_slowness {n : ℕ∞} (hn : (n : ℕ∞ω) ≤ m) (hR : ContMDiff I 𝓘(ℝ) n R) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (P.slowness φ) := by
  refine (contMDiff_lift_iff φ _ hn).2 fun ⟨s₀, x₀⟩ ↦ ?_
  have hfst : Tendsto (Prod.fst : ℝ × M → ℝ) (𝓝 (s₀, x₀)) (𝓝 s₀) := continuous_fst.tendsto _
  rcases (Int.floor_le s₀).eq_or_lt with hs₀ | hs₀
  · -- Near an integral height the function is constant.
    refine (contMDiffAt_const (c := P.base)).congr_of_eventuallyEq ?_
    have hev := P.eventually_bump_fract_eq_zero ⌊s₀⌋
    rw [hs₀] at hev
    filter_upwards [hfst.eventually hev] with p hp
    simp only [uncurry_def, hp, mul_zero, add_zero]
  · -- Elsewhere the integer part of the height is locally constant.
    have hsmooth : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n fun p : ℝ × M ↦
        P.base + (R ((φ ^ ⌊s₀⌋) p.2) - P.base) * P.bump (p.1 - ⌊s₀⌋) := by
      have hbump : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun s : ℝ ↦ P.bump (s - ⌊s₀⌋) :=
        ((P.contDiff_bump.of_le (by exact_mod_cast le_top)).comp
          (contDiff_id.sub contDiff_const)).contMDiff
      exact contMDiff_const.add (((hR.comp (((φ ^ ⌊s₀⌋).contMDiff.of_le hn).comp
        contMDiff_snd)).sub contMDiff_const).mul (hbump.comp contMDiff_fst))
    refine hsmooth.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hfst.eventually (Ioo_mem_nhds hs₀ (Int.lt_floor_add_one s₀))] with p hp
    simp only [uncurry_def, Int.fract, Int.floor_eq_iff.2 ⟨hp.1.le, hp.2⟩]

/-- The speed is `C^n` when the roof is. -/
theorem contMDiff_speed {n : ℕ∞} (hn : (n : ℕ∞ω) ≤ m) (hR : ContMDiff I 𝓘(ℝ) n R) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (P.speed φ) :=
  (P.contMDiff_slowness φ hn hR).inv₀ fun y ↦ (P.slowness_pos φ y).ne'

end Manifold

/-! ### The time spent on a vertical segment -/

/-- Over the `k`-th unit segment above `x`, the slowness is `c + (R (φ^k x) - c) ρ(s - k)`. -/
private theorem slowness_mk_of_mem_uIcc_natCast (x : M) {k : ℕ} {s : ℝ}
    (hs : s ∈ uIcc (k : ℝ) (k + 1)) :
    P.slowness φ (SmoothMappingTorus.mk φ s x) =
      P.base + (R (φ^[k] x) - P.base) * P.bump (s - k) := by
  rw [uIcc_of_le (by linarith)] at hs
  rw [← P.slowness_mk_of_mem_Icc φ ⟨by linarith [hs.1], by linarith [hs.2]⟩, ← mk_add_natCast,
    sub_add_cancel]

/-- The integral of the slowness over the vertical segment of height `n` above `[0, x]` is the
`n`-th Birkhoff sum of the roof. -/
theorem intervalIntegral_slowness_mk (n : ℕ) (x : M) :
    ∫ s in (0 : ℝ)..n, P.slowness φ (SmoothMappingTorus.mk φ s x) = birkhoffSum φ R n x := by
  have hcont (k : ℕ) :
      Continuous fun s : ℝ ↦ P.base + (R (φ^[k] x) - P.base) * P.bump (s - k) :=
    continuous_const.add (continuous_const.mul
      (P.contDiff_bump.continuous.comp (continuous_sub_right _)))
  have hint (k : ℕ) : IntervalIntegrable (fun s ↦ P.slowness φ (SmoothMappingTorus.mk φ s x))
      volume k (k + 1) :=
    ((hcont k).intervalIntegrable _ _).congr fun s hs ↦
      (P.slowness_mk_of_mem_uIcc_natCast φ x (uIoc_subset_uIcc hs)).symm
  have hval (k : ℕ) : ∫ s in (k : ℝ)..(k + 1), P.slowness φ (SmoothMappingTorus.mk φ s x) =
      R (φ^[k] x) := by
    rw [intervalIntegral.integral_congr fun s hs ↦ P.slowness_mk_of_mem_uIcc_natCast φ x hs,
      intervalIntegral.integral_comp_sub_right
        (fun s ↦ P.base + (R (φ^[k] x) - P.base) * P.bump s), sub_self, add_sub_cancel_left,
      intervalIntegral.integral_add intervalIntegrable_const
        ((P.contDiff_bump.continuous.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, P.integral_bump]
    simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun s ↦ P.slowness φ (SmoothMappingTorus.mk φ s x)) (a := fun k : ℕ ↦ (k : ℝ)) (n := n)
    fun k _ ↦ by simpa using hint k
  simp only [Nat.cast_add, Nat.cast_one, hval, Nat.cast_zero] at hsum
  rw [← hsum, birkhoffSum]

end Speed

/-! ### The suspension flow -/

section Flow

variable [T2Space M] [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)

/-- The field `h ∂_t` on the mapping torus, for the speed `h`, is `C^n` when the roof is. -/
theorem contMDiff_speed_smul_timeVectorField [LocallyCompactSpace M] {n : ℕ∞}
    (hR : ContMDiff I 𝓘(ℝ) n R) :
    ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent n fun y ↦
      (⟨y, P.speed φ y • timeVectorField φ y⟩ :
        TangentBundle (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) :=
  (P.contMDiff_speed φ (by exact_mod_cast le_top) hR).smul_section (contMDiff_timeVectorField φ)

variable [CompactSpace M] [BoundarylessManifold I M] [CompleteSpace E]

/-- The **suspension flow** of `φ` with roof `R`, on the mapping torus of `φ`: the flow of the field
`h ∂_t`, with `h([s, x]) = 1 / (c + (R x - c) ρ(s))` for `0 ≤ s ≤ 1`. -/
def suspensionFlow (hR : ContMDiff I 𝓘(ℝ) 1 R) : Flow ℝ (SmoothMappingTorus φ) :=
  globalFlow (fun y ↦ P.speed φ y • timeVectorField φ y)
    (P.contMDiff_speed_smul_timeVectorField φ (n := 1) hR)
    (isCompleteVectorField_of_compactSpace (P.contMDiff_speed_smul_timeVectorField φ (n := 1) hR))

/-- The suspension flow with roof `R` is the global flow of the field `h ∂_t`. -/
theorem suspensionFlow_def (hR : ContMDiff I 𝓘(ℝ) 1 R) : P.suspensionFlow φ hR =
    globalFlow (fun y ↦ P.speed φ y • timeVectorField φ y)
      (P.contMDiff_speed_smul_timeVectorField φ (n := 1) hR)
      (isCompleteVectorField_of_compactSpace
        (P.contMDiff_speed_smul_timeVectorField φ (n := 1) hR)) := (rfl)

/-- The generator of the suspension flow with roof `R` is the field `h ∂_t`. -/
@[simp]
theorem generator_suspensionFlow (hR : ContMDiff I 𝓘(ℝ) 1 R) :
    (P.suspensionFlow φ hR).generator (𝓘(ℝ).prod I) =
      fun y ↦ P.speed φ y • timeVectorField φ y := by
  rw [suspensionFlow_def, generator_globalFlow]

/-- The suspension flow with a `C^n` roof, `1 ≤ n ≤ ∞`, is jointly `C^n`. -/
theorem contMDiff_uncurry_suspensionFlow {n : ℕ∞} (hn : 1 ≤ n) (hR : ContMDiff I 𝓘(ℝ) n R) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) n
      (uncurry (P.suspensionFlow φ (hR.of_le (by exact_mod_cast hn))).toFun) := by
  rw [suspensionFlow_def]
  exact contMDiff_globalFlow_uncurry _ hn (P.contMDiff_speed_smul_timeVectorField φ hR)

variable (hR : ContMDiff I 𝓘(ℝ) 1 R)

/-- The suspension flow with roof `R` moves `y` to the point at height `t` above it in the time
`∫₀ᵗ w`, the integral of the slowness along the vertical segment. -/
theorem suspensionFlow_intervalIntegral (t : ℝ) (y : SmoothMappingTorus φ) :
    P.suspensionFlow φ hR (∫ s in 0..t, P.slowness φ (flow φ s y)) y = flow φ t y := by
  simpa using Flow.apply_intervalIntegral_inv (I := 𝓘(ℝ).prod I) (g := flow φ)
    (ψ := P.suspensionFlow φ hR) (h := P.speed φ)
    ((contMDiff_uncurry_flow φ).mdifferentiable (by simp))
    ((P.contMDiff_uncurry_suspensionFlow φ (n := 1) le_rfl hR).mdifferentiable one_ne_zero)
    (P.contMDiff_speed φ (n := 1) (by simp) hR).continuous (fun y ↦ (P.speed_pos φ y).ne')
    (fun y ↦ by simp) t y

/-- **Return times.** The suspension flow with roof `R` carries `[0, x]` to `[0, φ^n x]` in the time
`R x + R (φ x) + ⋯ + R (φ^(n - 1) x)`. -/
@[simp]
theorem suspensionFlow_birkhoffSum_mk_zero (n : ℕ) (x : M) :
    P.suspensionFlow φ hR (birkhoffSum φ R n x) (SmoothMappingTorus.mk φ 0 x) =
      SmoothMappingTorus.mk φ 0 (φ^[n] x) := by
  have h := P.suspensionFlow_intervalIntegral φ hR n (SmoothMappingTorus.mk φ 0 x)
  simp only [flow_mk, zero_add, intervalIntegral_slowness_mk] at h
  rw [h, ← mk_add_natCast, zero_add]

/-- **The return map.** The suspension flow with roof `R` carries `[0, x]` to `[0, φ x]` in the time
`R x`. That it does not return earlier is `TauCeti.RoofProfile.isLeast_return`. -/
@[simp]
theorem suspensionFlow_roof_mk_zero (x : M) :
    P.suspensionFlow φ hR (R x) (SmoothMappingTorus.mk φ 0 x) =
      SmoothMappingTorus.mk φ 0 (φ x) := by
  simpa using P.suspensionFlow_birkhoffSum_mk_zero φ hR 1 x

/-- Before the time of the `n`-th return, the orbit of `[0, x]` is at a height in `(0, n)`. -/
theorem exists_mem_Ioo_suspensionFlow_mk_zero_eq {n : ℕ} {x : M} {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (birkhoffSum φ R n x)) :
    ∃ t ∈ Ioo (0 : ℝ) n, P.suspensionFlow φ hR τ (SmoothMappingTorus.mk φ 0 x) =
      SmoothMappingTorus.mk φ t x := by
  have h := Flow.exists_mem_Ioo_apply_eq_of_generator_eq_smul (I := 𝓘(ℝ).prod I) (g := flow φ)
    (ψ := P.suspensionFlow φ hR) (h := P.speed φ)
    ((contMDiff_uncurry_flow φ).mdifferentiable (by simp))
    ((P.contMDiff_uncurry_suspensionFlow φ (n := 1) le_rfl hR).mdifferentiable one_ne_zero)
    (P.contMDiff_speed φ (n := 1) (by simp) hR).continuous (fun y ↦ (P.speed_pos φ y).ne')
    (fun y ↦ by simp) (Nat.cast_nonneg n) (x := SmoothMappingTorus.mk φ 0 x) (τ := τ)
    (by simpa only [inv_speed, flow_mk, zero_add, intervalIntegral_slowness_mk] using hτ)
  simpa using h

/-- **The first return time.** The first positive time at which the orbit of `[0, x]` under the
suspension flow with roof `R` returns to the fibre over `0` is `R x`. -/
theorem isLeast_return (x : M) :
    IsLeast {τ : ℝ | 0 < τ ∧ P.suspensionFlow φ hR τ (SmoothMappingTorus.mk φ 0 x) ∈
      range (SmoothMappingTorus.mk φ 0)} (R x) := by
  refine ⟨⟨P.roof_pos x, φ x, (P.suspensionFlow_roof_mk_zero φ hR x).symm⟩,
    fun τ ⟨hτ, z, hz⟩ ↦ not_lt.1 fun hlt ↦ ?_⟩
  obtain ⟨t, ht, h⟩ := P.exists_mem_Ioo_suspensionFlow_mk_zero_eq φ hR (n := 1) (x := x)
    ⟨hτ, by simpa using hlt⟩
  obtain ⟨k, hk, -⟩ := (mk_eq_mk_iff φ).1 (h.symm.trans hz.symm)
  rw [hk, zero_add] at ht
  have h₀ : 0 < k := by exact_mod_cast ht.1
  have h₁ : k < 1 := by exact_mod_cast ht.2
  omega

/-- A positive period of `[0, x]` is at least the time that the orbit takes to run once through the
orbit of `x` under `φ`, which is then finite. -/
private theorem minimalPeriod_pos_and_birkhoffSum_le {x : M} {τ : ℝ} (hτ : 0 < τ)
    (h : P.suspensionFlow φ hR τ (SmoothMappingTorus.mk φ 0 x) = SmoothMappingTorus.mk φ 0 x) :
    0 < minimalPeriod φ x ∧ birkhoffSum φ R (minimalPeriod φ x) x ≤ τ := by
  -- A return before the `n`-th passage happens at a height in `(0, n)` divisible by the period.
  have key {n : ℕ} (hn : τ < birkhoffSum φ R n x) :
      0 < minimalPeriod φ x ∧ minimalPeriod φ x < n := by
    obtain ⟨t, ht, hte⟩ := P.exists_mem_Ioo_suspensionFlow_mk_zero_eq φ hR ⟨hτ, hn⟩
    have hmem := (mk_eq_mk_iff_sub_mem_zmultiples φ).1 (hte.symm.trans h)
    rw [sub_zero, AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨k, rfl⟩ := hmem
    rw [zsmul_eq_mul] at ht
    have h₁ : 0 < k * (minimalPeriod φ x : ℤ) := by exact_mod_cast ht.1
    have h₂ : k * (minimalPeriod φ x : ℤ) < n := by exact_mod_cast ht.2
    have hp : 0 < minimalPeriod φ x := Nat.pos_of_ne_zero fun h₀ ↦ by simp [h₀] at h₁
    have hk : 0 < k := pos_of_mul_pos_left h₁ (Int.natCast_nonneg _)
    exact ⟨hp, by exact_mod_cast (le_mul_of_one_le_left (Int.natCast_nonneg _) hk).trans_lt h₂⟩
  obtain ⟨n, hn⟩ := exists_lt_nsmul P.base_pos τ
  exact ⟨(key (hn.trans_le (nsmul_le_birkhoffSum P.base_le n x))).1,
    not_lt.1 fun hlt ↦ (key hlt).2.false⟩

/-- The case of height `0` in `TauCeti.RoofProfile.minimalPeriod_suspensionFlow_mk`. -/
private theorem minimalPeriod_suspensionFlow_mk_zero (x : M) :
    (P.suspensionFlow φ hR).minimalPeriod (SmoothMappingTorus.mk φ 0 x) =
      birkhoffSum φ R (minimalPeriod φ x) x := by
  set ψ := P.suspensionFlow φ hR with hψ
  rcases (minimalPeriod φ x).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, birkhoffSum_zero, Pi.zero_apply]
    by_contra hne
    have := (P.minimalPeriod_pos_and_birkhoffSum_le φ hR
      ((ψ.minimalPeriod_nonneg _).lt_of_ne' hne) (ψ.apply_minimalPeriod _)).1
    omega
  have hret : ψ (birkhoffSum φ R (minimalPeriod φ x) x) (SmoothMappingTorus.mk φ 0 x) =
      SmoothMappingTorus.mk φ 0 x := by
    rw [hψ, suspensionFlow_birkhoffSum_mk_zero, iterate_minimalPeriod]
  have hpos : 0 < birkhoffSum φ R (minimalPeriod φ x) x :=
    (nsmul_pos P.base_pos h₀.ne').trans_le (nsmul_le_birkhoffSum P.base_le _ x)
  refine (ψ.minimalPeriod_le hret hpos).antisymm
    (P.minimalPeriod_pos_and_birkhoffSum_le φ hR ?_ (ψ.apply_minimalPeriod _)).2
  -- The point `[0, x]` is not a rest point, since it leaves the fibre over `0`.
  refine ψ.minimalPeriod_pos_iff.2 ⟨⟨R x / 2, fun h ↦ ?_⟩, _, hpos.ne', hret⟩
  linarith [P.roof_pos x, (P.isLeast_return φ hR x).2 ⟨half_pos (P.roof_pos x), x, h.symm⟩]

/-- **Periods of closed orbits.** If `x` has least period `n` under `φ`, then the least period of
`[t, x]` under the suspension flow with roof `R` is the Birkhoff sum
`R x + R (φ x) + ⋯ + R (φ^(n - 1) x)`. If `x` is not periodic, both sides are `0`. -/
@[simp]
theorem minimalPeriod_suspensionFlow_mk (t : ℝ) (x : M) :
    (P.suspensionFlow φ hR).minimalPeriod (SmoothMappingTorus.mk φ t x) =
      birkhoffSum φ R (minimalPeriod φ x) x := by
  -- The point `[t, x]` is on the orbit of `[0, x]`.
  have h := P.suspensionFlow_intervalIntegral φ hR t (SmoothMappingTorus.mk φ 0 x)
  rw [flow_mk, zero_add] at h
  rw [← h, Flow.minimalPeriod_apply, minimalPeriod_suspensionFlow_mk_zero]

/-- If `x` is a fixed point of `φ`, then the orbit of `[t, x]` under the suspension flow with roof
`R` is closed, with least period `R x`. -/
theorem minimalPeriod_suspensionFlow_mk_of_isFixedPt {x : M} (hx : IsFixedPt φ x) (t : ℝ) :
    (P.suspensionFlow φ hR).minimalPeriod (SmoothMappingTorus.mk φ t x) = R x := by
  rw [minimalPeriod_suspensionFlow_mk, minimalPeriod_eq_one_iff_isFixedPt.2 hx,
    birkhoffSum_one]

end Flow

end RoofProfile

end TauCeti
