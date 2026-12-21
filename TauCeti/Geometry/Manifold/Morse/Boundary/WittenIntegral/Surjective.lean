/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Dynamics.Flow.Stable.Arc
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Morse.Boundary.Augmentation

/-!
# The Witten integration map in degree one is onto the Morse cochains

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`. In
degree one it sends a `1`-form `α` to the integral Morse cochain whose value at a critical point `p`
of index `1` is the integral of `e^{t f} α` over the unstable line of `p`
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`). This file proves that, on a compact manifold
of any dimension, for every Morse function `f`, every Morse–Smale adapted pseudo-gradient `X`, all
orientation data and every `t`, this map is onto the real Morse cochains of degree one
(`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_surjective`). No orientation of the manifold
is needed.

It suffices to find, for each critical point `p` of index `1`, a form whose Witten integral
vanishes at the other critical points of index `1` and not at `p`. Let `x` be a point on one of the
two trajectories leaving `p`, where it crosses the middle level.

* **Isolating a trajectory.** Under the Morse–Smale condition there are finitely many trajectories
  from critical points of index `1` to critical points of index `0`. The closure of each of them
  adds only its two ends (`Flow.isClosed_insert_insert_orbit`), which are critical points, while
  `x` is not. Distinct trajectories do not meet
  (`TauCeti.IsAdaptedPseudoGradient.eq_of_flow_eq_flow`). So `x` has an open neighbourhood `U`
  which no trajectory other than that of `x` enters.
* **The form.** Take a smooth function `φ` with values in `[0, 1]`, vanishing off `U` and equal to
  `1` at `x`, and the `1`-form `ψ = φ df`. Its orbit integral along each trajectory other than that
  of `x` vanishes. Along the trajectory of `x` it is `∫ φ(Φ_s x) df(X(Φ_s x)) ds`, whose integrand
  is continuous, nowhere positive, as `f` decreases along `X`, and negative at `s = 0`, where
  `df_x(X x) < 0`. So this integral is negative.
* **The Witten integral.** The form `α = e^{-t f} ψ` has `e^{t f} α = ψ`, so its Witten integral at
  `p` is, up to the sign `±1` of the trajectory of `x`, the negative orbit integral above, while at
  the other critical points of index `1` it vanishes.

On a one-dimensional manifold this recovers the surjectivity used for the comparison of the Witten
complex with the Morse complex in dimension one
(`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.DegreeOne`).

## Main results

* `TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne_surjective`: every real Morse cochain of
  degree one is the Witten integral `I_t α` of a `1`-form `α`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Function Set MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {hX : IsAdaptedPseudoGradient (⇑f) X} {𝔬 : MorseOrientation (⇑f) X}
  {hf : IsMorse 𝓘(ℝ, E) f}

/-- **An open set entered by a single trajectory.** Under the Morse–Smale condition, a point `x`
where a trajectory from `p₀` to `q₀ ≠ p₀` crosses the middle level has an open neighbourhood which
no other trajectory from a critical point of index `1` to one of index `0` enters. -/
private theorem exists_isOpen_forall_flow_notMem (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p₀ q₀ x : M} (hpq₀ : p₀ ≠ q₀)
    (hx : x ∈ hX.morseTrajectorySlice p₀ q₀) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
        (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
        ∀ y ∈ hX.morseTrajectorySlice p.val.val q.val.val, y ≠ x → ∀ s, hX.flow s y ∉ U := by
  have := hf.finite_criticalPoints.to_subtype
  have hpq (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
      (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
      manifoldMorseIndex 𝓘(ℝ, E) f p.val = manifoldMorseIndex 𝓘(ℝ, E) f q.val + 1 := by
    rw [p.property, q.property]
  -- The union of the closures of the other trajectories is closed.
  set K : Set M := ⋃ (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
    (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
    ⋃ y ∈ hX.morseTrajectorySlice p.val.val q.val.val \ {x}, closure (hX.flow.orbit y)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun p ↦ isClosed_iUnion_of_finite fun q ↦
    ((h.finite_morseTrajectorySlice hf (hpq p q)).sdiff).isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hxcrit := hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpq₀
    (hX.morseTrajectorySlice_subset _ _ hx)
  refine ⟨Kᶜ, hK.isOpen_compl, ?_, fun p q y hy hyx s hs ↦ hs ?_⟩
  · simp only [K, mem_compl_iff, mem_iUnion, not_exists]
    intro p q y hy hxy
    -- The closure of the trajectory through `y` adds only its two ends, which are critical.
    have hyU := (hX.morseTrajectorySlice_subset _ _ hy.1)
    have hcl := closure_minimal ((subset_insert _ _).trans (subset_insert _ _))
      (Flow.isClosed_insert_insert_orbit hyU.1 hyU.2) hxy
    rcases hcl with rfl | rfl | hs
    · exact hxcrit (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property)
    · exact hxcrit (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.val.property)
    · obtain ⟨s, hs⟩ := (hX.flow.mem_orbit_iff).1 hs
      have hne : p.val.val ≠ q.val.val := fun he ↦ by
        have := hpq p q
        rw [Subtype.ext he] at this
        omega
      have heq : hX.flow s y = hX.flow 0 x := by rw [Flow.map_zero_apply]; exact hs
      exact hy.2 (hX.eq_of_flow_eq_flow hne hy.1 hx heq).2.2
  · exact mem_iUnion₂_of_mem (i := p) (j := q) <| mem_biUnion (x := y) ⟨hy, hyx⟩ <|
      subset_closure (hX.flow.mem_orbit y s)

/-- **The orbit integral of `φ df` is negative.** For a smooth function `φ ≥ 0` which is positive
at a regular point `y` of `f`, the orbit integral of the `1`-form `φ df` through `y` is negative:
its integrand `φ df(X)` is nowhere positive, as `f` decreases along `X`, and negative at `y`. -/
private theorem orbitIntegral_funSMulₗ_mextDerivₗ_lt_zero (hf : IsMorse 𝓘(ℝ, E) f)
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hφ : ∀ z, 0 ≤ φ z) {y : M} (hφy : 0 < φ y)
    (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    hX.orbitIntegral (SmoothForm.funSMulₗ φ (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f))) y <
      0 := by
  set ψ : SmoothForm 𝓘(ℝ, E) M ℝ 1 :=
    SmoothForm.funSMulₗ φ (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f))
  -- The integrand is `φ df(X)` along the orbit.
  have hψ (s : ℝ) : hX.orbitIntegrand ψ y s =
      φ (hX.flow s y) * mvfderiv 𝓘(ℝ, E) f (hX.flow s y) (X (hX.flow s y)) := by
    have hv : (fun _ : Fin 1 ↦ X (hX.flow s y)) = ![X (hX.flow s y)] :=
      funext fun i ↦ by fin_cases i; rfl
    simp only [orbitIntegrand_apply, ψ, SmoothForm.coe_funSMulₗ, _root_.smul_apply, hv,
      mextDerivₗ_zero_apply, smul_eq_mul]
    simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  have hnn : 0 ≤ fun s ↦ -hX.orbitIntegrand ψ y s := fun s ↦ by
    simp only [Pi.zero_apply]
    rw [hψ, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (hφ _) (hX.mvfderiv_apply_nonpos _)
  have h0 : (0 : ℝ) ∈ support fun s ↦ -hX.orbitIntegrand ψ y s := by
    rw [mem_support, hψ, Flow.map_zero_apply, neg_ne_zero]
    exact (mul_neg_of_pos_of_neg hφy (hX.mvfderiv_apply_lt_zero y hy)).ne
  have hpos := (integral_pos_iff_support_of_nonneg hnn (integrable_orbitIntegrand hf ψ y).neg).2
    ((continuous_orbitIntegrand ψ y).neg.isOpen_support.measure_pos volume ⟨0, h0⟩)
  rw [integral_neg, neg_pos] at hpos
  rwa [orbitIntegral_def]

/-- **A form seen by a single trajectory.** Under the Morse–Smale condition, let `x` be the point
where a trajectory from a critical point `p` of index `1` to one `q₀` of index `0` crosses the
middle level, and `ψ` a `1`-form whose orbit integral vanishes along every other trajectory from a
critical point of index `1` to one of index `0`, but not along that of `x`. Then the Witten
integral of `e^{-t f} ψ` vanishes at every critical point of index `1` other than `p`, and not at
`p`. -/
private theorem wittenIntegralOne_single_of_orbitIntegral (h : hX.IsMorseSmale) (t : ℝ)
    {p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}}
    {q₀ : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}} {x : M}
    (hx : x ∈ hX.morseTrajectorySlice p.val.val q₀.val.val) {ψ : SmoothForm 𝓘(ℝ, E) M ℝ 1}
    (hzero : ∀ (p' : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
      (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
      ∀ y ∈ hX.morseTrajectorySlice p'.val.val q.val.val, y ≠ x → hX.orbitIntegral ψ y = 0)
    (hne : hX.orbitIntegral ψ x ≠ 0) :
    (∀ p', p' ≠ p →
      hX.wittenIntegralOne 𝔬 hf t (expSMulEquiv 1 f (-t) ψ) (Finsupp.single p' 1) = 0) ∧
      hX.wittenIntegralOne 𝔬 hf t (expSMulEquiv 1 f (-t) ψ) (Finsupp.single p 1) ≠ 0 := by
  have hα : expSMulEquiv 1 f t (expSMulEquiv 1 f (-t) ψ) = ψ := by
    rw [← expSMulEquiv_symm, LinearEquiv.apply_symm_apply]
  refine ⟨fun p' hp' ↦ ?_, ?_⟩
  · rw [wittenIntegralOne_single h, hα]
    -- The trajectories leaving `p'` lie in the unstable manifold of `p'`, which misses `x`.
    have hne : p'.val.val ≠ p.val.val := fun he ↦ hp' (Subtype.ext (Subtype.ext he))
    refine mul_eq_zero_of_right _ (neg_eq_zero.2 (finsum_eq_zero_of_forall_eq_zero fun q ↦
      finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ ?_))
    rw [hzero p' q y hy fun hyx ↦ (Flow.disjoint_unstableSet hne).ne_of_mem
      (hX.morseTrajectorySlice_subset _ _ hy).1
      (hyx ▸ (hX.morseTrajectorySlice_subset _ _ hx).1) rfl, mul_zero]
  rw [wittenIntegralOne_single h, hα, Int.cast_one, one_mul, neg_ne_zero]
  -- Only the trajectory of `x` contributes: the others leaving `p` end elsewhere or are not it.
  have hq (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0})
      (hq : q ≠ q₀) :
      ∑ᶠ y ∈ hX.morseTrajectorySlice p.val.val q.val.val,
        (hX.indexOneTrajectorySign 𝔬 p q y : ℝ) * hX.orbitIntegral ψ y = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hqq : q.val.val ≠ q₀.val.val := fun he ↦ hq (Subtype.ext (Subtype.ext he))
    rw [hzero p q y hy fun hyx ↦ (Flow.disjoint_stableSet hqq).ne_of_mem
      (hX.morseTrajectorySlice_subset _ _ hy).2
      (hyx ▸ (hX.morseTrajectorySlice_subset _ _ hx).2) rfl, mul_zero]
  have hfin := h.finite_morseTrajectorySlice hf (p := p.val.val) (q := q₀.val.val)
    (by rw [p.property, q₀.property])
  rw [finsum_eq_single _ q₀ hq, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_eq_single_of_mem x (hfin.mem_toFinset.2 hx)
      fun y hy hyx ↦ by rw [hzero p q₀ y (hfin.mem_toFinset.1 hy) hyx, mul_zero]]
  have hsign : hX.indexOneTrajectorySign 𝔬 p q₀ x = 1 ∨
      hX.indexOneTrajectorySign 𝔬 p q₀ x = -1 := by
    rw [indexOneTrajectorySign_def]
    exact trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart p.val)
      (𝔬.coord_mfderiv_chart q₀.val) h hf (hX.morseTrajectorySlice_subset _ _ hx)
  rcases hsign with hs | hs <;> simpa [hs] using hne

/-- **A Witten integral concentrated at one critical point.** Under the Morse–Smale condition, for
every critical point `p` of index `1` there is a `1`-form whose Witten integral vanishes at every
other critical point of index `1` and not at `p`. -/
private theorem exists_wittenIntegralOne_single (h : hX.IsMorseSmale) (t : ℝ)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}) :
    ∃ α : SmoothForm 𝓘(ℝ, E) M ℝ 1,
      (∀ p', p' ≠ p → hX.wittenIntegralOne 𝔬 hf t α (Finsupp.single p' 1) = 0) ∧
        hX.wittenIntegralOne 𝔬 hf t α (Finsupp.single p 1) ≠ 0 := by
  -- A point `x` where a trajectory leaving `p` crosses the middle level, ending at `q₀`.
  obtain ⟨w, b, hb, -, -, -, hslice⟩ := h.exists_morseTrajectorySlice_eq_image_of_morseIndex_eq_one
    hf (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property) p.property
  set q₀ : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} :=
    ⟨⟨b 0, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hb 0).1⟩, (hb 0).2⟩
  have hpq₀ : p.val.val ≠ b 0 := fun he ↦ by
    have := p.property
    rw [show p.val = q₀.val from Subtype.ext he, q₀.property] at this
    exact zero_ne_one this
  have hx : w 0 ∈ hX.morseTrajectorySlice p.val.val q₀.val.val := by
    rw [hslice _ hpq₀]
    exact mem_image_of_mem w rfl
  obtain ⟨U, hU, hxU, hUy⟩ := exists_isOpen_forall_flow_notMem h hf hpq₀ hx
  -- A smooth function `φ` with values in `[0, 1]`, vanishing off `U` and equal to `1` at `x`.
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, E)
    hU.isClosed_compl isClosed_singleton (disjoint_singleton_right.2 (not_not.2 hxU))
  refine ⟨_, wittenIntegralOne_single_of_orbitIntegral h t hx (fun p' q y hy hyx ↦ ?_)
    (orbitIntegral_funSMulₗ_mextDerivₗ_lt_zero hf (fun z ↦ (hφI z).1) (by simp [hφ1 rfl])
      (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpq₀
        (hX.morseTrajectorySlice_subset _ _ hx))).ne⟩
  -- The form `φ df` vanishes along the trajectories which do not enter `U`.
  refine orbitIntegral_eq_zero_of_forall_apply_flow_eq_zero fun s ↦ ?_
  simp only [SmoothForm.coe_funSMulₗ, hφ0 (hUy p' q y hy hyx s), Pi.zero_apply, zero_smul]

/-- **The Witten integration map in degree one is onto.** On a compact manifold of any dimension,
for every Morse function, every Morse–Smale adapted pseudo-gradient, all orientation data and every
`t`, every integral Morse cochain `b` of degree one with real values is the Witten integral `I_t α`
of some `1`-form `α`. -/
theorem wittenIntegralOne_surjective (h : hX.IsMorseSmale) (t : ℝ) :
    Surjective (hX.wittenIntegralOne 𝔬 hf t) := by
  classical
  intro b
  have := hf.finite_criticalPoints.to_subtype
  have : Fintype {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1} :=
    Fintype.ofFinite _
  choose α hα0 hα1 using exists_wittenIntegralOne_single (𝔬 := 𝔬) h t
  set c := fun p ↦ hX.wittenIntegralOne 𝔬 hf t (α p) (Finsupp.single p 1)
  refine ⟨∑ p, (b (Finsupp.single p 1) / c p) • α p, Finsupp.lhom_ext fun p' n ↦ ?_⟩
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_sum, LinearMap.sum_apply]
  congr 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem p' (Finset.mem_univ _)
    fun p _ hp ↦ by rw [hα0 p p' (Ne.symm hp), mul_zero]]
  exact div_mul_cancel₀ _ (hα1 p')

end IsAdaptedPseudoGradient

end TauCeti
