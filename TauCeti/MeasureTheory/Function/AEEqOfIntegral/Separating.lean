/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Analysis.RCLike.BoundedContinuous
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separating multiplicative tests on compact and Polish spaces

On a Polish space, a conjugation-stable monoid of bounded continuous tests separating
points determines any integrable density. We pass to the real part of the generated
star algebra and compare the measures given by positive and negative parts.

Characters restricted to a compact orbit still multiply and conjugate pointwise, even
when the orbit has no group law. If they separate points, their moments determine a
continuous density for any finite measure positive on open sets.

The tests may also be read through a continuous map `p : Z → X` from a space `Z` that need not be
compact, with any measure `ν`. If the integrals of an integrable function `w` on `Z` against
`φ ∘ p` vanish for all tests `φ` on `X`, they vanish for all continuous `φ`. This does not give
`w = 0`, since the functions `φ ∘ p` are constant on the fibres of `p`. It does if `w = ρ I` with
a weight `ρ ≥ 0` and a function `I` for which some continuous `χ` on `X` satisfies
`χ (p z) = conj (I z)` at every `z` with `ρ z ≠ 0`: then `∫ ρ |I|² = 0`. If `I` is continuous on a
compact set `K` and constant on the fibres of `p` in `K`, then
`ContinuousMap.exists_comp_eq_iff_factorsThrough` gives a `χ` with this property on `K`.

## Main results

* `MeasureTheory.Integrable.ae_eq_zero_of_forall_mem_submonoid_integral_smul_eq_zero`:
  the criterion for bounded continuous tests on a Polish space.
* `Continuous.eq_zero_of_separatesPoints_of_forall_integral_mul_eq_zero`: the statement on the
  compact space itself.
* `MeasureTheory.Integrable.integral_comp_smul_eq_zero_of_separatesPoints`: from the tests read
  through `p` to all continuous functions read through `p`.
* `MeasureTheory.Integrable.ae_eq_zero_of_separatesPoints_of_forall_integral_comp_mul_eq_zero`:
  if `χ ∘ p = conj I` where the weight `ρ ≥ 0` is not zero, for a continuous `χ` on `X`, and `ρ I`
  is orthogonal to the tests read through `p`, then `ρ I = 0` almost everywhere.

## Attribution

The Polish-space argument uses the real subalgebra from Jakob Stiefel’s proof in
`Mathlib.MeasureTheory.Measure.FiniteMeasureExt` and the span argument of
`Submonoid.dense_span_of_separatesPoints`.

The statements for tests read through a map are adapted from
`New.SiegelWeil.integral_continuousMap_frameChar_eq_zero` and from the last step of
`New.SiegelWeil.integral_definiteBlockEmb_eq_zero_of_descentsVanish` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the tests are additive characters of
adelic frames.
-/

public section

open MeasureTheory ContinuousMap

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]

/-- A continuous density vanishes if its moments against a separating monoid of tests
closed under conjugation vanish. -/
theorem Continuous.eq_zero_of_separatesPoints_of_forall_integral_mul_eq_zero
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {f : X → 𝕜} (hf : Continuous f)
    (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ x, φ x * f x ∂μ = 0) : f = 0 := by
  have hd := S.dense_span_of_separatesPoints hstar hsep
  exact hf.eq_zero_of_forall_integral_smul_eq_zero (μ := μ)
    (hf.integrable_of_compactSpace.integral_smul_eq_zero_of_span_closure_eq_top continuous_id
      (Submodule.dense_iff_topologicalClosure_eq_top.mp hd) h)

namespace MeasureTheory.Integrable

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  {ν : Measure Z} {p : Z → X}

/-- **Tests read through a map.** Let `p : Z → X` be continuous with `X` compact, `S` a separating
monoid of continuous functions on `X` closed under conjugation, and `w` integrable on `Z`. If
`∫ φ(p z) w(z) dν = 0` for all `φ ∈ S`, then this holds for all continuous `φ` on `X`. -/
theorem integral_comp_smul_eq_zero_of_separatesPoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] {w : Z → E} (hw : Integrable w ν)
    (hp : Continuous p) (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ z, φ (p z) • w z ∂ν = 0) (φ : C(X, 𝕜)) :
    ∫ z, φ (p z) • w z ∂ν = 0 :=
  hw.integral_smul_eq_zero_of_span_closure_eq_top hp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp (S.dense_span_of_separatesPoints hstar hsep))
    h φ

/-- **Weighted functions of the tests.** Let `p : Z → X` be continuous with `X` compact, and `S` a
separating monoid of continuous functions on `X` closed under conjugation. Let `ρ ≥ 0` be a weight
and `I` a function on `Z` with `ρ I` integrable, and suppose that a continuous function `χ` on `X`
satisfies `χ (p z) = conj (I z)` at every `z` with `ρ z ≠ 0`. If `∫ φ(p z) ρ(z) I(z) dν = 0` for
all `φ ∈ S`, then `ρ I = 0` almost everywhere. -/
theorem ae_eq_zero_of_separatesPoints_of_forall_integral_comp_mul_eq_zero {ρ : Z → ℝ}
    {I : Z → 𝕜} (hw : Integrable (fun z ↦ (ρ z : 𝕜) * I z) ν) (hρ : 0 ≤ ρ) (hp : Continuous p)
    (χ : C(X, 𝕜)) (hχ : ∀ z, ρ z ≠ 0 → χ (p z) = star (I z))
    (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ z, φ (p z) * ((ρ z : 𝕜) * I z) ∂ν = 0) :
    (fun z ↦ (ρ z : 𝕜) * I z) =ᵐ[ν] 0 := by
  have hχI (z : Z) : χ (p z) * ((ρ z : 𝕜) * I z) = ((ρ z * ‖I z‖ ^ 2 : ℝ) : 𝕜) := by
    by_cases hz : ρ z = 0
    · simp [hz]
    rw [hχ z hz, mul_left_comm, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_mul,
      RCLike.ofReal_pow]
  -- So `∫ ρ |I|² = 0`.
  have hzero := hw.integral_comp_smul_eq_zero_of_separatesPoints hp S hstar hsep h χ
  have hint : Integrable (fun z ↦ χ (p z) * ((ρ z : 𝕜) * I z)) ν :=
    hw.bdd_mul (χ.continuous.comp hp).aestronglyMeasurable
      (.of_forall fun z ↦ χ.norm_coe_le_norm (p z))
  simp only [smul_eq_mul, hχI, integral_ofReal, RCLike.ofReal_eq_zero] at hzero
  simp only [hχI] at hint
  have hint' : Integrable (fun z ↦ ρ z * ‖I z‖ ^ 2) ν := by simpa using hint.re
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _)) hint').1 hzero] with z hz
  simpa using hz

open BoundedContinuousFunction RCLike
open scoped Pointwise

variable {Y E : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Y → E}

/-- On a Polish space, a separating star algebra of bounded continuous functions determines
an integrable vector-valued density. -/
theorem ae_eq_zero_of_forall_mem_subalgebra_integral_smul_eq_zero (hf : Integrable f μ)
    {A : StarSubalgebra 𝕜 (Y →ᵇ 𝕜)} (hA : (A.map (toContinuousMapStarₐ 𝕜)).SeparatesPoints)
    (h : ∀ g ∈ A, ∫ y, g y • f y ∂μ = 0) : f =ᵐ[μ] 0 := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  let R := (A.restrictScalars ℝ).comap
    (ofRealAm.compLeftContinuousBounded ℝ lipschitzWith_one_ofReal)
  have hR : (R.map (toContinuousMapₐ ℝ)).SeparatesPoints := by
    unfold R
    rw [restrict_toContinuousMap_eq_toContinuousMapStar_restrict]
    exact Subalgebra.SeparatesPoints.rclike_to_real hA
  obtain ⟨s, hs, hfs⟩ := hf.aestronglyMeasurable.isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ hs (fun c ↦ ?_) hfs
  have hc := c.integrable_comp hf
  have := isFiniteMeasure_withDensity_ofReal hc.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal hc.neg.hasFiniteIntegral
  suffices heq : μ.withDensity (fun y ↦ ENNReal.ofReal (c (f y))) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (-c (f y))) by
    filter_upwards [(withDensity_eq_iff hc.aemeasurable.ennreal_ofReal
      hc.neg.aemeasurable.ennreal_ofReal hc.lintegral_lt_top.ne).mp heq] with y hy
    simpa [ENNReal.toReal_ofReal', ← sub_eq_zero, max_zero_sub_max_neg_zero_eq_self] using
      congrArg ENNReal.toReal hy
  refine TauCeti.MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish
    (S := R.toSubmonoid) (fun x y hxy ↦ ?_) fun g hg ↦ ?_
  · obtain ⟨_, ⟨φ, hφ, rfl⟩, hne⟩ := hR hxy
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hφ
    exact ⟨g, hg, hne⟩
  have hzero : ∫ y, g y • f y ∂μ = 0 := by
    simp_rw [real_smul_eq_coe_smul (K := 𝕜)]
    exact h _ hg
  have hint : Integrable (fun y ↦ g y • f y) μ :=
    hf.bdd_smul ‖g‖ g.continuous.aestronglyMeasurable (.of_forall fun y ↦ g.norm_coe_le_norm y)
  have hn : Integrable (fun y ↦ -c (f y)) μ := hc.neg
  have hi {u : Y → ℝ} (hu : Integrable u μ) : Integrable (fun y ↦ max (u y) 0 • g y) μ :=
    (hu.sup (integrable_zero _ _ _)).smul_bdd ‖g‖ g.continuous.aestronglyMeasurable
      (.of_forall fun y ↦ g.norm_coe_le_norm y)
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul hc.aemeasurable,
    TauCeti.MeasureTheory.integral_withDensity_ofReal_eq_integral_max_smul hn.aemeasurable,
    ← sub_eq_zero, ← integral_sub (hi hc) (hi hn)]
  simp only [← sub_smul, max_zero_sub_max_neg_zero_eq_self]
  simpa only [smul_eq_mul, mul_comm, map_smul, hzero, map_zero] using c.integral_comp_comm hint

/-- On a Polish space it suffices to test against a separating, conjugation-stable monoid
of bounded continuous functions. -/
theorem ae_eq_zero_of_forall_mem_submonoid_integral_smul_eq_zero (hf : Integrable f μ)
    (S : Submonoid (Y →ᵇ 𝕜)) (hstar : ∀ g ∈ S, star g ∈ S)
    (hsep : ∀ x y : Y, x ≠ y → ∃ g ∈ S, g x ≠ g y)
    (h : ∀ g ∈ S, ∫ y, g y • f y ∂μ = 0) : f =ᵐ[μ] 0 := by
  let A := StarAlgebra.adjoin 𝕜 (S : Set (Y →ᵇ 𝕜))
  refine hf.ae_eq_zero_of_forall_mem_subalgebra_integral_smul_eq_zero (A := A)
    (fun x y hxy ↦ ?_) fun g hg ↦ ?_
  · obtain ⟨g, hg, hne⟩ := hsep x y hxy
    exact ⟨g, ⟨toContinuousMapStarₐ 𝕜 g, StarSubalgebra.mem_map.2
      ⟨g, StarAlgebra.subset_adjoin 𝕜 _ hg, rfl⟩, rfl⟩, hne⟩
  have hs : star (S : Set (Y →ᵇ 𝕜)) ⊆ S := fun φ hφ ↦ by simpa using hstar (star φ) hφ
  rw [← StarSubalgebra.mem_toSubalgebra, ← Subalgebra.mem_toSubmodule,
    StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right hs, Submonoid.closure_eq] at hg
  have hi (a : Y →ᵇ 𝕜) : Integrable (fun y ↦ a y • f y) μ :=
    hf.bdd_smul ‖a‖ a.continuous.aestronglyMeasurable
      (.of_forall fun y ↦ a.norm_coe_le_norm y)
  induction hg using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [_root_.add_apply, add_smul]
    rw [integral_add (hi a) (hi b), ha, hb, add_zero]
  | smul c a _ ha =>
    simp only [_root_.smul_apply, smul_eq_mul, mul_smul]
    rw [MeasureTheory.integral_smul, ha, smul_zero]

end MeasureTheory.Integrable
