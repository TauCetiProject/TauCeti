/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Topology.Algebra.Group.Height
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.NormBall
import TauCeti.MeasureTheory.Integral.Lebesgue.Sublevel.Growth
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Heights with an integrable negative power

Let `H` be a height on a topological group `G` and `μ` a measure on `G`. We say that `H` has an
integrable negative power if `∫ H x ^ (-r) ∂μ` is finite for some `r`. For the Haar measure of a
real reductive group this is a polynomial bound for the volume of the sets `{H ≤ T}`. It makes the
functions of rapid decay with respect to `H` integrable against every power of `H`.

The condition holds for every left-invariant, locally finite measure on a *linear* group: a
topological group `G` with a homomorphism `ρ` into a finite-dimensional real normed algebra `E`
which induces the topology of `G`, for instance a closed subgroup of `GL_n(ℝ)`. If `‖ρ x‖` and
`‖ρ x⁻¹‖` are at most `c * H x`, then the volume of `{H ≤ T}` is `O(T ^ (2 * dim E))`, so
`H ^ (-r)` is integrable for `r > 2 * dim E`. No reductivity is needed, and no Cartan decomposition:
the set `{H ≤ T}` is covered by `O(T ^ (2 * dim E))` left translates of a neighbourhood of `1`, by a
volume count in `E` (`MeasureTheory.exists_measure_setOf_le_le_of_isInducing`). The exponent
`2 * dim E` is not sharp.

The file also defines the space of measurable functions of moderate growth with respect to `H`.

## Main definitions

* `TauCeti.GroupHeight.HasIntegrableInvPow H μ`: some negative power of `H` is `μ`-integrable.
* `TauCeti.GroupHeight.moderateGrowthSubmodule 𝕜 E H μ`: the space of almost everywhere strongly
  measurable functions `G → E` of moderate growth.

## Main results

* `TauCeti.GroupHeight.hasIntegrableInvPow_iff_exists_rpow`: natural and real exponents give the
  same condition.
* `TauCeti.GroupHeight.hasIntegrableInvPow_one_iff`: the constant height has an integrable negative
  power exactly when the measure is finite.
* `TauCeti.GroupHeight.HasIntegrableInvPow.isLocallyFiniteMeasure`,
  `TauCeti.GroupHeight.HasIntegrableInvPow.sigmaFinite`: the measure is then locally finite and
  `σ`-finite.
* `TauCeti.GroupHeight.HasIntegrableInvPow.of_hasModerateGrowth`: the condition depends on the
  height only up to polynomial equivalence.
* `TauCeti.GroupHeight.hasIntegrableInvPow_iff_exists_measure_le`: some negative power of `H` is
  integrable exactly when the volume of `{H ≤ T}` grows at most polynomially in `T`.
* `TauCeti.GroupHeight.integrable_rpow_neg_of_isInducing`: integrability of negative powers for
  linear groups, with an explicit exponent.
* `TauCeti.GroupHeight.hasIntegrableInvPow_ofMonoidHom`: the height `1 + ‖ρ x‖ + ‖ρ x⁻¹‖` of a
  linear group has an integrable negative power.
* `TauCeti.GroupHeight.integrableOn_univ_prod_rpow_neg`,
  `TauCeti.GroupHeight.HasIntegrableInvPow.exists_integrableOn_univ_prod`: for a height on a product
  `G × G'`, a negative power is integrable on `G × S` with `S` compact, if this holds on `G`.
* `TauCeti.GroupHeight.exists_forall_norm_integral_smul_le`,
  `TauCeti.GroupHeight.exists_forall_norm_integral_smul_le_of_hasCompactSupport`: an integral
  of right translates of a function that is `O(H ^ N)` is again `O(H ^ N)`, with uniform constants.
* `TauCeti.GroupHeight.moderateGrowthSubmodule_le_of_hasModerateGrowth`: a measurable function
  of moderate growth relative to `H'` is one relative to `H` if `H'` is polynomially dominated by
  `H`.
-/

public section

open MeasureTheory Module Topology
open scoped ENNReal

namespace TauCeti.GroupHeight

variable {G : Type*} [TopologicalSpace G] [Group G] [MeasurableSpace G] {H H' : GroupHeight G}
  {μ : Measure G}

variable (H μ) in
/-- The height `H` **has an integrable negative power** with respect to the measure `μ`: the
function `H ^ (-N)` is integrable for some natural number `N`. -/
def HasIntegrableInvPow : Prop :=
  ∃ N : ℕ, Integrable (fun x ↦ (H x ^ N)⁻¹) μ

theorem hasIntegrableInvPow_def :
    H.HasIntegrableInvPow μ ↔ ∃ N : ℕ, Integrable (fun x ↦ (H x ^ N)⁻¹) μ :=
  Iff.rfl

/-- Every height has an integrable negative power with respect to a finite measure, for instance
the Haar measure of a compact group. -/
theorem HasIntegrableInvPow.of_isFiniteMeasure [IsFiniteMeasure μ] : H.HasIntegrableInvPow μ :=
  ⟨0, by simp⟩

/-- The constant height has an integrable negative power exactly when the measure is finite. So the
condition fails for the constant height and the Haar measure of a noncompact group. -/
@[simp]
theorem hasIntegrableInvPow_one_iff :
    (1 : GroupHeight G).HasIntegrableInvPow μ ↔ IsFiniteMeasure μ := by
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun _ ↦ .of_isFiniteMeasure⟩
  simp only [one_apply, one_pow, inv_one] at hN
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 hN

/-! ### Measurable functions of moderate growth -/

section ModerateGrowth

/-- The space of almost everywhere strongly measurable functions `G → E` of moderate growth
relative to the height `H`, as a submodule of all functions. The growth bound holds at every
point. -/
def moderateGrowthSubmodule (𝕜 E : Type*) [SeminormedRing 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (H : GroupHeight G) (μ : Measure G) :
    Submodule 𝕜 (G → E) where
  carrier := {φ | AEStronglyMeasurable φ μ ∧ HasModerateGrowth H φ}
  zero_mem' := ⟨aestronglyMeasurable_zero, .const 0⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2 H.one_le⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.const_smul c⟩

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E]

@[simp]
theorem mem_moderateGrowthSubmodule {φ : G → E} :
    φ ∈ H.moderateGrowthSubmodule 𝕜 E μ ↔ AEStronglyMeasurable φ μ ∧ HasModerateGrowth H φ :=
  Iff.rfl

variable (H μ) in
theorem const_mem_moderateGrowthSubmodule (c : E) :
    (fun _ ↦ c) ∈ H.moderateGrowthSubmodule 𝕜 E μ :=
  mem_moderateGrowthSubmodule.2 ⟨aestronglyMeasurable_const, .const c⟩

/-- **Change of the height.** If `H'` is polynomially dominated by `H`, then a measurable function
of moderate growth relative to `H'` is one relative to `H`. -/
theorem moderateGrowthSubmodule_le_of_hasModerateGrowth (h : HasModerateGrowth ⇑H ⇑H') :
    H'.moderateGrowthSubmodule 𝕜 E μ ≤ H.moderateGrowthSubmodule 𝕜 E μ := fun _ hφ ↦
  have ⟨hm, hg⟩ := mem_moderateGrowthSubmodule.1 hφ
  mem_moderateGrowthSubmodule.2 ⟨hm, hg.comp (φ := id) h H.nonneg⟩

end ModerateGrowth

/-! ### Integrals of translates -/

omit [MeasurableSpace G] in
variable (H) in
/-- **Integrals of translates do not raise the growth exponent**, with uniform constants. For every
real exponent `N` there are a constant `C` and a natural number `k` with the following property. Let
`β` be a function on a measure space `Y` and `a : Y → G` a map such that `H (a y) ^ k * ‖β y‖` is
integrable. Then `‖f‖ ≤ A * H ^ N` implies
`‖∫ β y • f (x * a y)‖ ≤ C * (∫ H (a y) ^ k * ‖β y‖) * A * H x ^ N`. The numbers `C` and `k` do not
depend on `β`, `a` and `f`. -/
theorem exists_forall_norm_integral_smul_le {Y 𝕜 F : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] (N : ℝ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ {β : Y → 𝕜} (a : Y → G),
      Integrable (fun y ↦ H (a y) ^ k * ‖β y‖) ν →
        ∀ (f : G → F) (A : ℝ), (∀ x, ‖f x‖ ≤ A * H x ^ N) → ∀ x,
          ‖∫ y, β y • f (x * a y) ∂ν‖ ≤ C * (∫ y, H (a y) ^ k * ‖β y‖ ∂ν) * A * H x ^ N := by
  obtain ⟨C, k, hC, hmul⟩ := H.exists_mul_rpow_le N
  refine ⟨C, k, hC.le, fun {β} a hβ f A hA x ↦ ?_⟩
  have hA₀ : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 1))
    (Real.rpow_pos_of_pos (H.pos 1) N)
  refine (norm_integral_le_of_norm_le (hβ.const_mul (C * A * H x ^ N))
    (.of_forall fun y ↦ ?_)).trans_eq ?_
  · calc ‖β y • f (x * a y)‖ ≤ ‖β y‖ * (A * (C * (H x ^ N * H (a y) ^ k))) := by
          rw [norm_smul]
          gcongr
          exact (hA _).trans (by gcongr; exact hmul x (a y))
      _ = C * A * H x ^ N * (H (a y) ^ k * ‖β y‖) := by ring
  · rw [integral_const_mul]
    ring

omit [MeasurableSpace G] in
variable (H) in
/-- **Integrals of translates against a compactly supported function do not raise the growth
exponent**, with uniform constants. This is the case of `exists_forall_norm_integral_smul_le` in
which `β` is continuous with compact support and `a` is continuous. -/
theorem exists_forall_norm_integral_smul_le_of_hasCompactSupport {Y 𝕜 F : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasureOnCompacts ν] [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] {β : Y → 𝕜} (hβ : Continuous β) (hβc : HasCompactSupport β) {a : Y → G}
    (ha : Continuous a) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : G → F) (A : ℝ), (∀ x, ‖f x‖ ≤ A * H x ^ N) →
      ∀ x, ‖∫ y, β y • f (x * a y) ∂ν‖ ≤ C * A * H x ^ N :=
  have ⟨C, k, hC, h⟩ := H.exists_forall_norm_integral_smul_le (𝕜 := 𝕜) (F := F) (ν := ν) N
  ⟨C * ∫ y, H (a y) ^ k * ‖β y‖ ∂ν, mul_nonneg hC <| integral_nonneg fun y ↦
    mul_nonneg (pow_nonneg (H.nonneg _) k) (norm_nonneg _),
    h a <| (by fun_prop : Continuous fun y ↦ H (a y) ^ k * ‖β y‖).integrable_of_hasCompactSupport
      hβc.norm.mul_left⟩

/-! ### Integrability of the negative powers -/

variable [OpensMeasurableSpace G]

/-- If one negative power of a height is integrable, so are all larger ones. -/
theorem integrable_inv_pow_of_le {N N' : ℕ} (h : Integrable (fun x ↦ (H x ^ N)⁻¹) μ)
    (hN : N ≤ N') : Integrable (fun x ↦ (H x ^ N')⁻¹) μ :=
  h.mono' (H.continuous.measurable.pow_const N').inv.aestronglyMeasurable <| .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (H.nonneg x) _))]
    exact inv_pow_le_inv_pow_of_le (H.one_le x) hN

/-- **Real exponents.** A height has an integrable negative power exactly when `H ^ (-r)` is
integrable for some real number `r`. -/
theorem hasIntegrableInvPow_iff_exists_rpow :
    H.HasIntegrableInvPow μ ↔ ∃ r : ℝ, Integrable (fun x ↦ H x ^ (-r)) μ := by
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, hN.congr (.of_forall fun x ↦ by
      simp only [Real.rpow_neg (H.nonneg x), Real.rpow_natCast])⟩
  · rintro ⟨r, hr⟩
    refine ⟨⌈r⌉₊, hr.mono' (H.continuous.measurable.pow_const _).inv.aestronglyMeasurable <|
      .of_forall fun x ↦ ?_⟩
    rw [Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (H.nonneg x) _)), ← Real.rpow_natCast,
      ← Real.rpow_neg (H.nonneg x)]
    exact Real.rpow_le_rpow_of_exponent_le (H.one_le x) (neg_le_neg (Nat.le_ceil r))

omit [OpensMeasurableSpace G] in
/-- If a height has an integrable negative power, the measure is locally finite. -/
theorem HasIntegrableInvPow.isLocallyFiniteMeasure (h : H.HasIntegrableInvPow μ) :
    IsLocallyFiniteMeasure μ := by
  obtain ⟨N, hN⟩ := h
  exact Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    ((H.continuous.pow N).inv₀ fun x ↦ (pow_pos (H.pos x) N).ne')
    (fun x ↦ inv_pos.2 (pow_pos (H.pos x) N)) hN

omit [OpensMeasurableSpace G] in
/-- If a height has an integrable negative power, the measure is `σ`-finite. -/
theorem HasIntegrableInvPow.sigmaFinite (h : H.HasIntegrableInvPow μ) : SigmaFinite μ := by
  obtain ⟨N, hN⟩ := h
  exact Measure.sigmaFinite_of_integrable_exp (f := fun x ↦ Real.log (H x ^ N)⁻¹) <| by
    simpa only [Real.exp_log (inv_pos.2 (pow_pos (H.pos _) N))] using hN

/-- **Independence of the height.** If `H` is polynomially dominated by `H'` and has an integrable
negative power, then so has `H'`. -/
theorem HasIntegrableInvPow.of_hasModerateGrowth (h : H.HasIntegrableInvPow μ)
    (hH : HasModerateGrowth ⇑H' ⇑H) : H'.HasIntegrableInvPow μ := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨C, M, hle⟩ := (HasModerateGrowth.iff_nat H'.one_le).1 hH
  replace hle (x : G) : H x ≤ C * H' x ^ M := (Real.le_norm_self _).trans (hle x)
  refine ⟨M * N, (hN.const_mul (C ^ N)).mono'
    (H'.continuous.measurable.pow_const _).inv.aestronglyMeasurable (.of_forall fun x ↦ ?_)⟩
  have hpow : H x ^ N ≤ C ^ N * H' x ^ (M * N) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (H.nonneg x) (hle x) N
  have hx := pow_pos (H.pos x) N
  have hx' := pow_pos (H'.pos x) (M * N)
  rw [Real.norm_of_nonneg (inv_nonneg.2 hx'.le)]
  field_simp
  linarith

/-- **Polynomial volume growth.** A height has an integrable negative power exactly when the measure
of its sublevel sets `{H ≤ T}` is bounded by a constant times a power of `T`, for `T ≥ 1`. -/
theorem hasIntegrableInvPow_iff_exists_measure_le :
    H.HasIntegrableInvPow μ ↔ ∃ (s : ℝ) (C : ℝ≥0∞), C ≠ ∞ ∧
      ∀ T : ℝ, 1 ≤ T → μ {x | H x ≤ T} ≤ ENNReal.ofReal (T ^ s) * C := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, _, hN.lintegral_lt_top.ne, fun T _ ↦ ?_⟩
    simpa only [Real.rpow_neg (H.nonneg _), Real.rpow_natCast] using
      measure_le_rpow_mul_lintegral_rpow_neg (A := N) H.continuous.aemeasurable
        (.of_forall H.pos) N.cast_nonneg T
  · rintro ⟨s, C, hC, h⟩
    have hs : s < max s 0 + 1 := (le_max_left s 0).trans_lt (lt_add_one _)
    exact hasIntegrableInvPow_iff_exists_rpow.2 ⟨max s 0 + 1, integrable_rpow_neg_of_measure_le_rpow
      H.continuous.aemeasurable (.of_forall H.one_le) (by positivity) hs hC h⟩

/-! ### Linear groups -/

section Linear

variable [MeasurableMul G] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
  {E : Type*} [NormedRing E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ρ : G →* E} {c : ℝ}

/-- **Integrability of negative powers of a height on a linear group.** Let `μ` be a left-invariant,
locally finite measure on `G` and `ρ` a homomorphism from `G` into a finite-dimensional real normed
algebra `E` which induces the topology of `G`. If `‖ρ x‖` and `‖ρ x⁻¹‖` are at most `c * H x`, then
`H ^ (-r)` is integrable for every `r > 2 * dim E`. -/
theorem integrable_rpow_neg_of_isInducing (hρ : IsInducing ρ) (h : ∀ x, ‖ρ x‖ ≤ c * H x)
    (h' : ∀ x, ‖ρ x⁻¹‖ ≤ c * H x) {r : ℝ} (hr : 2 * finrank ℝ E < r) :
    Integrable (fun x ↦ H x ^ (-r)) μ := by
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 1)) (H.pos 1)
  obtain ⟨C, hC, hle⟩ := exists_measure_setOf_le_le_of_isInducing μ hρ hc h h'
  exact integrable_rpow_neg_of_measure_le_rpow H.continuous.aemeasurable (.of_forall H.one_le)
    (hr.trans_le' (by positivity)) hr hC hle

/-- **The height of a linear group has an integrable negative power** with respect to every
left-invariant, locally finite measure, for instance the left Haar measures. It is not enough that
`ρ` is continuous: the height of the trivial homomorphism is constant, and constants are not
integrable on a noncompact group. -/
theorem hasIntegrableInvPow_ofMonoidHom [ContinuousInv G] (hρ : IsInducing ρ) :
    (ofMonoidHom ρ hρ.continuous).HasIntegrableInvPow μ :=
  hasIntegrableInvPow_iff_exists_rpow.2 ⟨2 * finrank ℝ E + 1,
    integrable_rpow_neg_of_isInducing (c := 1) hρ
      (fun x ↦ by rw [ofMonoidHom_apply]; linarith [norm_nonneg (ρ x⁻¹)])
      (fun x ↦ by rw [ofMonoidHom_apply]; linarith [norm_nonneg (ρ x)]) (lt_add_one _)⟩

end Linear

/-! ### Products with a compact factor -/

section Prod

variable {G' : Type*} [TopologicalSpace G'] [Group G'] [MeasurableSpace G']
  [OpensMeasurableSpace G'] [SecondCountableTopologyEither G G'] {ν : Measure G'}
  [IsFiniteMeasureOnCompacts ν] {K : GroupHeight (G × G')}

/-- **Integrability on a product with a compact factor**, for a given exponent. If `K (·, 1) ^ (-r)`
is integrable on `G` for a height `K` on `G × G'`, then `K ^ (-r)` is integrable on `G × S` for
every compact set `S`. -/
theorem integrableOn_univ_prod_rpow_neg {r : ℝ}
    (hK : Integrable (fun x ↦ K.restrictFst x ^ (-r)) μ) {S : Set G'} (hS : IsCompact S) :
    IntegrableOn (fun p ↦ K p ^ (-r)) (Set.univ ×ˢ S) (μ.prod ν) := by
  by_cases hν : SFinite ν
  swap
  · simp [IntegrableOn, Measure.prod_eq_zero_of_not_sfinite hν]
  have := (hasIntegrableInvPow_iff_exists_rpow.2 ⟨r, hK⟩).sigmaFinite
  obtain ⟨C, M, hC, h⟩ := K.exists_mul_rpow_le (-r)
  have hcont : Continuous fun y ↦ K (1, y) := K.continuous.comp (.prodMk_right 1)
  obtain ⟨B, hB⟩ := hS.bddAbove_image hcont.continuousOn
  -- The bound `K (1, y) ≤ B` holds on a closed set, so `S` lies in a measurable set `S'` of finite
  -- measure on which it holds.
  set S' : Set G' := toMeasurable ν S ∩ {y | K (1, y) ≤ B}
  have hS' : MeasurableSet S' :=
    (measurableSet_toMeasurable ν S).inter (isClosed_le hcont continuous_const).measurableSet
  have : IsFiniteMeasure (ν.restrict S') := isFiniteMeasure_restrict.2 <| ne_of_lt <|
    (measure_mono Set.inter_subset_left).trans_lt <|
      (measure_toMeasurable S).trans_lt hS.measure_lt_top
  refine IntegrableOn.mono_set (t := Set.univ ×ˢ S') ?_ <| Set.prod_mono_right <|
    Set.subset_inter (subset_toMeasurable ν S) fun y hy ↦ hB (Set.mem_image_of_mem _ hy)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  refine ((hK.comp_fst (ν.restrict S')).const_mul (C * B ^ M)).mono'
    (K.continuous.measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS')] with p hp
  have hp₁ := Real.rpow_nonneg (K.nonneg p) (-r)
  have hp₂ := Real.rpow_nonneg (K.nonneg (p.1, 1)) (-r)
  have hp₃ := K.nonneg (1, p.2)
  calc ‖K p ^ (-r)‖ ≤ C * (K (p.1, 1) ^ (-r) * K (1, p.2) ^ M) := by
        simpa [Real.norm_of_nonneg hp₁] using h (p.1, 1) (1, p.2)
    _ ≤ C * (K (p.1, 1) ^ (-r) * B ^ M) := by
        gcongr
        exact hp.2
    _ = C * B ^ M * K.restrictFst p.1 ^ (-r) := by rw [restrictFst_apply]; ring

/-- **Integrability on a product with a compact factor.** If the restriction of a height `K` on
`G × G'` to `G` has an integrable negative power, then some negative power of `K` is integrable on
`G × S` for every compact set `S`. The exponent does not depend on `S`. -/
theorem HasIntegrableInvPow.exists_integrableOn_univ_prod
    (hK : K.restrictFst.HasIntegrableInvPow μ) :
    ∃ N : ℕ, ∀ S : Set G', IsCompact S →
      IntegrableOn (fun p ↦ (K p ^ N)⁻¹) (Set.univ ×ˢ S) (μ.prod ν) := by
  obtain ⟨N, hN⟩ := hK
  have hN' : Integrable (fun x ↦ K.restrictFst x ^ (-N : ℝ)) μ := by
    simpa only [Real.rpow_neg (K.restrictFst.nonneg _), Real.rpow_natCast] using hN
  refine ⟨N, fun S hS ↦ ?_⟩
  simpa only [Real.rpow_neg (K.nonneg _), Real.rpow_natCast] using
    integrableOn_univ_prod_rpow_neg (ν := ν) hN' hS

end Prod

end TauCeti.GroupHeight
