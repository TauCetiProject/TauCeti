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
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Topology.Algebra.Group.Height
public import TauCeti.Topology.Algebra.Group.Subgroup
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

If a negative power of `H` is integrable on a subgroup `Δ`, then the volume of `Δ ∩ g K g⁻¹`, for a
compact set `K`, is bounded by a power of `H g`. This also holds for `Δ = Γ A` if a negative power
of `H` is summable over `Γ`, the subgroup `A` is central, and some continuous homomorphism trivial
on `Γ` restricts to a proper map on `A`. In the application to automorphic forms
(`TauCeti.AdelicPoints.AutomorphicData.mem_automorphicForms_of_memLp`) `G` is the group of adelic
points of a reductive group over a number field, `Γ` the group of rational points, and the
homomorphism is the Harish-Chandra map, given by the idele norms of the rational characters. That it
is proper on `A` is a hypothesis there.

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
  `σ`-finite. `TauCeti.GroupHeight.HasIntegrableInvPow.discreteTopology`: if it is the counting
  measure on a `T₁` group, the group is discrete.
* `TauCeti.GroupHeight.HasIntegrableInvPow.of_hasModerateGrowth`: the condition depends on the
  height only up to polynomial equivalence.
* `TauCeti.GroupHeight.hasIntegrableInvPow_iff_exists_measure_le`: some negative power of `H` is
  integrable exactly when the volume of `{H ≤ T}` grows at most polynomially in `T`.
* `TauCeti.GroupHeight.HasIntegrableInvPow.exists_forall_measure_conj_mem_le`,
  `TauCeti.GroupHeight.exists_forall_measure_conj_mem_le_of_eq_sup`: the volume of `Δ ∩ g K g⁻¹`
  grows at most polynomially in `H g`, in the two cases above.
* `TauCeti.GroupHeight.integrable_rpow_neg_of_isInducing`: integrability of negative powers for
  linear groups, with an explicit exponent.
* `TauCeti.GroupHeight.hasIntegrableInvPow_ofMonoidHom`: the height `1 + ‖ρ x‖ + ‖ρ x⁻¹‖` of a
  linear group has an integrable negative power.
* `TauCeti.GroupHeight.integrableOn_univ_prod_rpow_neg`,
  `TauCeti.GroupHeight.HasIntegrableInvPow.exists_integrableOn_univ_prod`: for a height on a product
  `G × G'`, a negative power is integrable on `G × S` with `S` compact, if this holds on `G`.
* `TauCeti.GroupHeight.moderateGrowthSubmodule_le_of_hasModerateGrowth`: a measurable function
  of moderate growth relative to `H'` is one relative to `H` if `H'` is polynomially dominated by
  `H`.
-/

public section

open MeasureTheory Module Set Topology
open scoped ENNReal Pointwise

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

omit [OpensMeasurableSpace G] in
/-- If a negative power of a height is summable over a `T₁` group, the group is discrete. -/
theorem HasIntegrableInvPow.discreteTopology [T1Space G]
    (h : H.HasIntegrableInvPow (Measure.count : Measure G)) : DiscreteTopology G := by
  have := h.isLocallyFiniteMeasure
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  obtain ⟨s, hs, hfin⟩ := (Measure.count : Measure G).finiteAt_nhds x
  exact isOpen_singleton_of_finite_mem_nhds x hs <| not_infinite.1 fun hinf ↦
    hfin.ne (Measure.count_apply_infinite hinf)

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

/-! ### Volumes of conjugates of a compact set in a subgroup -/

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- If a negative power of the height is integrable on a subgroup `Δ`, then the volume of
`Δ ∩ g K g⁻¹`, for a compact set `K`, is bounded by a power of the height of `g`. -/
theorem HasIntegrableInvPow.exists_forall_measure_conj_mem_le {Δ : Subgroup G}
    [MeasurableSpace Δ] [OpensMeasurableSpace Δ] {ν : Measure Δ}
    (hν : (H.comp Δ.subtype Δ.continuous_subtype).HasIntegrableInvPow ν) {K : Set G}
    (hK : IsCompact K) :
    ∃ (C : ℝ) (N : ℕ), ∀ g : G, ν {δ : Δ | g⁻¹ * δ * g ∈ K} ≤ ENNReal.ofReal (C * H g ^ N) := by
  obtain ⟨s, c, hc, h⟩ := hasIntegrableInvPow_iff_exists_measure_le.1 hν
  replace h (T : ℝ) (hT : 1 ≤ T) : ν {δ : Δ | H δ ≤ T} ≤ ENNReal.ofReal (T ^ s) * c := by
    simpa using h T hT
  obtain ⟨B, N, -, hconj⟩ := H.exists_forall_mem_conj_le hK
  refine ⟨max B 1 ^ ⌈s⌉₊ * c.toReal, N * ⌈s⌉₊, fun g ↦ ?_⟩
  have hT : 1 ≤ max B 1 * H g ^ N :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (H.one_le g))
  calc ν {δ : Δ | g⁻¹ * δ * g ∈ K}
      ≤ ν {δ : Δ | H δ ≤ max B 1 * H g ^ N} := by
        refine measure_mono fun δ (hδ : g⁻¹ * δ * g ∈ K) ↦ ?_
        have := hconj _ hδ g
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
        refine this.trans ?_
        gcongr
        · exact pow_nonneg (H.nonneg g) N
        · exact le_max_left _ _
    _ ≤ ENNReal.ofReal ((max B 1 * H g ^ N) ^ s) * c := h _ hT
    _ ≤ ENNReal.ofReal ((max B 1 * H g ^ N) ^ ⌈s⌉₊) * ENNReal.ofReal c.toReal := by
        rw [ENNReal.ofReal_toReal hc, ← Real.rpow_natCast (max B 1 * H g ^ N) ⌈s⌉₊]
        gcongr ENNReal.ofReal ?_ * _
        exact Real.rpow_le_rpow_of_exponent_le hT (Nat.le_ceil s)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← pow_mul, mul_right_comm]

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **The volume of `Δ ∩ g K g⁻¹` for `Δ = Γ A`.** Let `Γ` be a subgroup for which a negative power
of the height is summable, and `A` a central subgroup. Suppose that a continuous homomorphism `π`
which is trivial on `Γ` restricts to a proper map on `A`. Then the volume of `Δ ∩ g K g⁻¹`, for a
compact set `K` and a right Haar measure on `Δ`, is bounded by a power of the height of `g`. -/
theorem exists_forall_measure_conj_mem_le_of_eq_sup [IsTopologicalGroup G]
    {Δ Γ A : Subgroup G} (hΔ : Δ = Γ ⊔ A) (hA : A ≤ Subgroup.center G) {M : Type*} [MulOneClass M]
    [TopologicalSpace M] {π : G →* M} (hπ : Continuous π) (hΓπ : Γ ≤ π.ker)
    (hAπ : IsProperMap fun a : A ↦ π a) [MeasurableSpace Γ] [BorelSpace Γ]
    (hΓ : (H.comp Γ.subtype Γ.continuous_subtype).HasIntegrableInvPow (Measure.count : Measure Γ))
    [MeasurableSpace Δ] [BorelSpace Δ] {ν : Measure Δ} [ν.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts ν] {K : Set G} (hK : IsCompact K) :
    ∃ (C : ℝ) (N : ℕ), ∀ g : G, ν {δ : Δ | g⁻¹ * δ * g ∈ K} ≤ ENNReal.ofReal (C * H g ^ N) := by
  -- If `g⁻¹ γ a g ∈ K`, then `π a ∈ π K`, so that `a` lies in a compact set `B`, and hence
  -- `g⁻¹ γ g ∈ K B⁻¹`. For a given `γ` the possible `γ a` have volume at most `ν B`.
  have hAΔ : A ≤ Δ := hΔ ▸ le_sup_right
  have hB₀ : IsCompact ((fun a : A ↦ π a) ⁻¹' (π '' K)) := hAπ.isCompact_preimage (hK.image hπ)
  let B : Set G := Subtype.val '' ((fun a : A ↦ π a) ⁻¹' (π '' K))
  have hB : IsCompact B := hB₀.image continuous_subtypeVal
  have hνB : ν (Subtype.val ⁻¹' B) < ∞ := by
    refine (measure_mono ?_).trans_lt
      (hB₀.image (Subgroup.continuous_inclusion hAΔ)).measure_lt_top
    rintro δ ⟨a, ha, haδ⟩
    exact ⟨a, ha, Subtype.ext haδ⟩
  obtain ⟨C, N, h⟩ := hΓ.exists_forall_measure_conj_mem_le (hK.mul hB.inv)
  refine ⟨C * (ν (Subtype.val ⁻¹' B)).toReal, N, fun g ↦ ?_⟩
  set F : Set Γ := {γ | g⁻¹ * γ * g ∈ K * B⁻¹}
  have hF : F.Finite := not_infinite.1 fun hinf ↦
    ((h g).trans_lt ENNReal.ofReal_lt_top).ne (Measure.count_apply_infinite hinf)
  have hΓΔ (γ : Γ) : (γ : G) ∈ Δ := hΔ ▸ (le_sup_left : Γ ≤ Γ ⊔ A) γ.property
  have hsub : {δ : Δ | g⁻¹ * δ * g ∈ K} ⊆
      ⋃ γ ∈ hF.toFinset, (· * (⟨γ, hΓΔ γ⟩ : Δ)⁻¹) ⁻¹' (Subtype.val ⁻¹' B) := by
    intro δ (hδ : g⁻¹ * δ * g ∈ K)
    have : A.Normal := Subgroup.normal_of_le_center hA
    have hδΔ : (δ : G) ∈ Γ ⊔ A := hΔ.le δ.property
    obtain ⟨γ, hγ, a, ha, hγa⟩ := Subgroup.mem_sup_of_normal_right.1 hδΔ
    have hcomm (x : G) : x * a = a * x := Subgroup.mem_center_iff.1 (hA ha) x
    have hδa : g⁻¹ * δ * g = g⁻¹ * γ * g * a := by
      rw [← hγa, hcomm γ, hcomm (g⁻¹ * γ * g)]
      simp only [← mul_assoc, hcomm g⁻¹]
    have hγg := MonoidHom.mem_ker.1 (π.normal_ker.conj_mem' γ (hΓπ hγ) g)
    have haB : a ∈ B := ⟨⟨a, ha⟩, ⟨_, hδ, by rw [hδa, map_mul, hγg, one_mul]⟩, rfl⟩
    refine mem_iUnion₂.2 ⟨⟨γ, hγ⟩, hF.mem_toFinset.2
      ⟨_, hδ, _, Set.inv_mem_inv.2 haB, by simp [hδa]⟩, ?_⟩
    simpa [← hγa, hcomm γ] using haB
  calc ν {δ : Δ | g⁻¹ * δ * g ∈ K}
      ≤ ∑ γ ∈ hF.toFinset, ν ((· * (⟨γ, hΓΔ γ⟩ : Δ)⁻¹) ⁻¹' (Subtype.val ⁻¹' B)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ Measure.count F * ν (Subtype.val ⁻¹' B) := by
        simp only [measure_preimage_mul_right, Finset.sum_const, nsmul_eq_mul]
        gcongr
        have := hF.fintype
        simpa [tsum_fintype, Set.toFinite_toFinset] using Measure.le_count_apply (s := F)
    _ ≤ ENNReal.ofReal (C * H g ^ N) * ENNReal.ofReal (ν (Subtype.val ⁻¹' B)).toReal := by
        rw [ENNReal.ofReal_toReal hνB.ne]
        gcongr
        exact h g
    _ = _ := by rw [← ENNReal.ofReal_mul' ENNReal.toReal_nonneg, mul_right_comm]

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
