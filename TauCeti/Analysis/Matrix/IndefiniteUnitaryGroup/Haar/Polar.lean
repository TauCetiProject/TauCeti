/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
public import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Polar coordinates on `ℂ^κ` through the unitary group

Lebesgue measure on `ℂ^κ`, `m = card κ ≥ 1`, is the image of the product of the radial measure
`π ^ m r ^ (m - 1) / (m - 1)! dr` on `(0, ∞)` and a right invariant probability measure `dh` on
the unitary group `U(κ) = Matrix.unitaryGroupOf 1` under `(r, h) ↦ h (√r e_k)`, for any basis
vector `e_k`. In integral form, for every almost everywhere measurable `g ≥ 0` on `ℂ^κ`,

`∫ g(ω) dω = ∫_0^∞ (π ^ m r ^ (m - 1) / (m - 1)!) ∫_{U(κ)} g(h (√r e_k)) dh dr`

(`Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single`). Unlike the polar
coordinates "sphere times radius" for a norm, the radial variable is the squared norm
`r = ∑ i, ‖ω i‖ ^ 2`, and the angular part is the image of the measure of the unitary group.
This is the form in which polar coordinates enter the integrals over the unitary groups of the
complex place; the Haar probability measure of `U(κ)` satisfies its hypotheses
(`Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_isHaarMeasure`), and
transferring along `TauCeti.unitaryEquivOfEq Matrix.unitaryGroupOf_one` gives the counterpart for
`Matrix.unitaryGroup κ ℂ`
(`Matrix.UnitaryGroup.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single`).

## Proof

Every `h ∈ U(κ)` has a determinant of norm one, so `ω ↦ h ω` preserves Lebesgue measure
(`Matrix.unitaryGroupOf.measurePreserving_mulVec`). Averaging over `h` and exchanging the
integrals writes `∫ g` as the integral of `Φ(ω) = ∫ g(h ω) dh`
(`MeasureTheory.lintegral_eq_lintegral_lintegral_of_measurePreserving`). A unitary matrix carries
`√r e_k` to any vector `ω` of squared norm `r`, `ω = u (√r e_k)`
(`TauCeti.exists_mem_unitaryGroup_mulVec_single_eq`), and right invariance of the measure on
`U(κ)` gives `Φ(u v) = Φ(v)` by the substitution `h ↦ h u`, so `Φ(ω)` depends only on `r`. The
radial profile `r ↦ Φ(√r e_k)` is measurable
(`Matrix.unitaryGroupOf.measurable_lintegral_mulVec_single`), and the law of the squared norm
(`TauCeti.measurePreserving_sum_norm_sq`) then gives the radial density. For an almost everywhere
measurable `g`, apply this to a measurable modification `g'`: the formula for the indicator of a
measurable null set containing `{g ≠ g'}` shows that for almost every `r > 0`, `g = g'` at
`h (√r e_k)` for almost every `h`.

## Main results

* `Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single`: polar coordinates
  for a right invariant probability measure on `U(κ)`.
* `Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_isHaarMeasure`:
  polar coordinates for the Haar probability measure of `U(κ)`.
* `Matrix.unitaryGroupOf.measurable_lintegral_mulVec_single`: the radial profile
  `r ↦ ∫ g(h (√r e_k)) dh` is measurable.
* `Matrix.UnitaryGroup.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single`: polar coordinates for a
  right invariant probability measure on `Matrix.unitaryGroup κ ℂ`.

## Provenance

Adapted from `New.Floors.lintegral_eq_polar` in `src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
where the measure on the unitary group is the normalised Haar measure; here any right invariant
probability measure is allowed.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, §VIII.2.
* S. Helgason, *Groups and Geometric Analysis*, Academic Press, 1984, Chapter I, §5.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat Real

namespace Matrix

namespace unitaryGroupOf

section Polar

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]

/-- The radial profile `r ↦ ∫ g(h (√r e_k)) dh` of a measurable `g` is measurable, for any
s-finite measure on `U(κ)`. -/
theorem measurable_lintegral_mulVec_single
    [OpensMeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [SFinite μ] (k : κ)
    {g : (κ → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun r : ℝ ↦
      ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
    g (((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ)))
    (hg.comp (measurable_mulVec_uncurry.comp (measurable_snd.prodMk ?_)))
  exact ((continuous_single k).comp (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp continuous_fst))).measurable

/-- For a right invariant measure on `U(κ)`, the average `∫ g(h ω) dh` depends only on the
squared norm of `ω`: it equals the average at `√r e_k` with `r = ∑ i, ‖ω i‖ ^ 2`. -/
private theorem lintegral_mulVec_eq_lintegral_mulVec_single
    [MeasurableMul (unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [μ.IsMulRightInvariant] (k : κ)
    (g : (κ → ℂ) → ℝ≥0∞) (ω : κ → ℂ) :
    ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ ω) ∂μ =
      ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ
        Pi.single k ((√(∑ i, ‖ω i‖ ^ 2) : ℝ) : ℂ)) ∂μ := by
  set v : κ → ℂ := Pi.single k ((√(∑ i, ‖ω i‖ ^ 2) : ℝ) : ℂ)
  obtain ⟨U, hU, hUv⟩ : ∃ U ∈ unitaryGroup κ ℂ, U *ᵥ v = ω :=
    TauCeti.exists_mem_unitaryGroup_mulVec_single_eq k ω
  have hU' : star U * 1 * U = 1 := by rw [Matrix.mul_one, Unitary.star_mul_self_of_mem hU]
  let u : unitaryGroupOf (1 : Matrix κ κ ℂ) := ofMatrix isUnit_one U hU'
  have hu : ((u : GL κ ℂ) : Matrix κ κ ℂ) = U := val_ofMatrix isUnit_one U hU'
  rw [← hUv, ← lintegral_mul_right_eq_self
    (fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ v)) u]
  simp only [Subgroup.coe_mul, Units.val_mul, hu, Matrix.mulVec_mulVec]

variable (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))

private theorem lintegral_eq_lintegral_Ioi_of_aemeasurable {κ G : Type*} [Fintype κ]
    [MeasurableSpace G] (μ : Measure G) [SFinite μ] {act : ℝ × G → (κ → ℂ)} (hact : Measurable act)
    (key : ∀ f : (κ → ℂ) → ℝ≥0∞, Measurable f →
      ∫⁻ ω, f ω = ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
          ∫⁻ u, f (act (r, u)) ∂μ)
    {g : (κ → ℂ) → ℝ≥0∞} (hg : AEMeasurable g) :
    ∫⁻ ω, g ω = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ u, g (act (r, u)) ∂μ := by
  set s := toMeasurable volume {ω | g ω ≠ hg.mk g ω}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hs0 : volume s = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hg.ae_eq_mk
  have hmeas (r : ℝ) : Measurable fun u : G ↦ s.indicator (1 : (κ → ℂ) → ℝ≥0∞) (act (r, u)) :=
    (measurable_one.indicator hs).comp (hact.comp measurable_prodMk_left)
  have : Measurable fun r : ℝ ↦ ∫⁻ u : G, s.indicator (1 : (κ → ℂ) → ℝ≥0∞) (act (r, u)) ∂μ :=
    Measurable.lintegral_prod_right' ((measurable_one.indicator hs).comp hact)
  have hind := key (s.indicator (1 : (κ → ℂ) → ℝ≥0∞)) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs, hs0, eq_comm, lintegral_eq_zero_iff' (by fun_prop)] at hind
  rw [lintegral_congr_ae hg.ae_eq_mk, key _ hg.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [hind, ae_restrict_mem measurableSet_Ioi] with r hr hr0
  have hρ : ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) /
      (Fintype.card κ - 1)!) ≠ 0 := by
    have : (0 : ℝ) < r := hr0
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h0 := (mul_eq_zero.1 hr).resolve_left hρ
  rw [lintegral_eq_zero_iff (hmeas r)] at h0
  congr 1
  refine lintegral_congr_ae (h0.mono fun u hu ↦ ?_)
  by_contra hne
  have : _ ∈ s := subset_toMeasurable _ _ (Ne.symm hne : g _ ≠ hg.mk g _)
  simp only [Set.indicator_apply_eq_zero, Pi.one_apply, Pi.zero_apply, one_ne_zero,
    imp_false] at hu
  exact hu this

/-- Polar coordinates on `ℂ^κ` for a measurable `g ≥ 0` and a right-invariant probability measure
on `U(κ)` with measurable multiplication. -/
private theorem lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_measurable
    [OpensMeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]
    [MeasurableMul (unitaryGroupOf (1 : Matrix κ κ ℂ))] [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (k : κ) {g : (κ → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω = ∫⁻ r in Ioi 0,
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  have : Nonempty κ := ⟨k⟩
  rw [lintegral_eq_lintegral_lintegral_of_measurePreserving (ν := μ)
      (T := fun p : (κ → ℂ) × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
        ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ p.1)
      (measurable_mulVec_uncurry.comp measurable_swap).aemeasurable
      (Filter.Eventually.of_forall fun h ↦ measurePreserving_mulVec isUnit_one h volume)
      hg.aemeasurable,
    lintegral_congr (lintegral_mulVec_eq_lintegral_mulVec_single μ k g),
    (TauCeti.measurePreserving_sum_norm_sq (ι := κ)).lintegral_comp
      (measurable_lintegral_mulVec_single μ k hg),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (measurable_lintegral_mulVec_single μ k hg)]
  simp only [Pi.mul_apply]

omit [MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))] in
/-- Transfer `lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_measurable` from a coarser
measurable space `m₁ ≤ m₀` with measurable multiplication. -/
private theorem lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_le
    {m₀ m₁ : MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))} (hle : m₁ ≤ m₀)
    (μ : @Measure _ m₀) [@IsProbabilityMeasure _ m₀ μ]
    [@MeasurableSingletonClass _ m₀] [@Measure.IsMulRightInvariant _ m₀ _ μ]
    [@OpensMeasurableSpace _ _ m₁] [@MeasurableMul _ m₁ _]
    (k : κ) {f : (κ → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω = ∫⁻ r in Ioi 0,
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ h, f (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  have hid : @Measurable _ _ m₀ m₁ id := fun _ hs ↦ hle _ hs
  have hprob : @IsProbabilityMeasure _ m₁ (@Measure.map _ _ m₀ m₁ id μ) :=
    ⟨by rw [@Measure.map_apply _ _ m₀ m₁ μ id hid _ MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hinv : @Measure.IsMulRightInvariant _ m₁ _ (@Measure.map _ _ m₀ m₁ id μ) :=
    @Measure.isMulRightInvariant_map_of_measurableSingletonClass _ _ _ m₀ _ _ m₁ _ μ _
      (MulHom.id _) hid Function.surjective_id
  rw [@lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_measurable _ _ _ m₁
    (@Measure.map _ _ m₀ m₁ id μ) _ _ hprob hinv k f hf]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg _ ?_
  exact @lintegral_map _ _ m₀ m₁ μ _ id
    (hf.comp ((@measurable_mulVec_uncurry _ _ _ _ m₁ _).comp
      ((@measurable_id _ m₁).prodMk (@measurable_const _ _ _ m₁ _)))) hid

/-- **Polar coordinates on `ℂ^κ` through the unitary group.** Let `m = card κ`, `k ∈ κ`, and let
`μ` be a right invariant probability measure on `U(κ) = unitaryGroupOf 1`, such as its Haar
probability measure. For every almost everywhere measurable `g ≥ 0` on `ℂ^κ`,

`∫ g(ω) dω = ∫_0^∞ (π ^ m r ^ (m - 1) / (m - 1)!) ∫_{U(κ)} g(h (√r e_k)) dμ(h) dr`.

The radial variable `r` is the squared norm, with the density of
`TauCeti.measurePreserving_sum_norm_sq`. -/
theorem lintegral_eq_lintegral_Ioi_lintegral_mulVec_single
    [OpensMeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (k : κ) {g : (κ → ℂ) → ℝ≥0∞}
    (hg : AEMeasurable g) :
    ∫⁻ ω, g ω = ∫⁻ r in Ioi 0,
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  have hφ : Measurable fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
      ((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ) :=
    measurable_mulVec_uncurry.comp (measurable_snd.prodMk
      ((continuous_single k).comp (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp continuous_fst))).measurable)
  refine lintegral_eq_lintegral_Ioi_of_aemeasurable μ hφ (fun f hf ↦ ?_) hg
  let m₀ := ‹MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))›
  let mB : MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ)) := borel _
  have : @BorelSpace _ _ mB := ⟨rfl⟩
  exact @lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_le _ _ _ m₀ mB
    OpensMeasurableSpace.borel_le μ _ _ _ (@BorelSpace.opensMeasurable _ _ mB ‹_›) _ k f hf

end Polar

section HaarProbability

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]
  [BorelSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]
  (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))

/-- **Polar coordinates on `ℂ^κ` for the Haar probability measure of `U(κ)`.** Let
`m = card κ` and `k ∈ κ`. For every almost everywhere measurable `g ≥ 0` on `ℂ^κ`,

`∫ g(ω) dω = ∫_0^∞ (π ^ m r ^ (m - 1) / (m - 1)!) ∫_{U(κ)} g(h (√r e_k)) dh dr`,

where `dh` is the Haar probability measure of `U(κ)`. Being a finite Haar measure on a locally
compact group, `dh` is right invariant
(`MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure`). -/
theorem lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_isHaarMeasure
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (k : κ) {g : (κ → ℂ) → ℝ≥0∞}
    (hg : AEMeasurable g) :
    ∫⁻ ω, g ω = ∫⁻ r in Ioi 0,
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  have := (isClosedEmbedding_val (isUnit_one (M := Matrix κ κ ℂ))).locallyCompactSpace
  have := Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  exact lintegral_eq_lintegral_Ioi_lintegral_mulVec_single μ k hg

end HaarProbability

end unitaryGroupOf

/-- **Polar coordinates on `ℂ^κ` for `unitaryGroup κ ℂ`.** The `Matrix.UnitaryGroup` counterpart of
`Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single`: for any right-invariant
probability measure `μ` on `unitaryGroup κ ℂ` with `[OpensMeasurableSpace]` and any a.e. measurable
`g : (κ → ℂ) → ℝ≥0∞`,
`∫⁻ ω, g ω = ∫⁻ r in Ioi 0, (π ^ #κ r ^ (#κ - 1) / (#κ - 1)!) * ∫⁻ u, g (u (√r e_k)) ∂μ`. -/
theorem UnitaryGroup.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single {κ : Type*} [Fintype κ]
    [DecidableEq κ] [MeasurableSpace (unitaryGroup κ ℂ)]
    [OpensMeasurableSpace (unitaryGroup κ ℂ)] (μ : Measure (unitaryGroup κ ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (k : κ) {g : (κ → ℂ) → ℝ≥0∞}
    (hg : AEMeasurable g) :
    ∫⁻ ω, g ω = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ u, g ((u : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  let : MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ)) := borel _
  have : BorelSpace (unitaryGroupOf (1 : Matrix κ κ ℂ)) := ⟨rfl⟩
  let e := (TauCeti.unitaryEquivOfEq (Matrix.unitaryGroupOf_one (n := κ) (R := ℂ))).symm
  have he : Measurable e :=
    (TauCeti.continuous_unitaryEquivOfEq_symm Matrix.unitaryGroupOf_one).measurable
  have := Measure.isMulRightInvariant_map_of_measurableSingletonClass (μ := μ) e.toMulHom he
    e.surjective
  have hφ : Measurable fun p : ℝ × unitaryGroup κ ℂ ↦
      (p.2 : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ) :=
    ((continuous_subtypeVal.comp continuous_snd).matrix_mulVec
      ((continuous_single k).comp (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp continuous_fst)))).measurable
  refine unitaryGroupOf.lintegral_eq_lintegral_Ioi_of_aemeasurable μ hφ (fun f hf ↦ ?_) hg
  rw [unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single (μ.map e) k hf.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg _ ?_
  rw [lintegral_map (f := fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
      f (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)))
    (hf.comp (unitaryGroupOf.measurable_mulVec_uncurry.comp
      (measurable_id.prodMk measurable_const))) he]
  exact lintegral_congr fun u ↦ by simp [e, TauCeti.coe_unitaryEquivOfEq_symm]

end Matrix
