/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CurveIntegral.ArcLength
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Line integrals along a restriction of a path

The *restriction* of a path `γ : ℝ → E` to a subinterval `[s, t] ⊆ [0, 1]` is the path
`TauCeti.restrictPath γ s t = γ ∘ AffineMap.lineMap s t` on `[0, 1]`, `u ↦ γ (s + u (t - s))`.
For a continuous path `γ` of finite length, the arc-length measure of the restriction, pushed
forward by the parametrization `AffineMap.lineMap s t`, is the arc-length measure of `γ`
restricted to `[s, t]`. Hence the line integral of a Borel density along the restriction is the
integral of `ρ ∘ γ` against the arc-length measure of `γ` over `[s, t]`
(`TauCeti.lineIntegral_restrictPath`). Consequently the line integral does not increase under
restriction (`TauCeti.lineIntegral_restrictPath_le`), and the line integrals along restrictions to
two consecutive subintervals add up to at most the line integral along `γ`
(`TauCeti.lineIntegral_restrictPath_add_le`). These are the facts behind the minorization rule and
the serial rule for the modulus of a path family.

## Main definitions

* `TauCeti.restrictPath γ s t`: the path `γ` restricted to `[s, t]` and parametrized by `[0, 1]`.

## Main statements

* `TauCeti.mapsTo_restrictPath_iff`: `γ|[s,t]` maps `[0, 1]` into `E'` iff `γ` maps `[s, t]`
  into `E'`.
* `TauCeti.lineIntegral_restrictPath`: `∫_{γ|[s,t]} ρ ds = ∫_{(s,t]} ρ(γ(v)) ds_γ(v)` for `s < t`.
* `TauCeti.lineIntegral_restrictPath_le`: `∫_{γ|[s,t]} ρ ds ≤ ∫_γ ρ ds`.
* `TauCeti.lineIntegral_restrictPath_add_le`: `∫_{γ|[s,t]} ρ ds + ∫_{γ|[s',t']} ρ ds ≤ ∫_γ ρ ds`
  when `t ≤ s'`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Chapter I, Section D.
-/

open Set Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace TauCeti

/-- The restriction of a path `γ` to the subinterval `[s, t]`, parametrized by `[0, 1]` through
`AffineMap.lineMap s t`: `restrictPath γ s t u = γ (s + u (t - s))`. -/
def restrictPath (γ : ℝ → E) (s t : ℝ) : ℝ → E :=
  γ ∘ (AffineMap.lineMap s t : ℝ → ℝ)

/-- The value of a restriction of a path. -/
@[simp]
theorem restrictPath_apply (γ : ℝ → E) (s t u : ℝ) :
    restrictPath γ s t u = γ (s + u * (t - s)) := by
  rw [restrictPath, Function.comp_apply, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
    smul_eq_mul, add_comm]

/-- The restriction of a path to a single point is the constant path at that point. -/
theorem restrictPath_const (γ : ℝ → E) (x : ℝ) : restrictPath γ x x = fun _ : ℝ => γ x := by
  funext u
  simp

private theorem lineMap_zero (s t : ℝ) : (AffineMap.lineMap s t : ℝ → ℝ) 0 = s := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, zero_smul, zero_add]

private theorem lineMap_one (s t : ℝ) : (AffineMap.lineMap s t : ℝ → ℝ) 1 = t := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, one_smul, sub_add_cancel]

private theorem Icc_eq_Ioc_union_zero : Icc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 ∪ ({0} : Set ℝ) := by
  ext x
  simp only [Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · intro hx
    rcases eq_or_lt_of_le hx.1 with rfl | h₀
    · exact Or.inr rfl
    · exact Or.inl ⟨h₀, hx.2⟩
  · rintro (⟨h₁, h₂⟩ | rfl)
    · exact ⟨h₁.le, h₂⟩
    · simp

private theorem disjoint_Ioc_zero : Disjoint (Ioc (0 : ℝ) 1) ({0} : Set ℝ) := by
  simp only [Set.disjoint_left, Set.mem_Ioc, Set.mem_singleton_iff]
  exact fun x hx hxs => hx.1.ne' hxs

section Restrict

variable {E : Type*} [PseudoEMetricSpace E] {γ : ℝ → E} {s t : ℝ}

/-- The parametrization `u ↦ s + u (t - s)` of `[0, 1]` onto `[s, t]` is strictly increasing when
`s < t`. -/
private theorem strictMono_lineMap (hst : s < t) :
    StrictMono (AffineMap.lineMap s t : ℝ → ℝ) := fun u v huv => by
  simp only [AffineMap.lineMap_apply, smul_eq_mul]
  exact add_lt_add_left (mul_lt_mul_of_pos_right huv (sub_pos.2 hst)) _

/-- The parametrization `u ↦ s + u (t - s)` is Borel measurable. -/
private theorem measurable_lineMap (s t : ℝ) : Measurable (AffineMap.lineMap s t : ℝ → ℝ) :=
  (AffineMap.lineMap_continuous (p := s) (q := t)).measurable

/-- The parametrization `u ↦ s + u (t - s)` maps `[a, b]` onto `[s + a (t - s), s + b (t - s)]`
when `s < t`. -/
private theorem image_lineMap_Icc (hst : s < t) (a b : ℝ) :
    (AffineMap.lineMap s t : ℝ → ℝ) '' Icc a b =
      Icc (AffineMap.lineMap s t a) (AffineMap.lineMap s t b) := by
  have hsm := strictMono_lineMap hst
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hsm.monotone hu.1, hsm.monotone hu.2⟩
  · rintro ⟨hx₁, hx₂⟩
    have hdiv : AffineMap.lineMap s t ((x - s) / (t - s)) = x := by
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, smul_eq_mul,
        div_mul_cancel₀ _ (sub_ne_zero.2 hst.ne'), sub_add_cancel]
    refine ⟨(x - s) / (t - s), ⟨?_, ?_⟩, hdiv⟩
    · refine (not_lt).mp fun h => ?_
      have := hsm.lt_iff_lt.2 h
      rw [hdiv] at this
      linarith
    · refine (not_lt).mp fun h => ?_
      have := hsm.lt_iff_lt.2 h
      rw [hdiv] at this
      linarith

/-- The parametrization `u ↦ s + u (t - s)` takes `[0, 1]` onto `[s, t]`: a value lies in `[s, t]`
exactly when its parameter lies in `[0, 1]`. -/
private theorem mem_Icc_lineMap_iff (hst : s < t) (u : ℝ) :
    AffineMap.lineMap s t u ∈ Icc s t ↔ u ∈ Icc 0 1 := by
  have hsm := strictMono_lineMap hst
  have hIcc : Icc s t =
      Icc ((AffineMap.lineMap s t : ℝ → ℝ) 0) ((AffineMap.lineMap s t : ℝ → ℝ) 1) := by
    rw [lineMap_zero, lineMap_one]
  rw [hIcc]
  exact ⟨fun h => ⟨hsm.le_iff_le.1 h.1, hsm.le_iff_le.1 h.2⟩,
    fun h => ⟨hsm.monotone h.1, hsm.monotone h.2⟩⟩

/-- The parametrization `u ↦ s + u (t - s)` takes `(0, 1]` onto `(s, t]`: a value lies in `(s, t]`
exactly when its parameter lies in `(0, 1]`. -/
private theorem mem_Ioc_lineMap_iff (hst : s < t) (u : ℝ) :
    AffineMap.lineMap s t u ∈ Ioc s t ↔ u ∈ Ioc (0 : ℝ) 1 := by
  have hsm := strictMono_lineMap hst
  have hIoc : Ioc s t =
      Ioc ((AffineMap.lineMap s t : ℝ → ℝ) 0) ((AffineMap.lineMap s t : ℝ → ℝ) 1) := by
    rw [lineMap_zero, lineMap_one]
  rw [hIoc]
  exact ⟨fun h => ⟨hsm.lt_iff_lt.1 h.1, hsm.le_iff_le.1 h.2⟩,
    fun h => ⟨hsm.lt_iff_lt.2 h.1, hsm.monotone h.2⟩⟩

private theorem image_lineMap_Icc_zero_one (hst : s ≤ t) :
    (AffineMap.lineMap s t : ℝ → ℝ) '' Icc 0 1 = Icc s t := by
  rcases hst.eq_or_lt with rfl | hst
  · rw [Icc_self]
    ext u
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, -, rfl⟩
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, smul_eq_mul, sub_self, mul_zero,
        zero_add]
    · intro h
      refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      rw [lineMap_zero, h]
  · rw [image_lineMap_Icc hst 0 1, lineMap_zero, lineMap_one]

/-- A restriction of a path to a subinterval `[s, t]` of `[0, 1]` maps `[0, 1]` into `E'` exactly
when the path itself maps `[s, t]` into `E'`. -/
theorem mapsTo_restrictPath_iff (hst : s ≤ t) {E : Type*} {γ : ℝ → E} {E' : Set E} :
    MapsTo (restrictPath γ s t) (Icc 0 1) E' ↔ MapsTo γ (Icc s t) E' := by
  constructor
  · intro h u hu
    rw [← image_lineMap_Icc_zero_one hst] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    exact h hw
  · intro h w hw
    refine h ?_
    rw [← image_lineMap_Icc_zero_one hst]
    exact mem_image_of_mem _ hw

/-- The arc-length measure of a path of finite length on `[0, 1]` is carried by `[0, 1]`. -/
private theorem arcLengthMeasure_compl_Icc (h : arcLength γ 0 1 ≠ ∞) :
    arcLengthMeasure γ (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _), arcLengthMeasure_univ h,
    arcLengthMeasure_Icc h, tsub_self]

/-- The arc-length measure of a continuous path of finite length on `[0, 1]` has no atom at `0`:
the intervals `[0, 1]` and `(0, 1]` both have the length of the path as measure. -/
private theorem arcLengthMeasure_zero (h : arcLength γ 0 1 ≠ ∞)
    (hγ : ContinuousOn γ (Icc 0 1)) : arcLengthMeasure γ ({0} : Set ℝ) = 0 := by
  have h1 := measure_union (μ := arcLengthMeasure γ) disjoint_Ioc_zero
    (measurableSet_singleton (0 : ℝ))
  rw [← Icc_eq_Ioc_union_zero, arcLengthMeasure_Icc h, arcLengthMeasure_Ioc h hγ le_rfl le_rfl]
    at h1
  have h2 : arcLength γ 0 1 + arcLengthMeasure γ ({0} : Set ℝ) - arcLength γ 0 1 =
      arcLengthMeasure γ ({0} : Set ℝ) := ENNReal.add_sub_cancel_left h
  rw [← h1] at h2
  exact h2.symm.trans (tsub_self _)

/-- The arc-length measure of a continuous path of finite length on `[0, 1]` gives `(x, y]` the
same measure as its truncation `(max x 0, min y 1]` to `[0, 1]`: the measure is carried by
`[0, 1]` and has no atom at `0`. -/
private theorem arcLengthMeasure_Ioc_eq_of_mem_Icc (h : arcLength γ 0 1 ≠ ∞)
    (hγ : ContinuousOn γ (Icc 0 1)) (x y : ℝ) :
    arcLengthMeasure γ (Ioc x y) = arcLengthMeasure γ (Ioc (max x 0) (min y 1)) := by
  have h1 : Ioc x y = (Ioc x y ∩ Icc (0 : ℝ) 1) ∪ (Ioc x y \ Icc (0 : ℝ) 1) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ioc]
    tauto
  have h2 : Ioc x y \ Icc (0 : ℝ) 1 ⊆ (Icc (0 : ℝ) 1)ᶜ := fun _ hz => hz.2
  have h3 : Ioc x y ∩ Icc (0 : ℝ) 1 ⊆ Ioc (max x 0) (min y 1) ∪ ({0} : Set ℝ) := by
    intro z hz
    rcases eq_or_lt_of_le hz.2.1 with rfl | hz0
    · exact Or.inr rfl
    · refine Or.inl ?_
      simp only [Set.mem_Ioc, max_lt_iff, le_min_iff]
      exact ⟨⟨hz.1.1, hz0⟩, ⟨hz.1.2, hz.2.2⟩⟩
  have h4 : Ioc (max x 0) (min y 1) ⊆ Ioc x y := by
    intro z hz
    simp only [Set.mem_Ioc] at hz ⊢
    exact ⟨(le_max_left x 0).trans_lt hz.1, hz.2.trans (min_le_left y 1)⟩
  refine le_antisymm ?_ (measure_mono h4)
  calc arcLengthMeasure γ (Ioc x y)
      = arcLengthMeasure γ ((Ioc x y ∩ Icc (0 : ℝ) 1) ∪ (Ioc x y \ Icc (0 : ℝ) 1)) :=
        congrArg (fun S : Set ℝ => arcLengthMeasure γ S) h1
    _ ≤ arcLengthMeasure γ (Ioc x y ∩ Icc (0 : ℝ) 1) := by
        refine (measure_union_le _ _).trans ?_
        rw [measure_mono_null h2 (arcLengthMeasure_compl_Icc h), add_zero]
    _ ≤ arcLengthMeasure γ (Ioc (max x 0) (min y 1) ∪ ({0} : Set ℝ)) := measure_mono h3
    _ ≤ arcLengthMeasure γ (Ioc (max x 0) (min y 1)) := by
        refine (measure_union_le _ _).trans ?_
        rw [arcLengthMeasure_zero h hγ, add_zero]

private theorem arcLength_restrictPath_ne_top (h : arcLength γ 0 1 ≠ ∞) (hs : 0 ≤ s) (ht : t ≤ 1)
    (hst : s < t) : arcLength (restrictPath γ s t) 0 1 ≠ ∞ := by
  have hsm := strictMono_lineMap hst
  simp only [restrictPath]
  rw [arcLength_comp_eq_of_monotoneOn γ (AffineMap.lineMap s t : ℝ → ℝ)
      (hsm.monotone.monotoneOn (Icc 0 1)) (image_lineMap_Icc hst 0 1), lineMap_zero, lineMap_one]
  exact ne_top_of_le_ne_top h (eVariationOn.mono γ (Icc_subset_Icc hs ht))

private theorem continuousOn_restrictPath (hγ : ContinuousOn γ (Icc 0 1)) (hs : 0 ≤ s)
    (ht : t ≤ 1) (hst : s < t) : ContinuousOn (restrictPath γ s t) (Icc 0 1) := by
  simp only [restrictPath]
  refine ContinuousOn.comp hγ (AffineMap.lineMap_continuous (p := s) (q := t)).continuousOn
    fun u hu => ?_
  exact Icc_subset_Icc hs ht ((mem_Icc_lineMap_iff hst u).2 hu)

/-- The inverse of the parametrization `u ↦ s + u (t - s)`, `s < t`: `x ↦ (x - s) / (t - s)`. -/
private theorem div_lineMap_self (hst : s < t) (x : ℝ) :
    (AffineMap.lineMap s t : ℝ → ℝ) ((x - s) / (t - s)) = x := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, smul_eq_mul,
    div_mul_cancel₀ _ (sub_ne_zero.2 hst.ne'), sub_add_cancel]

/-- The preimage of `(a, b]` under the parametrization `u ↦ s + u (t - s)`, `s < t`, is the
interval with endpoints `(a - s) / (t - s)` and `(b - s) / (t - s)`. -/
private theorem preimage_Ioc_lineMap (hst : s < t) (a b : ℝ) :
    (AffineMap.lineMap s t : ℝ → ℝ) ⁻¹' Ioc a b = Ioc ((a - s) / (t - s)) ((b - s) / (t - s)) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_Ioc, AffineMap.lineMap_apply, smul_eq_mul, vadd_eq_add,
    vsub_eq_sub]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(div_lt_iff₀ (sub_pos.2 hst)).2 (by linarith),
      (le_div_iff₀ (sub_pos.2 hst)).2 (by linarith)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith [(div_lt_iff₀ (sub_pos.2 hst)).1 h₁],
      by linarith [(le_div_iff₀ (sub_pos.2 hst)).1 h₂]⟩

/-- The arc-length measure of the restriction of a continuous path of finite length to
`[s, t] ⊆ [0, 1]`, `s < t`, pushed forward by the parametrization `AffineMap.lineMap s t`, is the
arc-length measure of `γ` restricted to `(s, t]`. -/
private theorem map_arcLengthMeasure_restrictPath (h : arcLength γ 0 1 ≠ ∞)
    (hγ : ContinuousOn γ (Icc 0 1)) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    Measure.map (AffineMap.lineMap s t : ℝ → ℝ) (arcLengthMeasure (restrictPath γ s t)) =
      (arcLengthMeasure γ).restrict (Ioc s t) := by
  have hfin : IsFiniteMeasure (Measure.map (AffineMap.lineMap s t : ℝ → ℝ)
      (arcLengthMeasure (restrictPath γ s t))) := Measure.isFiniteMeasure_map _ _
  have hsm := strictMono_lineMap hst
  have hγ' := continuousOn_restrictPath hγ hs ht hst
  have h' := arcLength_restrictPath_ne_top h hs ht hst
  have hdiv := div_lineMap_self hst
  have hlen : ∀ x y : ℝ, arcLength (restrictPath γ s t) x y =
      arcLength γ ((AffineMap.lineMap s t : ℝ → ℝ) x) ((AffineMap.lineMap s t : ℝ → ℝ) y) := by
    intro x y
    simp only [restrictPath]
    exact arcLength_comp_eq_of_monotoneOn γ (AffineMap.lineMap s t : ℝ → ℝ)
      (hsm.monotone.monotoneOn (Icc x y)) (image_lineMap_Icc hst x y)
  have hmax : ∀ x : ℝ,
      (AffineMap.lineMap s t : ℝ → ℝ) (max ((x - s) / (t - s)) 0) = max x s := by
    intro x
    rw [hsm.monotone.map_max, hdiv x, lineMap_zero]
  have hmin : ∀ x : ℝ,
      (AffineMap.lineMap s t : ℝ → ℝ) (min ((x - s) / (t - s)) 1) = min x t := by
    intro x
    rw [hsm.monotone.map_min, hdiv x, lineMap_one]
  have hpre := preimage_Ioc_lineMap hst
  have hioc : ∀ a b : ℝ, Ioc a b ∩ Ioc s t = Ioc (max a s) (min b t) := by
    intro a b
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
  rw [Measure.map_apply (measurable_lineMap s t) measurableSet_Ioc,
    Measure.restrict_apply' measurableSet_Ioc, hpre, hioc,
    arcLengthMeasure_Ioc_eq_of_mem_Icc h' hγ',
    arcLengthMeasure_Ioc (s := max ((a - s) / (t - s)) 0) (t := min ((b - s) / (t - s)) 1) h' hγ'
      (le_max_right _ _) (min_le_right _ _),
    hlen, hmax a, hmin b,
    arcLengthMeasure_Ioc (s := max a s) (t := min b t) h hγ (le_max_of_le_right hs)
      ((min_le_right b t).trans ht)]

/-- For the arc-length measure of a continuous path of finite length, a set integral over `[0, 1]`
is the same set integral over `(0, 1]`: there is no atom at `0`. -/
private theorem setLIntegral_Icc_eq_setLIntegral_Ioc (h : arcLength γ 0 1 ≠ ∞)
    (hγ : ContinuousOn γ (Icc 0 1)) (g : E → ℝ≥0∞) :
    ∫⁻ v in Icc (0 : ℝ) 1, g (γ v) ∂arcLengthMeasure γ =
      ∫⁻ v in Ioc (0 : ℝ) 1, g (γ v) ∂arcLengthMeasure γ := by
  rw [Icc_eq_Ioc_union_zero, lintegral_union (measurableSet_singleton (0 : ℝ)) disjoint_Ioc_zero,
    setLIntegral_measure_zero _ _ (arcLengthMeasure_zero h hγ), add_zero]

section LineIntegral

variable [MeasurableSpace E] [BorelSpace E] {ρ : E → ℝ≥0∞}

private theorem aemeasurable_comp_of_continuousOn (hρ : Measurable ρ)
    (hγ : ContinuousOn γ (Icc 0 1)) (hs : 0 ≤ s) (ht : t ≤ 1) :
    AEMeasurable (fun v => ρ (γ v)) ((arcLengthMeasure γ).restrict (Ioc s t)) := by
  have hsub : Ioc s t ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hs.trans hx.1.le, hx.2.trans ht⟩
  have hγm : AEMeasurable γ (((arcLengthMeasure γ).restrict (Icc (0 : ℝ) 1)).restrict (Ioc s t)) :=
    (ContinuousOn.aemeasurable hγ measurableSet_Icc).restrict (s := Ioc s t)
  have h1 : AEMeasurable (fun v => ρ (γ v))
      (((arcLengthMeasure γ).restrict (Icc (0 : ℝ) 1)).restrict (Ioc s t)) :=
    hρ.aemeasurable.comp_aemeasurable' (f := γ) hγm
  rwa [Measure.restrict_restrict_of_subset hsub] at h1

/-- The line integral of a Borel density along the restriction of a continuous path `γ` to a
subinterval `[s, t]` of `[0, 1]` with `s < t` is the integral of `ρ ∘ γ` against the arc-length
measure of `γ` over `(s, t]`. -/
theorem lineIntegral_restrictPath (h : arcLength γ 0 1 ≠ ∞) (hγ : ContinuousOn γ (Icc 0 1))
    (hρ : Measurable ρ) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    lineIntegral (restrictPath γ s t) ρ = ∫⁻ v in Ioc s t, ρ (γ v) ∂arcLengthMeasure γ := by
  have h' := arcLength_restrictPath_ne_top h hs ht hst
  have hf' : AEMeasurable (fun v => ρ (γ v)) (Measure.map (AffineMap.lineMap s t : ℝ → ℝ)
      (arcLengthMeasure (restrictPath γ s t))) := by
    rw [map_arcLengthMeasure_restrictPath h hγ hs ht hst]
    exact aemeasurable_comp_of_continuousOn hρ hγ hs ht
  have hself : (arcLengthMeasure (restrictPath γ s t)).restrict (Icc (0 : ℝ) 1) =
      arcLengthMeasure (restrictPath γ s t) := by
    have h1 := (Measure.restrict_add_restrict_compl (μ := arcLengthMeasure (restrictPath γ s t))
      (s := Icc (0 : ℝ) 1) measurableSet_Icc).symm
    rw [Measure.restrict_eq_zero.2 (arcLengthMeasure_compl_Icc h'), add_zero] at h1
    exact h1.symm
  rw [lineIntegral_of_arcLength_ne_top h', ← map_arcLengthMeasure_restrictPath h hγ hs ht hst,
    MeasureTheory.lintegral_map' hf' (measurable_lineMap s t).aemeasurable, hself]
  exact lintegral_congr fun _ => rfl

/-- The line integral of a Borel density along the restriction of a continuous path `γ` on
`[0, 1]` to a subinterval `[s, t] ⊆ [0, 1]` is at most the line integral along `γ`. -/
theorem lineIntegral_restrictPath_le (hγ : ContinuousOn γ (Icc 0 1)) (hρ : Measurable ρ)
    (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ 1) :
    lineIntegral (restrictPath γ s t) ρ ≤ lineIntegral γ ρ := by
  rcases eq_or_lt_of_le hle with hle | hst
  · rw [← hle, restrictPath_const γ s, lineIntegral_const_path]
    exact bot_le
  · by_cases h : arcLength γ 0 1 = ∞
    · rw [lineIntegral_of_arcLength_eq_top h]
      exact le_top
    · rw [lineIntegral_restrictPath h hγ hρ hs ht hst, lineIntegral_of_arcLength_ne_top h]
      exact lintegral_mono_set fun x hx => ⟨hs.trans hx.1.le, hx.2.trans ht⟩

/-- The line integrals of a Borel density along the restrictions of a continuous path `γ` on
`[0, 1]` to two consecutive subintervals `[s, t]` and `[s', t']` (with `t ≤ s'`) add up to at
most the line integral along `γ`. -/
theorem lineIntegral_restrictPath_add_le (hγ : ContinuousOn γ (Icc 0 1)) (hρ : Measurable ρ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hts : t ≤ s') (hst' : s' ≤ t') (ht' : t' ≤ 1) :
    lineIntegral (restrictPath γ s t) ρ + lineIntegral (restrictPath γ s' t') ρ ≤
      lineIntegral γ ρ := by
  have hs' : 0 ≤ s' := hs.trans (hst.trans hts)
  have ht1 : t ≤ 1 := hts.trans (hst'.trans ht')
  by_cases h : arcLength γ 0 1 = ∞
  · rw [lineIntegral_of_arcLength_eq_top h]
    exact le_top
  rcases eq_or_lt_of_le hst with hst | hst
  · rw [← hst, restrictPath_const γ s, lineIntegral_const_path, zero_add]
    exact lineIntegral_restrictPath_le hγ hρ hs' hst' ht'
  rcases eq_or_lt_of_le hst' with hst' | hst'
  · rw [← hst', restrictPath_const γ s', lineIntegral_const_path, add_zero]
    exact lineIntegral_restrictPath_le hγ hρ hs hst.le ht1
  have hdisj : Disjoint (Ioc s t) (Ioc s' t' : Set ℝ) := by
    simp only [Set.disjoint_left, Set.mem_Ioc]
    exact fun _ hx hx' => lt_irrefl _ ((hts.trans_lt hx'.1).trans_le hx.2)
  rw [lineIntegral_restrictPath h hγ hρ hs ht1 hst, lineIntegral_restrictPath h hγ hρ hs' ht' hst',
    ← lintegral_union measurableSet_Ioc hdisj, lineIntegral_of_arcLength_ne_top h]
  refine lintegral_mono_set ?_
  rintro x (hx | hx)
  · exact ⟨hs.trans hx.1.le, hx.2.trans ht1⟩
  · exact ⟨hs'.trans hx.1.le, hx.2.trans ht'⟩

end LineIntegral

end Restrict

end TauCeti
