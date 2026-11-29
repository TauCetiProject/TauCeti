/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.SpecificLimits.Cesaro.Density
public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Dynamics.Ergodic.Factor
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.L2.Star
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.Probability.Ergodic.MeanErgodic

/-!
# Weak mixing of a measure-preserving map

A measure-preserving transformation `T : X → X` on `(X, μ)` is *weakly mixing*
(`TauCeti.WeakMixing T μ`) when its Cartesian square `Prod.map T T` is ergodic for the product
measure `μ.prod μ`.

On a probability space `[IsProbabilityMeasure μ]`, this file establishes the standard five-way
equivalence for a measure-preserving map `T`:

1. `TauCeti.WeakMixing T μ` (`Ergodic (Prod.map T T) (μ.prod μ)`);
2. Cesàro decay of the absolute correlations,
   `N⁻¹ ∑ n < N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B| → 0`
   (`TauCeti.weakMixing_iff_tendsto_cesaro`);
3. Cesàro decay of the squared correlations,
   `N⁻¹ ∑ n < N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2 → 0`
   (`TauCeti.weakMixing_iff_tendsto_cesaro_sq`);
4. convergence `μ.real (A ∩ T^[n] ⁻¹' B) → μ.real A * μ.real B` along a set `J ⊆ ℕ` of natural
   density `1` (`TauCeti.weakMixing_iff_exists_hasNaturalDensity_one_tendsto`);
5. `Ergodic (Prod.map T S) (μ.prod ν)` for every ergodic probability system `(Y, ν, S)`
   (`TauCeti.WeakMixing.ergodic_prodMap_of_ergodic` and
   `TauCeti.weakMixing_iff_forall_ergodic_prodMap`).

It also connects `WeakMixing T μ` to Mathlib's/Tau Ceti's action formulation
`WeakMixingSMul (IterateMulAct T) X μ` (`TauCeti.weakMixing_iff_weakMixingSMul_iterateMulAct`),
proves that weak mixing implies ergodicity (`TauCeti.WeakMixing.ergodic`), that strong mixing
implies weak mixing (`TauCeti.WeakMixing.of_mixingAlong_iterateMulAct` and
`TauCeti.WeakMixing.of_tendsto_measureReal_inter`), that weak mixing passes to positive iterates
(`TauCeti.WeakMixing.iterate`), products (`TauCeti.WeakMixing.prodMap`), and factors
(`TauCeti.IsFactorMap.weakMixing`), and is invariant under measure-preserving measurable
conjugacy (`MeasureTheory.MeasurePreserving.weakMixing_conjugate_iff`).

## Main definitions

* `TauCeti.WeakMixing`: weak mixing of a measure-preserving map `T` on `(X, μ)`.

## Main results

* `TauCeti.WeakMixing.tendsto_cesaro_norm_inner_sq` and
  `TauCeti.WeakMixing.tendsto_cesaro_norm_inner`: `L²` Cesàro decay of centered correlations
  via the mean ergodic theorem on `T × T`.
* `TauCeti.weakMixing_iff_tendsto_cesaro`, `TauCeti.weakMixing_iff_tendsto_cesaro_sq`,
  `TauCeti.weakMixing_iff_exists_hasNaturalDensity_one_tendsto`, and
  `TauCeti.weakMixing_iff_forall_ergodic_prodMap`: the five-way characterization of weak mixing.
* `TauCeti.WeakMixing.ergodic_prodMap_of_ergodic`: the multiplier property across universes.
* `TauCeti.WeakMixing.ergodic`, `TauCeti.WeakMixing.of_tendsto_measureReal_inter`,
  `TauCeti.WeakMixing.iterate`, `TauCeti.WeakMixing.prodMap`, `TauCeti.IsFactorMap.weakMixing`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Theorem 3.2 (p. 91).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace TauCeti

section Basic

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- A map `T : X → X` is *weakly mixing* for a measure `μ` if `T` preserves `μ` and its Cartesian
square `Prod.map T T` is ergodic for `μ.prod μ`. -/
structure WeakMixing (T : X → X) (μ : Measure X) : Prop extends MeasurePreserving T μ μ where
  /-- The Cartesian square `T × T` is ergodic for `μ × μ`. -/
  ergodic_prodMap : Ergodic (Prod.map T T) (μ.prod μ)

/-- Unfolding `TauCeti.WeakMixing`. -/
theorem weakMixing_iff :
    WeakMixing T μ ↔ MeasurePreserving T μ μ ∧ Ergodic (Prod.map T T) (μ.prod μ) :=
  ⟨fun h ↦ ⟨h.toMeasurePreserving, h.ergodic_prodMap⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace WeakMixing

/-- A weakly mixing system on a zero-or-probability measure space is ergodic. -/
theorem ergodic [IsZeroOrProbabilityMeasure μ] (hT : WeakMixing T μ) : Ergodic T μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · exact ⟨hT.toMeasurePreserving, PreErgodic.zero_measure T⟩
  · exact (IsFactorMap.fst T T).ergodic hT.ergodic_prodMap hT.measurable

/-- Any measurable map is weakly mixing for the zero measure. -/
theorem zero_measure (hTm : Measurable T) : WeakMixing T (0 : Measure X) where
  toMeasurePreserving := ⟨hTm, Measure.map_zero T⟩
  ergodic_prodMap := ⟨⟨hTm.prodMap hTm, by simp⟩, by
    simpa only [Measure.prod_zero] using PreErgodic.zero_measure (Prod.map T T)⟩

/-- Any measure-preserving map on a space with at most one point is weakly mixing. -/
theorem of_subsingleton [Subsingleton X] (hT : MeasurePreserving T μ μ) : WeakMixing T μ where
  toMeasurePreserving := hT
  ergodic_prodMap := by
    refine ⟨hT.prod hT, PreErgodic.of_preimage_eq (hT.prod hT).quasiMeasurePreserving
      fun s _ _ ↦ ?_⟩
    rcases Subsingleton.set_cases (p := fun u ↦ u = ∅ ∨ u = univ) (.inl rfl) (.inr rfl) s
      with rfl | rfl
    · exact eventuallyEmptyOrUniv_iff'.mpr (.inl .rfl)
    · exact eventuallyEmptyOrUniv_iff'.mpr (.inr .rfl)

end WeakMixing

/-- **Action vs. map weak mixing.** For a measurable transformation `T` on a zero-or-probability
space, `WeakMixing T μ` agrees with `WeakMixingSMul (IterateMulAct T) X μ`. -/
theorem weakMixing_iff_weakMixingSMul_iterateMulAct [IsZeroOrProbabilityMeasure μ]
    (hTm : Measurable T) :
    WeakMixing T μ ↔ WeakMixingSMul (IterateMulAct T) X μ := by
  have : MeasurableConstSMul (IterateMulAct T) X := ⟨fun n ↦ hTm.iterate n.val⟩
  have hact : ∀ (n : IterateMulAct T) (p : X × X), n • p = (Prod.map T T)^[n.val] p := by
    rintro ⟨n⟩ p
    ext <;> simp [Prod.map_iterate, IterateMulAct.mk_smul]
  constructor
  · intro h
    rw [weakMixingSMul_iff]
    have : SMulInvariantMeasure (IterateMulAct T) (X × X) (μ.prod μ) :=
      ⟨fun n s hs ↦ by
        have hmap : (n • · : X × X → X × X) = (Prod.map T T)^[n.val] := funext (hact n)
        rw [hmap]
        exact (h.ergodic_prodMap.toMeasurePreserving.iterate n.val).measure_preimage
          hs.nullMeasurableSet⟩
    refine ⟨fun {s} hs hinv ↦ ?_⟩
    have h1 := hinv (.mk 1)
    have hmap1 : ((IterateMulAct.mk (f := T) 1 • ·) : X × X → X × X) = Prod.map T T :=
      funext fun p ↦ by simpa using hact (.mk 1) p
    rw [hmap1] at h1
    exact h.ergodic_prodMap.aeconst_set hs.nullMeasurableSet h1
  · intro h
    have hsmul : ErgodicSMul (IterateMulAct T) (X × X) (μ.prod μ) := by
      rwa [weakMixingSMul_iff] at h
    have hmpT : MeasurePreserving T μ μ := by
      rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
      · exact ⟨hTm, Measure.map_zero T⟩
      · have he : ErgodicSMul (IterateMulAct T) X μ :=
          WeakMixingSMul.ergodicSMul (M := IterateMulAct T) (X := X) (μ := μ) h
        exact ((ergodicSMul_iterateMulAct hTm).mp he).toMeasurePreserving
    refine ⟨hmpT, ⟨hmpT.prod hmpT, PreErgodic.of_preimage_eq_of_measurable (hTm.prodMap hTm)
      (hmpT.prod hmpT).quasiMeasurePreserving fun s hs hinv ↦ ?_⟩⟩
    refine ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := IterateMulAct T) hs fun n ↦ ?_
    have hmap : (n • · : X × X → X × X) = (Prod.map T T)^[n.val] := funext (hact n)
    rw [hmap]
    exact (Function.IsFixedPt.preimage_iterate hinv n.val).eventuallyEqSet

/-- **Strong mixing (action form) implies weak mixing.** -/
theorem WeakMixing.of_mixingAlong_iterateMulAct [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (h : MixingAlong (IterateMulAct T) X μ (map IterateMulAct.mk atTop)) :
    WeakMixing T μ := by
  have : MeasurableConstSMul (IterateMulAct T) X := ⟨fun n ↦ hT.measurable.iterate n.val⟩
  have : SMulInvariantMeasure (IterateMulAct T) X μ :=
    ⟨fun ⟨n⟩ _ hs ↦ by
      simpa only [IterateMulAct.mk_smul] using (hT.iterate n).measure_preimage hs.nullMeasurableSet⟩
  exact (weakMixing_iff_weakMixingSMul_iterateMulAct hT.measurable).mpr h.weakMixingSMul

/-- **Strong mixing implies weak mixing.** If `T` preserves a probability measure `μ` and
`μ(A ∩ T^[n] ⁻¹' B) → μ(A) μ(B)` for all measurable `A, B`, then `T` is weakly mixing. -/
theorem WeakMixing.of_tendsto_measureReal_inter [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (h : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) atTop (𝓝 (μ.real A * μ.real B))) :
    WeakMixing T μ :=
  .of_mixingAlong_iterateMulAct hT (mixingAlong_iterateMulAct_iff.mpr h)

end Basic

/-! ### Factors and conjugacy -/

section Factor

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {T : X → X} {S : Y → Y} {π : X → Y}

/-- Weak mixing passes to factors whose target transformation is measurable. -/
theorem IsFactorMap.weakMixing [SFinite μ] (hπ : IsFactorMap π T S μ ν)
    (hT : WeakMixing T μ) (hS : Measurable S) : WeakMixing S ν where
  toMeasurePreserving := hπ.measurePreserving_target hT.toMeasurePreserving hS
  ergodic_prodMap := (hπ.prodMap hπ).ergodic hT.ergodic_prodMap (hS.prodMap hS)

end Factor

end TauCeti

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {T : X → X} {S : Y → Y} {e : X ≃ᵐ Y}

/-- **Weak mixing is invariant under conjugacy.** Along a measure-preserving measurable
equivalence conjugating `T` to `S`, `S` is weakly mixing if and only if `T` is. -/
theorem weakMixing_conjugate_iff [SFinite μ] [SFinite ν] (he : MeasurePreserving e μ ν)
    (hT : Measurable T) (hS : Measurable S) (hconj : ∀ x, e (T x) = S (e x)) :
    WeakMixing S ν ↔ WeakMixing T μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h_symm : IsFactorMap e.symm S T ν μ :=
      IsFactorMap.of_semiconj he.symm fun y ↦ by
        rw [← e.symm_apply_apply (T (e.symm y)), hconj, e.apply_symm_apply]
    exact h_symm.weakMixing h hT
  · exact (IsFactorMap.of_semiconj he hconj).weakMixing h hS

end MeasureTheory.MeasurePreserving

namespace TauCeti

/-! ### `L²` Koopman helpers and the Koopman tensor argument (1 ⇒ 2) -/

section KoopmanHelpers

private theorem compMeasurePreserving_const {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (c : E) :
    Lp.compMeasurePreserving T hT (Lp.const 2 μ c) = Lp.const 2 μ c := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.const 2 μ c) hT,
    hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ c),
    Lp.coeFn_const 2 μ c] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

private theorem compMeasurePreserving_star {Ω 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [RCLike 𝕜] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (f : Lp 𝕜 2 μ) :
    star (Lp.compMeasurePreserving T hT f) = Lp.compMeasurePreserving T hT (star f) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving T hT f),
    Lp.coeFn_compMeasurePreserving f hT,
    Lp.coeFn_compMeasurePreserving (star f) hT,
    hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star f)] with x h₁ h₂ h₃ h₄
  simp only [Pi.star_apply, Function.comp_apply] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄]

private theorem prodMul_compMeasurePreserving {X Y 𝕜 : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [RCLike 𝕜]
    {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    Lp.prodMul (Lp.compMeasurePreserving T hT f) (Lp.compMeasurePreserving S hS g) =
      Lp.compMeasurePreserving (Prod.map T S) (hT.prod hS) (Lp.prodMul f g) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_prodMul (Lp.compMeasurePreserving T hT f)
      (Lp.compMeasurePreserving S hS g),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hT),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hS),
    Lp.coeFn_compMeasurePreserving (Lp.prodMul f g) (hT.prod hS),
    (hT.prod hS).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul f g)]
    with p h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]
  rfl

private theorem inner_birkhoffAverage_compMeasurePreserving {Ω 𝕜 : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [RCLike 𝕜] {Φ : Ω → Ω} (hΦ : MeasurePreserving Φ μ μ)
    (F G : Lp 𝕜 2 μ) (N : ℕ) :
    inner 𝕜 F (birkhoffAverage 𝕜
        (Lp.compMeasurePreservingₗᵢ 𝕜 Φ hΦ).toContinuousLinearMap id N G) =
      (N : 𝕜)⁻¹ * ∑ n ∈ Finset.range N,
        inner 𝕜 F (Lp.compMeasurePreserving (Φ^[n]) (hΦ.iterate n) G) := by
  simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearIsometry.coe_toContinuousLinearMap, Lp.coe_compMeasurePreservingₗᵢ,
    Lp.compMeasurePreserving_iterate]

end KoopmanHelpers

section WeakMixingL2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- **`L²` Cesàro decay of squared centered correlations (1 ⇒ 2, `L²` form).** For a weakly
mixing probability-preserving map `T` and any `f g ∈ L²(μ)`, the Cesàro means of
`‖⟪g, Uⁿ f⟫ - (∫ f) conj (∫ g)‖²` converge to `0`. -/
theorem WeakMixing.tendsto_cesaro_norm_inner_sq (hT : WeakMixing T μ) (f g : Lp ℂ 2 μ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_ℂ -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖ ^ 2) atTop (𝓝 0) := by
  let f₀ : Lp ℂ 2 μ := f - Lp.const 2 μ (∫ x, f x ∂μ)
  have hf₀_int : ∫ x, f₀ x ∂μ = 0 := by
    have h₁ : Integrable (f : X → ℂ) μ := (Lp.memLp f).integrable one_le_two
    have h₂ : Integrable (fun _ : X ↦ ∫ x, f x ∂μ) μ := integrable_const _
    have hae : (f₀ : X → ℂ) =ᵐ[μ] fun x ↦ f x - ∫ y, f y ∂μ := by
      filter_upwards [Lp.coeFn_sub f (Lp.const 2 μ (∫ x, f x ∂μ)),
        Lp.coeFn_const 2 μ (∫ x, f x ∂μ)] with x hsub hconst
      rw [hsub, Pi.sub_apply, hconst]
      rfl
    rw [integral_congr_ae hae, integral_sub h₁ h₂, integral_const, probReal_univ, one_smul,
      sub_self]
  have hcorr : ∀ n : ℕ,
      ⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f₀⟫_ℂ =
        ⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_ℂ -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ) := fun n ↦ by
    rw [map_sub, inner_sub_right, compMeasurePreserving_const, L2.inner_const_right,
      RCLike.inner_apply]
  have hTT := hT.toMeasurePreserving.prod hT.toMeasurePreserving
  have hsq : ∀ n : ℕ,
      ((‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f₀⟫_ℂ‖ ^ 2 :
          ℝ) : ℂ) =
        ⟪Lp.prodMul g (star g),
          Lp.compMeasurePreserving ((Prod.map T T)^[n]) (hTT.iterate n)
            (Lp.prodMul f₀ (star f₀))⟫_ℂ := fun n ↦ by
    let Uₙf₀ := Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f₀
    have hprod : Lp.prodMul Uₙf₀ (star Uₙf₀) =
        Lp.compMeasurePreserving ((Prod.map T T)^[n]) (hTT.iterate n)
          (Lp.prodMul f₀ (star f₀)) := by
      have h₁ := prodMul_compMeasurePreserving (hT.toMeasurePreserving.iterate n)
        (hT.toMeasurePreserving.iterate n) f₀ (star f₀)
      rw [← compMeasurePreserving_star] at h₁
      refine h₁.trans (Lp.ext ?_)
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul f₀ (star f₀))
          ((hT.toMeasurePreserving.iterate n).prod (hT.toMeasurePreserving.iterate n)),
        Lp.coeFn_compMeasurePreserving (Lp.prodMul f₀ (star f₀)) (hTT.iterate n)] with p hp₁ hp₂
      rw [hp₁, hp₂]
      simp only [Function.comp_apply, Prod.map_iterate]
    rw [← hprod, Lp.inner_prodMul, Lp.inner_star_star]
    conv_rhs => rw [← inner_conj_symm Uₙf₀ g, RCLike.mul_conj]
    push_cast
    rfl
  have hMET := TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℂ) (Prod.map T T)
    hTT (Lp.prodMul f₀ (star f₀))
  rw [TauCeti.Probability.metProjection_eq_const_integral (𝕜 := ℂ) hT.ergodic_prodMap] at hMET
  have hint_prod : ∫ p, Lp.prodMul f₀ (star f₀) p ∂(μ.prod μ) = 0 := by
    have hconst_prod : Lp.const 2 (μ.prod μ) (1 : ℂ) =
        Lp.prodMul (Lp.const 2 μ (1 : ℂ)) (Lp.const 2 μ (1 : ℂ)) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_const 2 (μ.prod μ) (1 : ℂ),
        Lp.coeFn_prodMul (Lp.const 2 μ (1 : ℂ)) (Lp.const 2 μ (1 : ℂ)),
        ae_of_ae_fst (β := X) (ν := μ) (Lp.coeFn_const 2 μ (1 : ℂ)),
        ae_of_ae_snd (α := X) (μ := μ) (Lp.coeFn_const 2 μ (1 : ℂ))] with p h₁ h₂ h₃ h₄
      rw [h₁, h₂, h₃, h₄]
      simp
    rw [← L2.inner_const_one, hconst_prod, Lp.inner_prodMul, L2.inner_const_one, hf₀_int, zero_mul]
  rw [hint_prod, map_zero] at hMET
  have hinner_tendsto :=
    ((Continuous.inner continuous_const continuous_id :
        Continuous fun x : Lp ℂ 2 (μ.prod μ) ↦ inner ℂ (Lp.prodMul g (star g)) x).tendsto
      0).comp hMET
  rw [Function.comp_def, inner_zero_right] at hinner_tendsto
  have hcomplex : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      ‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_ℂ -
        (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖ ^ 2 : ℂ)) atTop (𝓝 0) := by
    refine hinner_tendsto.congr fun N ↦ ?_
    rw [inner_birkhoffAverage_compMeasurePreserving hTT (Lp.prodMul g (star g))
      (Lp.prodMul f₀ (star f₀)) N]
    simp_rw [← hsq, ← hcorr]
    push_cast
    rfl
  simpa only [Function.comp_def, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] using
    (Complex.continuous_re.tendsto 0).comp hcomplex

/-- **`L²` Cesàro decay of centered correlations.** For a weakly mixing probability-preserving map
`T` and any `f g ∈ L²(μ)`, the Cesàro means of `‖⟪g, Uⁿ f⟫ - (∫ f) conj (∫ g)‖` tend to `0`. -/
theorem WeakMixing.tendsto_cesaro_norm_inner (hT : WeakMixing T μ) (f g : Lp ℂ 2 μ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_ℂ -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖) atTop (𝓝 0) :=
  tendsto_cesaro_of_tendsto_cesaro_sq (fun _ ↦ norm_nonneg _)
    (hT.tendsto_cesaro_norm_inner_sq f g)

/-- **Weak mixing implies Cesàro decay of set correlations (1 ⇒ 2).** -/
theorem WeakMixing.tendsto_cesaro_abs_sub (hT : WeakMixing T μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|)
      atTop (𝓝 0) := by
  have h := hT.tendsto_cesaro_norm_inner (indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ))
    (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ))
  refine h.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_indicatorConstLp,
    integral_indicatorConstLp, integral_indicatorConstLp]
  simp only [RCLike.inner_apply, map_one, mul_one, Complex.real_smul, Complex.conj_ofReal]
  norm_cast
  rw [Real.norm_eq_abs, mul_comm (μ.real B)]

end WeakMixingL2

/-! ### Multiplier property and characterizations -/

section Multiplier

private theorem eq_top_of_closed_submodule_prod {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {V : Submodule ℝ (Lp ℝ 2 (μ.prod ν))} (hVc : IsClosed (V : Set (Lp ℝ 2 (μ.prod ν))))
    (hV : ∀ (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B),
      indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ) ∈ V) :
    V = ⊤ := by
  have : CompleteSpace V := hVc.completeSpace_coe
  rw [eq_top_iff]
  intro x _
  have horth : x - V.starProjection x = 0 :=
    Lp.eq_zero_of_forall_inner_indicatorConstLp_prod _ fun A B hA hB ↦
      (Submodule.mem_orthogonal _ _).mp (V.sub_starProjection_mem_orthogonal x) _ (hV A B hA hB)
  rw [sub_eq_zero.mp horth]
  exact Submodule.starProjection_apply_mem _ _

private theorem ergodic_prodMap_of_tendsto_cesaro {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ)
    (hT_ces : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|)
        atTop (𝓝 0))
    (hS : Ergodic S ν) : Ergodic (Prod.map T S) (μ.prod ν) := by
  let hTS := hT.prod hS.toMeasurePreserving
  let rectL2 {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      Lp ℝ 2 (μ.prod ν) :=
    indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ)
  have hrect_proj : ∀ {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B),
      TauCeti.Probability.metProjection (𝕜 := ℝ) (Prod.map T S) hTS (rectL2 hA hB) =
        Lp.const 2 (μ.prod ν) (μ.real A * ν.real B) := by
    intro A B hA hB
    rw [← sub_eq_zero]
    refine Lp.eq_zero_of_forall_inner_indicatorConstLp_prod _ fun C D hC hD ↦ ?_
    have hleft : Tendsto (fun N : ℕ ↦ inner ℝ (rectL2 hC hD)
        (birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap
          id N (rectL2 hA hB)))
        atTop
        (𝓝 (inner ℝ (rectL2 hC hD)
          (TauCeti.Probability.metProjection (𝕜 := ℝ) (Prod.map T S) hTS (rectL2 hA hB)))) :=
      ((continuous_const.inner continuous_id).tendsto _).comp
        (TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) (Prod.map T S) hTS _)
    have hcorr_eq : ∀ n : ℕ,
        inner ℝ (rectL2 hC hD)
          (Lp.compMeasurePreserving ((Prod.map T S)^[n]) (hTS.iterate n) (rectL2 hA hB)) =
          μ.real (C ∩ T^[n] ⁻¹' A) * ν.real (D ∩ S^[n] ⁻¹' B) := fun n ↦ by
      have hAn := hA.preimage (hT.measurable.iterate n)
      have hBn := hB.preimage (hS.measurable.iterate n)
      rw [Lp.indicatorConstLp_compMeasurePreserving,
        show indicatorConstLp 2 ((hA.prod hB).preimage (hTS.iterate n).measurable)
            (measure_ne_top _ _) (1 : ℝ) =
          indicatorConstLp 2 (hAn.prod hBn) (measure_ne_top _ _) (1 : ℝ) by
            congr 1
            rw [Prod.map_iterate]
            rfl,
        L2.inner_indicatorConstLp_indicatorConstLp, prod_inter_prod, measureReal_prod_prod]
      simp
    have hS_lim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ν.real (D ∩ S^[n] ⁻¹' B)) atTop (𝓝 (ν.real D * ν.real B)) := by
      have hS_birk :=
        ((Continuous.inner continuous_const continuous_id :
            Continuous fun f : Lp ℝ 2 ν ↦
              inner ℝ (indicatorConstLp 2 hD (measure_ne_top ν D) (1 : ℝ)) f).tendsto _).comp
          (TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) S
            hS.toMeasurePreserving (indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℝ)))
      rw [TauCeti.Probability.metProjection_eq_const_integral (𝕜 := ℝ) hS,
        integral_indicatorConstLp, smul_eq_mul, mul_one,
        L2.inner_const_right, integral_indicatorConstLp, smul_eq_mul, mul_one,
        RCLike.inner_apply, conj_trivial] at hS_birk
      rw [mul_comm] at hS_birk
      refine hS_birk.congr fun N ↦ ?_
      rw [Function.comp_apply, inner_birkhoffAverage_compMeasurePreserving hS.toMeasurePreserving]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_indicatorConstLp]
      simp
    have hmul := tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub (C := 1)
      (fun n ↦ by
        rw [abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
      (hT_ces hC hA) hS_lim
    have hright : Tendsto (fun N : ℕ ↦ inner ℝ (rectL2 hC hD)
        (birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap
          id N (rectL2 hA hB)))
        atTop (𝓝 ((μ.real C * μ.real A) * (ν.real D * ν.real B))) := by
      refine hmul.congr fun N ↦ ?_
      rw [inner_birkhoffAverage_compMeasurePreserving hTS (rectL2 hC hD) (rectL2 hA hB) N]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ (hcorr_eq n).symm
    have heq := tendsto_nhds_unique hleft hright
    rw [inner_sub_right, heq, L2.inner_const_right, integral_indicatorConstLp, smul_eq_mul,
      mul_one, measureReal_prod_prod, RCLike.inner_apply, conj_trivial, sub_eq_zero]
    ring
  refine Ergodic.of_preimage_eq hTS fun s hs hsinv ↦ ?_
  let F : Lp ℝ 2 (μ.prod ν) := indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ)
  have hUF : ∀ n : ℕ,
      Lp.compMeasurePreserving ((Prod.map T S)^[n]) (hTS.iterate n) F = F := fun n ↦ by
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    congr 1
    exact Function.IsFixedPt.preimage_iterate hsinv n
  have hF_const : F = Lp.const 2 (μ.prod ν) ((μ.prod ν).real s) := by
    rw [← sub_eq_zero]
    refine Lp.eq_zero_of_forall_inner_indicatorConstLp_prod _ fun A B hA hB ↦ ?_
    have hconst_birk : ∀ N : ℕ, 0 < N →
        inner ℝ (birkhoffAverage ℝ
            (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap id N
            (rectL2 hA hB)) F =
          inner ℝ (rectL2 hA hB) F := fun N hN ↦ by
      simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_left, sum_inner, conj_trivial]
      have hterm : ∀ n ∈ Finset.range N,
          inner ℝ (((Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap^[n])
            (rectL2 hA hB)) F = inner ℝ (rectL2 hA hB) F := fun n _ ↦ by
        rw [LinearIsometry.coe_toContinuousLinearMap, Lp.coe_compMeasurePreservingₗᵢ,
          Lp.compMeasurePreserving_iterate]
        calc
          inner ℝ (Lp.compMeasurePreserving ((Prod.map T S)^[n]) (hTS.iterate n) (rectL2 hA hB)) F
              = inner ℝ (Lp.compMeasurePreserving ((Prod.map T S)^[n]) (hTS.iterate n)
                  (rectL2 hA hB))
                  (Lp.compMeasurePreserving ((Prod.map T S)^[n]) (hTS.iterate n) F) := by
                    rw [hUF n]
          _ = inner ℝ (rectL2 hA hB) F :=
                Lp.inner_compMeasurePreserving (hTS.iterate n) (rectL2 hA hB) F
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
    have hlim_birk : Tendsto (fun N : ℕ ↦ inner ℝ (birkhoffAverage ℝ
          (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap id N
          (rectL2 hA hB)) F)
        atTop (𝓝 (inner ℝ (Lp.const 2 (μ.prod ν) (μ.real A * ν.real B)) F)) := by
      rw [← hrect_proj hA hB]
      exact ((continuous_id.inner continuous_const).tendsto _).comp
        (TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) (Prod.map T S) hTS _)
    have hlim_const : Tendsto (fun N : ℕ ↦ inner ℝ (birkhoffAverage ℝ
          (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap id N
          (rectL2 hA hB)) F)
        atTop (𝓝 (inner ℝ (rectL2 hA hB) F)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hconst_birk N hN).symm⟩)
    have hinner := tendsto_nhds_unique hlim_const hlim_birk
    rw [inner_sub_right, hinner, L2.inner_const_left, L2.inner_const_right,
      integral_indicatorConstLp, integral_indicatorConstLp, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one, RCLike.inner_apply, RCLike.inner_apply, measureReal_prod_prod]
    simp only [conj_trivial]
    ring
  have hnorm_sq : (μ.prod ν).real s = (μ.prod ν).real s * (μ.prod ν).real s := by
    have hself : inner ℝ F F = inner ℝ F (Lp.const 2 (μ.prod ν) ((μ.prod ν).real s)) := by
      conv_rhs => rw [← hF_const]
    rw [L2.inner_const_right, integral_indicatorConstLp, smul_eq_mul, mul_one,
      L2.inner_indicatorConstLp_indicatorConstLp, inter_self] at hself
    simpa [RCLike.inner_apply, pow_two] using hself
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hs]
  rcases eq_zero_or_one_of_sq_eq_self (by simpa only [pow_two] using hnorm_sq.symm) with h0 | h1
  · exact .inl ((measureReal_eq_zero_iff).1 h0)
  · rw [measureReal_def] at h1
    exact .inr ((ENNReal.toReal_eq_one_iff _).1 h1)

/-- **The multiplier property of weak mixing (1 ⇒ 5).** If `T` is weakly mixing on `(X, μ)` and
`S` is ergodic on a probability space `(Y, ν)`, then `Prod.map T S` is ergodic for `μ.prod ν`. -/
theorem WeakMixing.ergodic_prodMap_of_ergodic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : WeakMixing T μ) {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y → Y} (hS : Ergodic S ν) :
    Ergodic (Prod.map T S) (μ.prod ν) :=
  ergodic_prodMap_of_tendsto_cesaro hT.toMeasurePreserving
    (fun _ _ hA hB ↦ hT.tendsto_cesaro_abs_sub hA hB) hS

end Multiplier

private theorem ergodic_of_tendsto_cesaro {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    (h : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|)
        atTop (𝓝 0)) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT fun s hs hsinv ↦ ?_
  have hconst : ∀ n : ℕ, |μ.real (s ∩ T^[n] ⁻¹' s) - μ.real s * μ.real s| =
      |μ.real s - μ.real s * μ.real s| := fun n ↦ by
    rw [Function.IsFixedPt.preimage_iterate hsinv n, inter_self]
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ _n ∈ Finset.range N, |μ.real s - μ.real s * μ.real s|) atTop (𝓝 0) := by
    simpa only [hconst] using h hs hs
  have havg : Tendsto (fun _ : ℕ ↦ |μ.real s - μ.real s * μ.real s|) atTop (𝓝 0) := by
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN0,
      one_mul]
  have hsq : μ.real s * μ.real s = μ.real s :=
    (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds havg))).symm
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hs]
  rcases eq_zero_or_one_of_sq_eq_self (by simpa only [pow_two] using hsq) with h0 | h1
  · exact .inl ((measureReal_eq_zero_iff).1 h0)
  · rw [measureReal_def] at h1
    exact .inr ((ENNReal.toReal_eq_one_iff _).1 h1)

/-! ### Five-way equivalence and closure properties -/

section Equivalences

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- **Cesàro characterization of weak mixing (1 ⇔ 2).** A probability-preserving map `T` is weakly
mixing if and only if for all measurable sets `A, B`, the Cesàro means of
`|μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|` tend to `0`. -/
theorem weakMixing_iff_tendsto_cesaro (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|)
        atTop (𝓝 0) :=
  ⟨fun h _ _ hA hB ↦ h.tendsto_cesaro_abs_sub hA hB,
    fun h ↦ ⟨hT, ergodic_prodMap_of_tendsto_cesaro hT h (ergodic_of_tendsto_cesaro hT h)⟩⟩

/-- **Squared Cesàro characterization of weak mixing (1 ⇔ 3).** A probability-preserving map `T`
is weakly mixing if and only if for all measurable sets `A, B`, the Cesàro means of
`(μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2` tend to `0`. -/
theorem weakMixing_iff_tendsto_cesaro_sq (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2)
        atTop (𝓝 0) := by
  refine (weakMixing_iff_tendsto_cesaro hT).trans ?_
  have hiff : ∀ (A B : Set X),
      (Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0)) ↔
        (Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2)
          atTop (𝓝 0)) := fun A B ↦ by
    have hle : ∀ n : ℕ, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B| ≤ 1 := fun n ↦ by
      have h1 : 0 ≤ μ.real (A ∩ T^[n] ⁻¹' B) := measureReal_nonneg
      have h2 : μ.real (A ∩ T^[n] ⁻¹' B) ≤ 1 := measureReal_le_one
      have hA0 : 0 ≤ μ.real A := measureReal_nonneg
      have hA1 : μ.real A ≤ 1 := measureReal_le_one
      have hB0 : 0 ≤ μ.real B := measureReal_nonneg
      have hB1 : μ.real B ≤ 1 := measureReal_le_one
      have hprod1 : μ.real A * μ.real B ≤ 1 := by nlinarith
      have hprod0 : 0 ≤ μ.real A * μ.real B := mul_nonneg hA0 hB0
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [sq_abs] using tendsto_cesaro_iff_tendsto_cesaro_sq (fun _ ↦ abs_nonneg _) hle
  exact ⟨fun h _ _ hA hB ↦ (hiff _ _).mp (h hA hB), fun h _ _ hA hB ↦ (hiff _ _).mpr (h hA hB)⟩

/-- **Natural-density characterization of weak mixing (1 ⇔ 4).** A probability-preserving map
`T` is weakly mixing if and only if for every pair of measurable sets `A, B`, there exists a set
`J ⊆ ℕ` of natural density `1` along which `μ.real (A ∩ T^[n] ⁻¹' B) → μ.real A * μ.real B`. -/
theorem weakMixing_iff_exists_hasNaturalDensity_one_tendsto (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      ∃ J : Set ℕ, HasNaturalDensity J 1 ∧
        Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) (atTop ⊓ 𝓟 J)
          (𝓝 (μ.real A * μ.real B)) := by
  refine (weakMixing_iff_tendsto_cesaro hT).trans ?_
  have hiff : ∀ (A B : Set X),
      (Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0)) ↔
        (∃ J : Set ℕ, HasNaturalDensity J 1 ∧
          Tendsto (fun n : ℕ ↦ μ.real (A ∩ T^[n] ⁻¹' B)) (atTop ⊓ 𝓟 J)
            (𝓝 (μ.real A * μ.real B))) := fun A B ↦
    tendsto_cesaro_abs_sub_iff_exists_hasNaturalDensity_one (C := 1) fun _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  exact ⟨fun h _ _ hA hB ↦ (hiff _ _).mp (h hA hB), fun h _ _ hA hB ↦ (hiff _ _).mpr (h hA hB)⟩

/-- **Powers of a weakly mixing map.** Every positive iterate of a weakly mixing
probability-preserving map is weakly mixing. -/
theorem WeakMixing.iterate (hT : WeakMixing T μ) {k : ℕ} (hk : 0 < k) : WeakMixing (T^[k]) μ := by
  refine (weakMixing_iff_tendsto_cesaro (hT.toMeasurePreserving.iterate k)).mpr
    fun A B hA hB ↦ ?_
  simpa only [← Function.iterate_mul] using
    tendsto_cesaro_mul_nat_of_nonneg (fun _ ↦ abs_nonneg _)
      (hT.tendsto_cesaro_abs_sub hA hB) hk

end Equivalences

/-- **Multiplier characterization of weak mixing (1 ⇔ 5).** On a probability space, a measurable
map `T : X → X` (with `X : Type u`) is weakly mixing if and only if `Prod.map T S` is ergodic on
`(X × Y, μ.prod ν)` for every ergodic system `S` on every probability space `(Y, ν)` in the same
universe `u`. See `TauCeti.WeakMixing.ergodic_prodMap_of_ergodic` for the forward implication across
arbitrary universes. -/
theorem weakMixing_iff_forall_ergodic_prodMap {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hTm : Measurable T) :
    WeakMixing T μ ↔
      ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y → Y),
        Ergodic S ν → Ergodic (Prod.map T S) (μ.prod ν) := by
  refine ⟨fun hT _ _ _ _ _ hS ↦ hT.ergodic_prodMap_of_ergodic hS, fun h ↦ ?_⟩
  have hunit : Ergodic (id : PUnit.{u + 1} → PUnit.{u + 1}) (Measure.dirac PUnit.unit) := by
    refine ⟨MeasurePreserving.id _,
      PreErgodic.of_preimage_eq (MeasurePreserving.id _).quasiMeasurePreserving fun s _ _ ↦ ?_⟩
    rcases Subsingleton.set_cases (p := fun u ↦ u = ∅ ∨ u = univ) (.inl rfl) (.inr rfl) s
      with rfl | rfl
    · exact eventuallyEmptyOrUniv_iff'.mpr (.inl .rfl)
    · exact eventuallyEmptyOrUniv_iff'.mpr (.inr .rfl)
  have hT_erg : Ergodic T μ :=
    (IsFactorMap.fst T (id : PUnit.{u + 1} → PUnit.{u + 1})).ergodic
      (h PUnit.{u + 1} (Measure.dirac PUnit.unit) id hunit) hTm
  exact ⟨hT_erg.toMeasurePreserving, h X μ T hT_erg⟩

section ProdMap

private theorem abs_sub_mul_le_add_abs_sub {a b c d : ℝ} (hc : |c| ≤ 1) (hb : |b| ≤ 1) :
    |c * d - a * b| ≤ |c - a| + |d - b| := by
  have heq : c * d - a * b = (d - b) * c + b * (c - a) := by ring
  rw [heq]
  calc
    |(d - b) * c + b * (c - a)|
        ≤ |(d - b) * c| + |b * (c - a)| := abs_add_le _ _
    _ = |d - b| * |c| + |b| * |c - a| := by rw [abs_mul, abs_mul]
    _ ≤ |d - b| * 1 + 1 * |c - a| := by gcongr
    _ = |c - a| + |d - b| := by ring

/-- **Product of weakly mixing systems.** The product of two weakly mixing probability-preserving
systems is weakly mixing. -/
theorem WeakMixing.prodMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {S : Y → Y} (hT : WeakMixing T μ) (hS : WeakMixing S ν) :
    WeakMixing (Prod.map T S) (μ.prod ν) := by
  let ρ := μ.prod ν
  let Φ := Prod.map T S
  let hΦ : MeasurePreserving Φ ρ ρ := hT.toMeasurePreserving.prod hS.toMeasurePreserving
  let corr (f g : Lp ℝ 2 ρ) (n : ℕ) : ℝ :=
    inner ℝ g (Lp.compMeasurePreserving (Φ^[n]) (hΦ.iterate n) f) -
      (∫ p, f p ∂ρ) * ∫ p, g p ∂ρ
  have corr_add_left (f₁ f₂ g : Lp ℝ 2 ρ) (n : ℕ) :
      corr (f₁ + f₂) g n = corr f₁ g n + corr f₂ g n := by
    simp only [corr, map_add, inner_add_right]
    have hsum : ((f₁ + f₂ : Lp ℝ 2 ρ) : X × Y → ℝ) =ᵐ[ρ] fun p ↦ f₁ p + f₂ p := by
      filter_upwards [Lp.coeFn_add f₁ f₂] with p hp
      rw [hp, Pi.add_apply]
    rw [integral_congr_ae hsum,
      integral_add ((Lp.memLp f₁).integrable one_le_two) ((Lp.memLp f₂).integrable one_le_two)]
    ring
  have corr_smul_left (c : ℝ) (f g : Lp ℝ 2 ρ) (n : ℕ) :
      corr (c • f) g n = c * corr f g n := by
    simp only [corr]
    rw [← Lp.coe_compMeasurePreservingₗᵢ ℝ, map_smul, Lp.coe_compMeasurePreservingₗᵢ,
      inner_smul_right]
    have hsm : ((c • f : Lp ℝ 2 ρ) : X × Y → ℝ) =ᵐ[ρ] fun p ↦ c * f p := by
      filter_upwards [Lp.coeFn_smul c f] with p hp
      rw [hp, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae hsm, integral_const_mul]
    ring
  have corr_add_right (f g₁ g₂ : Lp ℝ 2 ρ) (n : ℕ) :
      corr f (g₁ + g₂) n = corr f g₁ n + corr f g₂ n := by
    simp only [corr, inner_add_left]
    have hsum : ((g₁ + g₂ : Lp ℝ 2 ρ) : X × Y → ℝ) =ᵐ[ρ] fun p ↦ g₁ p + g₂ p := by
      filter_upwards [Lp.coeFn_add g₁ g₂] with p hp
      rw [hp, Pi.add_apply]
    rw [integral_congr_ae hsum,
      integral_add ((Lp.memLp g₁).integrable one_le_two) ((Lp.memLp g₂).integrable one_le_two)]
    ring
  have corr_smul_right (c : ℝ) (f g : Lp ℝ 2 ρ) (n : ℕ) :
      corr f (c • g) n = c * corr f g n := by
    simp only [corr, inner_smul_left, starRingEnd_apply, star_trivial]
    have hsm : ((c • g : Lp ℝ 2 ρ) : X × Y → ℝ) =ᵐ[ρ] fun p ↦ c * g p := by
      filter_upwards [Lp.coeFn_smul c g] with p hp
      rw [hp, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae hsm, integral_const_mul]
    ring
  have norm_integral_le (u : Lp ℝ 2 ρ) : |∫ p, u p ∂ρ| ≤ ‖u‖ := by
    have h1 : ‖Lp.const 2 ρ (1 : ℝ)‖ = 1 := by
      have hsq : ‖Lp.const 2 ρ (1 : ℝ)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_const_one,
          integral_congr_ae (Lp.coeFn_const 2 ρ (1 : ℝ))]
        simp only [Function.const_apply]
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
      nlinarith [norm_nonneg (Lp.const 2 ρ (1 : ℝ))]
    calc
      |∫ p, u p ∂ρ| = |inner ℝ (Lp.const 2 ρ (1 : ℝ)) u| := by rw [L2.inner_const_one]
      _ ≤ ‖Lp.const 2 ρ (1 : ℝ)‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ = ‖u‖ := by rw [h1, one_mul]
  have abs_corr_le (f g : Lp ℝ 2 ρ) (n : ℕ) : |corr f g n| ≤ 2 * ‖f‖ * ‖g‖ := by
    have hU : ‖Lp.compMeasurePreserving (Φ^[n]) (hΦ.iterate n) f‖ = ‖f‖ := by
      rw [← Lp.compMeasurePreservingₗᵢ_apply ℝ]
      exact (Lp.compMeasurePreservingₗᵢ ℝ (Φ^[n]) (hΦ.iterate n)).norm_map f
    calc
      |corr f g n|
          ≤ |inner ℝ g (Lp.compMeasurePreserving (Φ^[n]) (hΦ.iterate n) f)| +
              |(∫ p, f p ∂ρ) * ∫ p, g p ∂ρ| := abs_sub _ _
      _ ≤ ‖g‖ * ‖Lp.compMeasurePreserving (Φ^[n]) (hΦ.iterate n) f‖ +
            |∫ p, f p ∂ρ| * |∫ p, g p ∂ρ| := by
            gcongr
            · exact abs_real_inner_le_norm _ _
            · rw [abs_mul]
      _ ≤ ‖g‖ * ‖f‖ + ‖f‖ * ‖g‖ := by
            rw [hU]
            gcongr
            · exact norm_integral_le f
            · exact norm_integral_le g
      _ = 2 * ‖f‖ * ‖g‖ := by ring
  let CesaroZero (f g : Lp ℝ 2 ρ) : Prop :=
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g n|) atTop (𝓝 0)
  have hCes_add_left : ∀ {f₁ f₂ g : Lp ℝ 2 ρ},
      CesaroZero f₁ g → CesaroZero f₂ g → CesaroZero (f₁ + f₂) g := by
    intro f₁ f₂ g h₁ h₂
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
      (by simpa only [add_zero] using h₁.add h₂)
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr (f₁ + f₂) g n|
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (|corr f₁ g n| + |corr f₂ g n|) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
            rw [corr_add_left]
            exact abs_add_le _ _
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f₁ g n| +
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f₂ g n| := by
            rw [Finset.sum_add_distrib, mul_add]
  have hCes_smul_left : ∀ (c : ℝ) {f g : Lp ℝ 2 ρ}, CesaroZero f g → CesaroZero (c • f) g := by
    intro c f g h
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
      (by simpa only [mul_zero] using h.const_mul |c|)
    simp only [corr_smul_left, abs_mul, ← Finset.mul_sum]
    rw [mul_left_comm]
  have hCes_add_right : ∀ {f g₁ g₂ : Lp ℝ 2 ρ},
      CesaroZero f g₁ → CesaroZero f g₂ → CesaroZero f (g₁ + g₂) := by
    intro f g₁ g₂ h₁ h₂
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
      (by simpa only [add_zero] using h₁.add h₂)
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f (g₁ + g₂) n|
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (|corr f g₁ n| + |corr f g₂ n|) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
            rw [corr_add_right]
            exact abs_add_le _ _
      _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g₁ n| +
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g₂ n| := by
            rw [Finset.sum_add_distrib, mul_add]
  have hCes_smul_right : ∀ (c : ℝ) {f g : Lp ℝ 2 ρ}, CesaroZero f g → CesaroZero f (c • g) := by
    intro c f g h
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
      (by simpa only [mul_zero] using h.const_mul |c|)
    simp only [corr_smul_right, abs_mul, ← Finset.mul_sum]
    rw [mul_left_comm]
  have hClosed_left (g : Lp ℝ 2 ρ) : IsClosed {f : Lp ℝ 2 ρ | CesaroZero f g} := by
    rw [← closure_subset_iff_isClosed]
    intro f hf
    change CesaroZero f g
    dsimp only [CesaroZero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := ε / (2 * (2 * ‖g‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨f₀, hf₀_mem, hf₀_dist⟩ := Metric.mem_closure_iff.mp hf δ hδ
    change CesaroZero f₀ g at hf₀_mem
    dsimp only [CesaroZero] at hf₀_mem
    rw [Metric.tendsto_atTop] at hf₀_mem
    obtain ⟨N₀, hN₀⟩ := hf₀_mem (ε / 2) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN₀' := hN₀ N (le_of_max_le_left hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₀'
    have hdiff : 2 * ‖f - f₀‖ * ‖g‖ < ε / 2 := by
      have h1 : ‖f - f₀‖ < δ := by rwa [dist_eq_norm] at hf₀_dist
      calc
        2 * ‖f - f₀‖ * ‖g‖ ≤ ‖f - f₀‖ * (2 * ‖g‖ + 1) := by
          have : 0 ≤ ‖f - f₀‖ := norm_nonneg _
          nlinarith [norm_nonneg g]
        _ < δ * (2 * ‖g‖ + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε / 2 := by
          dsimp [δ]
          have hden : 2 * ‖g‖ + 1 ≠ 0 := by positivity
          field_simp [hden]
    have hbound : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g n| ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f₀ g n| + 2 * ‖f - f₀‖ * ‖g‖ := by
      have hsplit : ∀ n, |corr f g n| ≤ |corr f₀ g n| + 2 * ‖f - f₀‖ * ‖g‖ := fun n ↦ by
        have hsum : corr f g n = corr f₀ g n + corr (f - f₀) g n := by
          rw [← corr_add_left, add_sub_cancel]
        rw [hsum]
        exact (abs_add_le _ _).trans (add_le_add_right (abs_corr_le (f - f₀) g n) _)
      calc
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g n|
            ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (|corr f₀ g n| + 2 * ‖f - f₀‖ * ‖g‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hsplit n)
                (inv_nonneg.mpr hNpos.le)
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f₀ g n| +
              (N : ℝ)⁻¹ * ((N : ℝ) * (2 * ‖f - f₀‖ * ‖g‖)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_add]
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f₀ g n| + 2 * ‖f - f₀‖ * ‖g‖ := by
              rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have hClosed_right (f : Lp ℝ 2 ρ) : IsClosed {g : Lp ℝ 2 ρ | CesaroZero f g} := by
    rw [← closure_subset_iff_isClosed]
    intro g hg
    change CesaroZero f g
    dsimp only [CesaroZero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := ε / (2 * (2 * ‖f‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ := Metric.mem_closure_iff.mp hg δ hδ
    change CesaroZero f g₀ at hg₀_mem
    dsimp only [CesaroZero] at hg₀_mem
    rw [Metric.tendsto_atTop] at hg₀_mem
    obtain ⟨N₀, hN₀⟩ := hg₀_mem (ε / 2) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN₀' := hN₀ N (le_of_max_le_left hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₀'
    have hdiff : 2 * ‖f‖ * ‖g - g₀‖ < ε / 2 := by
      have h1 : ‖g - g₀‖ < δ := by rwa [dist_eq_norm] at hg₀_dist
      calc
        2 * ‖f‖ * ‖g - g₀‖ ≤ ‖g - g₀‖ * (2 * ‖f‖ + 1) := by
          have : 0 ≤ ‖g - g₀‖ := norm_nonneg _
          nlinarith [norm_nonneg f]
        _ < δ * (2 * ‖f‖ + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε / 2 := by
          dsimp [δ]
          have hden : 2 * ‖f‖ + 1 ≠ 0 := by positivity
          field_simp [hden]
    have hbound : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g n| ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g₀ n| + 2 * ‖f‖ * ‖g - g₀‖ := by
      have hsplit : ∀ n, |corr f g n| ≤ |corr f g₀ n| + 2 * ‖f‖ * ‖g - g₀‖ := fun n ↦ by
        have hsum : corr f g n = corr f g₀ n + corr f (g - g₀) n := by
          rw [← corr_add_right, add_sub_cancel]
        rw [hsum]
        exact (abs_add_le _ _).trans (add_le_add_right (abs_corr_le f (g - g₀) n) _)
      calc
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g n|
            ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (|corr f g₀ n| + 2 * ‖f‖ * ‖g - g₀‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hsplit n)
                (inv_nonneg.mpr hNpos.le)
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g₀ n| +
              (N : ℝ)⁻¹ * ((N : ℝ) * (2 * ‖f‖ * ‖g - g₀‖)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_add]
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |corr f g₀ n| + 2 * ‖f‖ * ‖g - g₀‖ := by
              rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have hRect : ∀ {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
      (hA₁ : MeasurableSet A₁) (hB₁ : MeasurableSet B₁)
      (hA₂ : MeasurableSet A₂) (hB₂ : MeasurableSet B₂),
      CesaroZero (indicatorConstLp 2 (hA₁.prod hB₁) (measure_ne_top _ _) (1 : ℝ))
        (indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top _ _) (1 : ℝ)) := by
    intro A₁ A₂ B₁ B₂ hA₁ hB₁ hA₂ hB₂
    have hlim := (hT.tendsto_cesaro_abs_sub hA₂ hA₁).add (hS.tendsto_cesaro_abs_sub hB₂ hB₁)
    rw [add_zero] at hlim
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_) hlim
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hAn := hA₁.preimage (hT.measurable.iterate n)
    have hBn := hB₁.preimage (hS.measurable.iterate n)
    have hcorr_n : corr (indicatorConstLp 2 (hA₁.prod hB₁) (measure_ne_top _ _) (1 : ℝ))
        (indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top _ _) (1 : ℝ)) n =
        μ.real (A₂ ∩ T^[n] ⁻¹' A₁) * ν.real (B₂ ∩ S^[n] ⁻¹' B₁) -
          (μ.real A₂ * μ.real A₁) * (ν.real B₂ * ν.real B₁) := by
      simp only [corr]
      rw [Lp.indicatorConstLp_compMeasurePreserving,
        show indicatorConstLp 2 ((hA₁.prod hB₁).preimage (hΦ.iterate n).measurable)
            (measure_ne_top _ _) (1 : ℝ) =
          indicatorConstLp 2 (hAn.prod hBn) (measure_ne_top _ _) (1 : ℝ) by
            congr 1
            dsimp [Φ]
            rw [Prod.map_iterate]
            rfl,
        L2.inner_indicatorConstLp_indicatorConstLp, integral_indicatorConstLp,
        integral_indicatorConstLp, prod_inter_prod, measureReal_prod_prod,
        measureReal_prod_prod, measureReal_prod_prod, RCLike.inner_apply, conj_trivial]
      simp only [smul_eq_mul, mul_one]
      ring
    rw [hcorr_n]
    refine abs_sub_mul_le_add_abs_sub
      (by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      (by
        rw [abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
        have hle1 : ν.real B₂ * ν.real B₁ ≤ 1 :=
          (mul_le_mul measureReal_le_one measureReal_le_one measureReal_nonneg zero_le_one).trans_eq
            (one_mul 1)
        exact hle1)
  have hCes_rect_right : ∀ {A₂ : Set X} {B₂ : Set Y}
      (hA₂ : MeasurableSet A₂) (hB₂ : MeasurableSet B₂) (f : Lp ℝ 2 ρ),
      CesaroZero f (indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top _ _) (1 : ℝ)) := by
    intro A₂ B₂ hA₂ hB₂ f
    let g₀ : Lp ℝ 2 ρ := indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top ρ _) (1 : ℝ)
    let V : Submodule ℝ (Lp ℝ 2 ρ) :=
      { carrier := {f | CesaroZero f g₀}
        zero_mem' := by simp [CesaroZero, corr]
        add_mem' := hCes_add_left
        smul_mem' := fun c _ hf ↦ hCes_smul_left c hf }
    have hV : V = ⊤ := eq_top_of_closed_submodule_prod (hClosed_left g₀)
      fun A₁ B₁ hA₁ hB₁ ↦ hRect hA₁ hB₁ hA₂ hB₂
    change f ∈ V
    rw [hV]
    exact Submodule.mem_top
  have hCes_all : ∀ (f g : Lp ℝ 2 ρ), CesaroZero f g := by
    intro f g
    let V : Submodule ℝ (Lp ℝ 2 ρ) :=
      { carrier := {g | CesaroZero f g}
        zero_mem' := by simp [CesaroZero, corr]
        add_mem' := hCes_add_right
        smul_mem' := fun c _ hg ↦ hCes_smul_right c hg }
    have hV : V = ⊤ := eq_top_of_closed_submodule_prod (hClosed_right f)
      fun A₂ B₂ hA₂ hB₂ ↦ hCes_rect_right hA₂ hB₂ f
    change g ∈ V
    rw [hV]
    exact Submodule.mem_top
  refine (weakMixing_iff_tendsto_cesaro hΦ).mpr fun E₁ E₂ hE₁ hE₂ ↦ ?_
  have h := hCes_all (indicatorConstLp 2 hE₂ (measure_ne_top ρ E₂) (1 : ℝ))
    (indicatorConstLp 2 hE₁ (measure_ne_top ρ E₁) (1 : ℝ))
  refine h.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [corr]
  rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_indicatorConstLp,
    integral_indicatorConstLp, integral_indicatorConstLp, RCLike.inner_apply, conj_trivial]
  simp only [smul_eq_mul, mul_one]
  rw [mul_comm (ρ.real E₂)]

end ProdMap

end TauCeti
