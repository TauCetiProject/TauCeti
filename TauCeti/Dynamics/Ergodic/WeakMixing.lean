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
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Star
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
5. `Ergodic (Prod.map T S) (μ.prod ν)` for every ergodic probability system `(Y, ν, S)` with `Y`
   in the same universe as `X` (`TauCeti.weakMixing_iff_forall_ergodic_prodMap`); the forward
   implication holds across arbitrary universes (`TauCeti.WeakMixing.ergodic_prodMap_of_ergodic`).

It also connects `WeakMixing T μ` to Tau Ceti's action formulation
`TauCeti.WeakMixingSMul (IterateMulAct T) X μ`
(`TauCeti.weakMixing_iff_weakMixingSMul_iterateMulAct`), proves that weak mixing implies
ergodicity (`TauCeti.WeakMixing.ergodic`), that strong mixing implies weak mixing
(`TauCeti.WeakMixing.of_mixingAlong_iterateMulAct` and
`TauCeti.WeakMixing.of_tendsto_measureReal_inter`), that weak mixing passes to positive iterates
(`TauCeti.WeakMixing.iterate`), products (`TauCeti.WeakMixing.prodMap`), and factors
(`TauCeti.IsFactorMap.weakMixing`), and is invariant under measure-preserving measurable
conjugacy (`MeasureTheory.MeasurePreserving.weakMixing_conjugate_iff`).

## Main definitions

* `TauCeti.WeakMixing`: weak mixing of a measure-preserving map `T` on `(X, μ)`.

## Main results

* `TauCeti.WeakMixing.tendsto_cesaro_norm_inner_sq` and
  `TauCeti.WeakMixing.tendsto_cesaro_norm_inner`: `L²` Cesàro decay of centered correlations.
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

/-- A weakly mixing system on an s-finite measure space is ergodic. -/
theorem ergodic [SFinite μ] (hT : WeakMixing T μ) : Ergodic T μ := by
  refine ⟨hT.toMeasurePreserving, ⟨fun {s} hs hinv ↦ ?_⟩⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact (PreErgodic.zero_measure T).aeconst_set hs hinv
  · have hfst : ∀ u : Set X, u ×ˢ (univ : Set X) = Prod.fst ⁻¹' u := fun u ↦ by ext ⟨x, y⟩; simp
    have hrect : (Prod.map T T) ⁻¹' (s ×ˢ univ) =ᵐ[μ.prod μ] s ×ˢ univ := by
      rw [Set.preimage_prod_map_prod, Set.preimage_univ, hfst, hfst]
      exact Measure.quasiMeasurePreserving_fst.preimage_ae_eq hinv
    have hconst := hT.ergodic_prodMap.aeconst_set (hs.prod nullMeasurableSet_univ) hrect
    have huniv : μ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ
    rw [eventuallyEmptyOrUniv_iff']
    rcases eventuallyEmptyOrUniv_iff'.mp hconst with h0 | h1
    · rw [ae_eq_empty, Measure.prod_prod, mul_eq_zero] at h0
      exact .inl (ae_eq_empty.mpr (h0.resolve_right huniv))
    · have hcompl : (s ×ˢ (univ : Set X))ᶜ = sᶜ ×ˢ univ := by ext ⟨x, y⟩; simp
      rw [ae_eq_univ, hcompl, Measure.prod_prod, mul_eq_zero] at h1
      exact .inr (ae_eq_univ.mpr (h1.resolve_right huniv))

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
    (hconj : ∀ x, e (T x) = S (e x)) :
    WeakMixing S ν ↔ WeakMixing T μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hT : Measurable T := by
      have hfun : T = fun x ↦ e.symm (S (e x)) := funext fun x ↦ by rw [← hconj, e.symm_apply_apply]
      rw [hfun]
      exact e.symm.measurable.comp (h.measurable.comp e.measurable)
    have h_symm : IsFactorMap e.symm S T ν μ :=
      IsFactorMap.of_semiconj he.symm fun y ↦ by
        rw [← e.symm_apply_apply (T (e.symm y)), hconj, e.apply_symm_apply]
    exact h_symm.weakMixing h hT
  · have hS : Measurable S := by
      have hfun : S = fun y ↦ e (T (e.symm y)) := funext fun y ↦ by rw [hconj, e.apply_symm_apply]
      rw [hfun]
      exact e.measurable.comp (h.measurable.comp e.symm.measurable)
    exact (IsFactorMap.of_semiconj he hconj).weakMixing h hS

end MeasureTheory.MeasurePreserving

namespace TauCeti

/-! ### `L²` Koopman tensor argument (1 ⇒ 2) -/

section WeakMixingL2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

private theorem inner_prodMul_self_star {𝕜 : Type*} [RCLike 𝕜] (hT : MeasurePreserving T μ μ)
    (f g : Lp 𝕜 2 μ) (n : ℕ) :
    ((‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.iterate n) f⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) =
      ⟪Lp.prodMul g (star g),
        Lp.compMeasurePreserving ((Prod.map T T)^[n]) ((hT.prod hT).iterate n)
          (Lp.prodMul f (star f))⟫_𝕜 := by
  let Uₙf := Lp.compMeasurePreserving (T^[n]) (hT.iterate n) f
  have hprod : Lp.prodMul Uₙf (star Uₙf) =
      Lp.compMeasurePreserving ((Prod.map T T)^[n]) ((hT.prod hT).iterate n)
        (Lp.prodMul f (star f)) := by
    have h₁ := Lp.prodMul_compMeasurePreserving (hT.iterate n) (hT.iterate n) f (star f)
    rw [← Lp.star_compMeasurePreserving] at h₁
    refine h₁.trans (Lp.ext ?_)
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul f (star f))
        ((hT.iterate n).prod (hT.iterate n)),
      Lp.coeFn_compMeasurePreserving (Lp.prodMul f (star f)) ((hT.prod hT).iterate n)]
      with p hp₁ hp₂
    rw [hp₁, hp₂, Function.comp_apply, Function.comp_apply, Prod.map_iterate]
  rw [← hprod, Lp.inner_prodMul, Lp.inner_star_star]
  conv_rhs => rw [← inner_conj_symm Uₙf g, RCLike.mul_conj]
  exact RCLike.ofReal_pow _ 2

/-- **`L²` Cesàro decay of squared centered correlations (1 ⇒ 2, `L²` form).** For a weakly
mixing probability-preserving map `T` and any `f g ∈ L²(μ)`, the Cesàro means of
`‖⟪g, Uⁿ f⟫ - (∫ f) conj (∫ g)‖²` converge to `0`. -/
theorem WeakMixing.tendsto_cesaro_norm_inner_sq {𝕜 : Type*} [RCLike 𝕜] (hT : WeakMixing T μ)
    (f g : Lp 𝕜 2 μ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_𝕜 -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖ ^ 2) atTop (𝓝 0) := by
  let f₀ : Lp 𝕜 2 μ := f - Lp.const 2 μ (∫ x, f x ∂μ)
  have hf₀_int : ∫ x, f₀ x ∂μ = 0 := by
    rw [integral_congr_ae (Lp.coeFn_sub_const f _),
      integral_sub ((Lp.memLp f).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hcorr : ∀ n : ℕ,
      ⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f₀⟫_𝕜 =
        ⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_𝕜 -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ) := fun n ↦ by
    rw [map_sub, inner_sub_right, Lp.compMeasurePreserving_const, L2.inner_const_right,
      RCLike.inner_apply]
  -- Apply the mean ergodic theorem on `(T × T, μ × μ)` to `f₀ ⊗ star f₀` (mean zero).
  have hTT := hT.toMeasurePreserving.prod hT.toMeasurePreserving
  have hMET := TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := 𝕜) (Prod.map T T)
    hTT (Lp.prodMul f₀ (star f₀))
  rw [TauCeti.Probability.metProjection_eq_const_integral (𝕜 := 𝕜) hT.ergodic_prodMap] at hMET
  have hint_prod : ∫ p, Lp.prodMul f₀ (star f₀) p ∂(μ.prod μ) = 0 := by
    have hconst_prod : Lp.const 2 (μ.prod μ) (1 : 𝕜) =
        Lp.prodMul (Lp.const 2 μ (1 : 𝕜)) (Lp.const 2 μ (1 : 𝕜)) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_const 2 (μ.prod μ) (1 : 𝕜),
        Lp.coeFn_prodMul (Lp.const 2 μ (1 : 𝕜)) (Lp.const 2 μ (1 : 𝕜)),
        ae_of_ae_fst (β := X) (ν := μ) (Lp.coeFn_const 2 μ (1 : 𝕜)),
        ae_of_ae_snd (α := X) (μ := μ) (Lp.coeFn_const 2 μ (1 : 𝕜))] with p h₁ h₂ h₃ h₄
      rw [h₁, h₂, h₃, h₄, Function.const_apply, Function.const_apply, Function.const_apply,
        mul_one]
    rw [← L2.inner_const_one, hconst_prod, Lp.inner_prodMul, L2.inner_const_one, hf₀_int, zero_mul]
  rw [hint_prod, map_zero] at hMET
  have hinner_tendsto :=
    ((Continuous.inner (𝕜 := 𝕜) (continuous_const (y := Lp.prodMul g (star g)))
      continuous_id).tendsto 0).comp hMET
  simp only [Function.comp_def, id_eq, inner_zero_right] at hinner_tendsto
  have hscalar : Tendsto (fun N : ℕ ↦ (((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      ‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_𝕜 -
        (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖ ^ 2 : ℝ) : 𝕜)) atTop (𝓝 0) := by
    refine hinner_tendsto.congr fun N ↦ ?_
    rw [TauCeti.Probability.inner_birkhoffAverage_compMeasurePreserving hTT (Lp.prodMul g (star g))
      (Lp.prodMul f₀ (star f₀)) N, RCLike.ofReal_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast,
      RCLike.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← inner_prodMul_self_star hT.toMeasurePreserving f₀ g n, hcorr n]
  simpa only [Function.comp_def, RCLike.ofReal_re, RCLike.zero_re] using
    (RCLike.continuous_re.tendsto (0 : 𝕜)).comp hscalar

/-- **`L²` Cesàro decay of centered correlations.** For a weakly mixing probability-preserving map
`T` and any `f g ∈ L²(μ)`, the Cesàro means of `‖⟪g, Uⁿ f⟫ - (∫ f) conj (∫ g)‖` tend to `0`. -/
theorem WeakMixing.tendsto_cesaro_norm_inner {𝕜 : Type*} [RCLike 𝕜] (hT : WeakMixing T μ)
    (f g : Lp 𝕜 2 μ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_𝕜 -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖) atTop (𝓝 0) :=
  tendsto_cesaro_of_tendsto_cesaro_sq (fun _ ↦ norm_nonneg _)
    (hT.tendsto_cesaro_norm_inner_sq f g)

/-- **Weak mixing implies Cesàro decay of set correlations (1 ⇒ 2).** -/
theorem WeakMixing.tendsto_cesaro_abs_sub (hT : WeakMixing T μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|)
      atTop (𝓝 0) := by
  have h := hT.tendsto_cesaro_norm_inner (indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ))
    (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ))
  refine h.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_indicatorConstLp,
    integral_indicatorConstLp, integral_indicatorConstLp]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, one_mul, mul_one, Real.norm_eq_abs,
    mul_comm (μ.real B)]

end WeakMixingL2

/-! ### Multiplier property and characterizations -/

section Multiplier

private theorem abs_measureReal_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (s : Set X) : |μ.real s| ≤ 1 :=
  (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one

private theorem abs_measureReal_inter_sub_mul_le_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (A B : Set X) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ 1 := by
  have h₁ : 0 ≤ μ.real (A ∩ B) := measureReal_nonneg
  have h₂ : μ.real (A ∩ B) ≤ 1 := measureReal_le_one
  have hprod0 : 0 ≤ μ.real A * μ.real B := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hprod1 : μ.real A * μ.real B ≤ 1 :=
    (mul_le_mul_of_nonneg_right measureReal_le_one measureReal_nonneg).trans
      (by rw [one_mul]; exact measureReal_le_one)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem indicatorConstLp_compMeasurePreserving_prod {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) {A : Set X} {B : Set Y} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (n : ℕ) :
    Lp.compMeasurePreserving ((Prod.map T S)^[n]) ((hT.prod hS).iterate n)
        (indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ)) =
      indicatorConstLp 2 ((hA.preimage (hT.measurable.iterate n)).prod
        (hB.preimage (hS.measurable.iterate n))) (measure_ne_top _ _) (1 : ℝ) := by
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  congr 1
  rw [Prod.map_iterate, Set.preimage_prod_map_prod]

private theorem tendsto_cesaro_measureReal_inter_of_ergodic {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y → Y} (hS : Ergodic S ν)
    {D B : Set Y} (hD : MeasurableSet D) (hB : MeasurableSet B) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ν.real (D ∩ S^[n] ⁻¹' B))
      atTop (𝓝 (ν.real D * ν.real B)) := by
  have hS_birk :=
    ((Continuous.inner continuous_const continuous_id :
        Continuous fun f : Lp ℝ 2 ν ↦
          inner ℝ (indicatorConstLp 2 hD (measure_ne_top ν D) (1 : ℝ)) f).tendsto _).comp
      (TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) S
        hS.toMeasurePreserving (indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℝ)))
  rw [TauCeti.Probability.metProjection_eq_const_integral (𝕜 := ℝ) hS,
    integral_indicatorConstLp, smul_eq_mul, mul_one, L2.inner_const_right,
    integral_indicatorConstLp, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial,
    mul_comm] at hS_birk
  refine hS_birk.congr fun N ↦ ?_
  rw [Function.comp_apply,
    TauCeti.Probability.inner_birkhoffAverage_compMeasurePreserving hS.toMeasurePreserving]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_indicatorConstLp]
  simp

private theorem metProjection_indicatorConstLp_prod {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ)
    (hT_ces : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|)
        atTop (𝓝 0))
    (hS : Ergodic S ν) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    TauCeti.Probability.metProjection (𝕜 := ℝ) (Prod.map T S) (hT.prod hS.toMeasurePreserving)
        (indicatorConstLp 2 (hA.prod hB) (measure_ne_top _ _) (1 : ℝ)) =
      Lp.const 2 (μ.prod ν) (μ.real A * ν.real B) := by
  let hTS := hT.prod hS.toMeasurePreserving
  let rectL2 {U : Set X} {V : Set Y} (hU : MeasurableSet U) (hV : MeasurableSet V) :
      Lp ℝ 2 (μ.prod ν) :=
    indicatorConstLp 2 (hU.prod hV) (measure_ne_top _ _) (1 : ℝ)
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
    rw [indicatorConstLp_compMeasurePreserving_prod hT hS.toMeasurePreserving hA hB n,
      L2.inner_indicatorConstLp_indicatorConstLp, prod_inter_prod, measureReal_prod_prod]
    simp
  have hmul := tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub (C := 1)
    (fun n ↦ abs_measureReal_le_one (D ∩ S^[n] ⁻¹' B)) (hT_ces hC hA)
    (tendsto_cesaro_measureReal_inter_of_ergodic hS hD hB)
  have hright : Tendsto (fun N : ℕ ↦ inner ℝ (rectL2 hC hD)
      (birkhoffAverage ℝ (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap
        id N (rectL2 hA hB)))
      atTop (𝓝 ((μ.real C * μ.real A) * (ν.real D * ν.real B))) := by
    refine hmul.congr fun N ↦ ?_
    rw [TauCeti.Probability.inner_birkhoffAverage_compMeasurePreserving hTS
      (rectL2 hC hD) (rectL2 hA hB) N]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ (hcorr_eq n).symm
  have heq := tendsto_nhds_unique hleft hright
  rw [inner_sub_right, heq, L2.inner_const_right, integral_indicatorConstLp, smul_eq_mul,
    mul_one, measureReal_prod_prod, RCLike.inner_apply, conj_trivial, sub_eq_zero]
  ring

private theorem eventuallyEmptyOrUniv_of_measureReal_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {s : Set Ω} (hs : MeasurableSet s)
    (hsq : ρ.real s * ρ.real s = ρ.real s) : EventuallyEmptyOrUniv s (ae ρ) := by
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hs]
  rcases eq_zero_or_one_of_sq_eq_self (by simpa only [pow_two] using hsq) with h0 | h1
  · exact .inl ((measureReal_eq_zero_iff).1 h0)
  · rw [measureReal_def] at h1
    exact .inr ((ENNReal.toReal_eq_one_iff _).1 h1)

private theorem inner_birkhoffAverage_eq_of_fixed {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {U : Ω → Ω} (hU : MeasurePreserving U ρ ρ) (g F : Lp ℝ 2 ρ)
    (hUF : ∀ n : ℕ, Lp.compMeasurePreserving (U^[n]) (hU.iterate n) F = F) {N : ℕ}
    (hN : 0 < N) :
    inner ℝ (birkhoffAverage ℝ
        (Lp.compMeasurePreservingₗᵢ ℝ U hU).toContinuousLinearMap id N g) F =
      inner ℝ g F := by
  simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_left, sum_inner, conj_trivial]
  have hterm : ∀ n ∈ Finset.range N,
      inner ℝ (((Lp.compMeasurePreservingₗᵢ ℝ U hU).toContinuousLinearMap^[n]) g) F =
        inner ℝ g F := fun n _ ↦ by
    rw [LinearIsometry.coe_toContinuousLinearMap, Lp.coe_compMeasurePreservingₗᵢ,
      Lp.compMeasurePreserving_iterate]
    calc
      inner ℝ (Lp.compMeasurePreserving (U^[n]) (hU.iterate n) g) F
          = inner ℝ (Lp.compMeasurePreserving (U^[n]) (hU.iterate n) g)
              (Lp.compMeasurePreserving (U^[n]) (hU.iterate n) F) := by rw [hUF n]
      _ = inner ℝ g F := Lp.inner_compMeasurePreserving (hU.iterate n) g F
  rw [Finset.sum_congr rfl hterm]
  exact cesaro_const (inner ℝ g F) hN

private theorem ergodic_prodMap_of_tendsto_cesaro {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ)
    (hT_ces : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|)
        atTop (𝓝 0))
    (hS : Ergodic S ν) : Ergodic (Prod.map T S) (μ.prod ν) := by
  -- Show any invariant indicator `F` pairs with every rectangle as `(μ × ν).real s`,
  -- so `F` is constant and `(μ × ν).real s ∈ {0, 1}`.
  let hTS := hT.prod hS.toMeasurePreserving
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
    let rect : Lp ℝ 2 (μ.prod ν) :=
      indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod ν) _) (1 : ℝ)
    have hlim_birk : Tendsto (fun N : ℕ ↦ inner ℝ (birkhoffAverage ℝ
          (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap id N rect) F)
        atTop (𝓝 (inner ℝ (Lp.const 2 (μ.prod ν) (μ.real A * ν.real B)) F)) := by
      rw [← metProjection_indicatorConstLp_prod hT hT_ces hS hA hB]
      exact ((continuous_id.inner continuous_const).tendsto _).comp
        (TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) (Prod.map T S) hTS _)
    have hlim_const : Tendsto (fun N : ℕ ↦ inner ℝ (birkhoffAverage ℝ
          (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map T S) hTS).toContinuousLinearMap id N rect) F)
        atTop (𝓝 (inner ℝ rect F)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨1, fun N hN ↦ (inner_birkhoffAverage_eq_of_fixed hTS rect F hUF hN).symm⟩)
    rw [inner_sub_right, tendsto_nhds_unique hlim_const hlim_birk, L2.inner_const_left,
      L2.inner_const_right, integral_indicatorConstLp, integral_indicatorConstLp, smul_eq_mul,
      mul_one, smul_eq_mul, mul_one, RCLike.inner_apply, RCLike.inner_apply, measureReal_prod_prod]
    simp only [conj_trivial]
    ring
  have hnorm_sq : (μ.prod ν).real s * (μ.prod ν).real s = (μ.prod ν).real s := by
    have hself : inner ℝ F F = inner ℝ F (Lp.const 2 (μ.prod ν) ((μ.prod ν).real s)) := by
      conv_rhs => rw [← hF_const]
    rw [L2.inner_const_right, integral_indicatorConstLp, smul_eq_mul, mul_one,
      L2.inner_indicatorConstLp_indicatorConstLp, inter_self] at hself
    simpa [RCLike.inner_apply, pow_two] using hself.symm
  exact eventuallyEmptyOrUniv_of_measureReal_sq_eq hs hnorm_sq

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
  have hsq : μ.real s * μ.real s = μ.real s :=
    (sub_eq_zero.mp (abs_eq_zero.mp
      (tendsto_nhds_unique (tendsto_cesaro_const _) hlim))).symm
  exact eventuallyEmptyOrUniv_of_measureReal_sq_eq hs hsq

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
  have hiff : ∀ ⦃A B : Set X⦄, MeasurableSet B →
      ((Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0)) ↔
        (Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2)
          atTop (𝓝 0))) := fun A B hB ↦ by
    have h0 := tendsto_cesaro_iff_tendsto_cesaro_sq
      (a := fun n ↦ |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) (C := 1)
      (fun _ ↦ abs_nonneg _) fun n ↦ by
        have hle := abs_measureReal_inter_sub_mul_le_one (μ := μ) A (T^[n] ⁻¹' B)
        rwa [(hT.iterate n).measureReal_preimage hB.nullMeasurableSet] at hle
    simpa only [sq_abs] using h0
  exact ⟨fun h _ _ hA hB ↦ (hiff hB).mp (h hA hB), fun h _ _ hA hB ↦ (hiff hB).mpr (h hA hB)⟩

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
    tendsto_cesaro_abs_sub_iff_exists_hasNaturalDensity_one (C := 1)
      fun n ↦ abs_measureReal_le_one (A ∩ T^[n] ⁻¹' B)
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
  have hunit : Ergodic (id : PUnit.{u + 1} → PUnit.{u + 1}) (Measure.dirac PUnit.unit) :=
    (WeakMixing.of_subsingleton (MeasurePreserving.id (Measure.dirac PUnit.unit))).ergodic
  have hT_erg : Ergodic T μ :=
    (IsFactorMap.fst T (id : PUnit.{u + 1} → PUnit.{u + 1})).ergodic
      (h PUnit.{u + 1} (Measure.dirac PUnit.unit) id hunit) hTm
  exact ⟨hT_erg.toMeasurePreserving, h X μ T hT_erg⟩

section ProdMap

/-- **Product of weakly mixing systems.** The product of two weakly mixing probability-preserving
systems is weakly mixing. -/
theorem WeakMixing.prodMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {S : Y → Y} (hT : WeakMixing T μ) (hS : WeakMixing S ν) :
    WeakMixing (Prod.map T S) (μ.prod ν) := by
  -- Apply the multiplier property twice to get ergodicity of `T × (T × (S × S))`, then transfer
  -- along the coordinate permutation `(x₁, (x₂, (y₁, y₂))) ↦ ((x₁, y₂), (x₂, y₁))`.
  have hTTSS : Ergodic (Prod.map T (Prod.map T (Prod.map S S))) (μ.prod (μ.prod (ν.prod ν))) :=
    hT.ergodic_prodMap_of_ergodic (hT.ergodic_prodMap_of_ergodic hS.ergodic_prodMap)
  have he₁ : MeasurePreserving
      (Prod.map id (MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := Y)).symm)
      (μ.prod (μ.prod (ν.prod ν))) (μ.prod ((μ.prod ν).prod ν)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ ν ν).symm
  have he₂ : MeasurePreserving (Prod.map id (Prod.swap : (X × Y) × Y → Y × (X × Y)))
      (μ.prod ((μ.prod ν).prod ν)) (μ.prod (ν.prod (μ.prod ν))) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have he₃ : MeasurePreserving (MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := X × Y)).symm
      (μ.prod (ν.prod (μ.prod ν))) ((μ.prod ν).prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm
  have hπ := he₃.comp (he₂.comp he₁)
  refine ⟨hT.toMeasurePreserving.prod hS.toMeasurePreserving,
    (IsFactorMap.of_semiconj hπ fun _ ↦ rfl).ergodic hTTSS
      ((hT.measurable.prodMap hS.measurable).prodMap (hT.measurable.prodMap hS.measurable))⟩

end ProdMap

end TauCeti
