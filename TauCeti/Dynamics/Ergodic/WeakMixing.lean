/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.NaturalDensity
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Analysis.SpecificLimits.Cesaro.Density
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Ergodic.BirkhoffLp
import TauCeti.Probability.Ergodic.MeanErgodic

/-!
# Weak mixing of a measure-preserving map

A measure-preserving transformation `T : X → X` on `(X, μ)` is *weakly mixing*
(`TauCeti.WeakMixing T μ`) when its Cartesian square `Prod.map T T` is ergodic for the product
measure `μ.prod μ`.

On a probability space `[IsProbabilityMeasure μ]`, this file establishes the standard five-way
equivalence for a measure-preserving map `T`:

1. `TauCeti.WeakMixing T μ` (`Ergodic (Prod.map T T) (μ.prod μ)`);
2. for every pair of measurable sets `A` and `B`, Cesàro decay of the absolute centered
   correlations,
   `N⁻¹ ∑ n < N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B| → 0`
   (`TauCeti.weakMixing_iff_tendsto_cesaro`);
3. for every pair of measurable sets `A` and `B`, Cesàro decay of the squared centered
   correlations,
   `N⁻¹ ∑ n < N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2 → 0`
   (`TauCeti.weakMixing_iff_tendsto_cesaro_sq`);
4. for every pair of measurable sets `A` and `B`, convergence
   `μ.real (A ∩ T^[n] ⁻¹' B) → μ.real A * μ.real B` along a set `J ⊆ ℕ` (which may depend on `A`
   and `B`) of natural density `1` (`TauCeti.weakMixing_iff_exists_hasNaturalDensity_one_tendsto`);
5. `Ergodic (Prod.map T S) (μ.prod ν)` for every ergodic probability system `(Y, ν, S)` with `Y`
   in the same universe as `X` (`TauCeti.weakMixing_iff_forall_ergodic_prodMap`); the forward
   implication holds for probability systems across arbitrary universes
   (`TauCeti.WeakMixing.ergodic_prodMap_of_ergodic`).

It also connects `WeakMixing T μ` on a zero-or-probability space to Tau Ceti's action formulation
`TauCeti.WeakMixingSMul (IterateMulAct T) X μ`
(`TauCeti.weakMixing_iff_weakMixingSMul_iterateMulAct`), proves that weak mixing implies
ergodicity on an s-finite space (`TauCeti.WeakMixing.ergodic`), that strong mixing of a
probability-preserving map implies weak mixing
(`TauCeti.WeakMixing.of_mixingAlong_iterateMulAct` and
`TauCeti.WeakMixing.of_tendsto_measureReal_inter`), that weak mixing passes to positive iterates
(`TauCeti.WeakMixing.iterate`) and products (`TauCeti.WeakMixing.prodMap`) of
probability-preserving maps, and to factors from an s-finite source whose target map is measurable
(`TauCeti.IsFactorMap.weakMixing`), and is invariant under measure-preserving measurable conjugacy
(`MeasureTheory.MeasurePreserving.weakMixing_conjugate_iff`) and isomorphism mod 0
(`TauCeti.IsIsomorphicModNull.weakMixing_iff`).

## Main definitions

* `TauCeti.WeakMixing`: weak mixing of a measure-preserving map `T` on `(X, μ)`.

## Main results

* `TauCeti.WeakMixing.tendsto_cesaro_norm_inner_sq`,
  `TauCeti.WeakMixing.tendsto_cesaro_norm_inner`, and `TauCeti.WeakMixing.tendsto_cesaro_abs_sub`:
  `L²` and set Cesàro decay of centered correlations on a probability space.
* `TauCeti.weakMixing_iff_tendsto_cesaro`, `TauCeti.weakMixing_iff_tendsto_cesaro_sq`,
  `TauCeti.weakMixing_iff_exists_hasNaturalDensity_one_tendsto`, and
  `TauCeti.weakMixing_iff_forall_ergodic_prodMap`: the five-way characterization of weak mixing.
* `TauCeti.WeakMixing.ergodic_prodMap_of_ergodic`: the multiplier property across universes.
* `TauCeti.WeakMixing.ergodic`, `TauCeti.WeakMixing.of_tendsto_measureReal_inter`,
  `TauCeti.WeakMixing.iterate`, `TauCeti.WeakMixing.prodMap`, `TauCeti.IsFactorMap.weakMixing`,
  `TauCeti.IsIsomorphicModNull.weakMixing_iff`.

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

private theorem ergodic_prodMap_of_prod_eq_zero (hTm : Measurable T) (hμ0 : μ.prod μ = 0) :
    Ergodic (Prod.map T T) (μ.prod μ) :=
  ⟨⟨hTm.prodMap hTm, by simp [hμ0]⟩, hμ0 ▸ PreErgodic.zero_measure (Prod.map T T)⟩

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
  ergodic_prodMap := ergodic_prodMap_of_prod_eq_zero hTm (Measure.prod_zero 0)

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

/-- **Strong mixing (action form) implies weak mixing.** If `T` preserves a probability measure
`μ` and the `IterateMulAct T` action is strongly mixing along `atTop`, then `T` is weakly
mixing. -/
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

/-- Weak mixing passes from an s-finite source system to factors whose target transformation is
measurable. -/
theorem IsFactorMap.weakMixing [SFinite μ] (hπ : IsFactorMap π T S μ ν)
    (hT : WeakMixing T μ) (hS : Measurable S) : WeakMixing S ν where
  toMeasurePreserving := hπ.measurePreserving_target hT.toMeasurePreserving hS
  ergodic_prodMap := (hπ.prodMap hπ).ergodic hT.ergodic_prodMap (hS.prodMap hS)

private theorem weakMixing_iff_of_not_sfinite
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y}
    (hμ : ¬ SFinite μ) (hν : ¬ SFinite ν)
    (hmp : MeasurePreserving T μ μ ↔ MeasurePreserving S ν ν) :
    WeakMixing T μ ↔ WeakMixing S ν :=
  ⟨fun hT ↦ ⟨hmp.mp hT.toMeasurePreserving,
      ergodic_prodMap_of_prod_eq_zero (hmp.mp hT.toMeasurePreserving).measurable
        (Measure.prod_eq_zero_of_not_sfinite hν)⟩,
    fun hS ↦ ⟨hmp.mpr hS.toMeasurePreserving,
      ergodic_prodMap_of_prod_eq_zero (hmp.mpr hS.toMeasurePreserving).measurable
        (Measure.prod_eq_zero_of_not_sfinite hμ)⟩⟩

/-- Weak mixing is invariant under isomorphism mod 0 of systems given by measurable maps. -/
theorem IsIsomorphicModNull.weakMixing_iff (h : IsIsomorphicModNull T μ S ν)
    (hT : Measurable T) (hS : Measurable S) : WeakMixing T μ ↔ WeakMixing S ν :=
  (isIsomorphicModNull_iff_nonempty.mp h).elim fun e ↦ by
    by_cases hμ : SFinite μ
    · have hν : SFinite ν := e.measurePreserving_toFun.map_eq ▸ inferInstance
      exact ⟨fun hT_wm ↦ e.isFactorMap.weakMixing hT_wm hS,
        fun hS_wm ↦ e.isFactorMap_invFun.weakMixing hS_wm hT⟩
    · have hν : ¬ SFinite ν := fun _ ↦ hμ (e.measurePreserving_invFun.map_eq ▸ inferInstance)
      exact weakMixing_iff_of_not_sfinite hμ hν
        ⟨fun hT_mp ↦ e.isFactorMap.measurePreserving_target hT_mp hS,
          fun hS_mp ↦ e.isFactorMap_invFun.measurePreserving_target hS_mp hT⟩

end Factor

end TauCeti

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {T : X → X} {S : Y → Y} {e : X ≃ᵐ Y}

/-- **Weak mixing is invariant under conjugacy.** Along a measure-preserving measurable
equivalence conjugating `T` to `S`, `S` is weakly mixing if and only if `T` is. -/
theorem weakMixing_conjugate_iff (he : MeasurePreserving e μ ν)
    (hconj : ∀ x, e (T x) = S (e x)) :
    WeakMixing S ν ↔ WeakMixing T μ := by
  have hT_eq : T = fun x ↦ e.symm (S (e x)) :=
    funext fun x ↦ by rw [← hconj, e.symm_apply_apply]
  have hS_eq : S = fun y ↦ e (T (e.symm y)) :=
    funext fun y ↦ by rw [hconj, e.apply_symm_apply]
  have hmp_iff : MeasurePreserving S ν ν ↔ MeasurePreserving T μ μ :=
    ⟨fun hS ↦ hT_eq ▸ (he.symm.comp hS).comp he,
      fun hT ↦ hS_eq ▸ (he.comp hT).comp he.symm⟩
  by_cases hμ : SFinite μ
  · have hν : SFinite ν := he.map_eq ▸ inferInstance
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h_symm : IsFactorMap e.symm S T ν μ :=
        IsFactorMap.of_semiconj he.symm fun y ↦ by
          rw [← e.symm_apply_apply (T (e.symm y)), hconj, e.apply_symm_apply]
      exact h_symm.weakMixing h (hmp_iff.mp h.toMeasurePreserving).measurable
    · exact (IsFactorMap.of_semiconj he hconj).weakMixing h
        (hmp_iff.mpr h.toMeasurePreserving).measurable
  · have hν : ¬ SFinite ν := fun _ ↦ hμ (he.symm.map_eq ▸ inferInstance)
    exact (weakMixing_iff_of_not_sfinite hμ hν hmp_iff.symm).symm

end MeasureTheory.MeasurePreserving

namespace TauCeti

/-! ### `L²` Koopman tensor argument (1 ⇒ 2, 1 ⇒ 3) -/

section WeakMixingL2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- **`L²` Cesàro decay of squared centered correlations (1 ⇒ 3, `L²` form).** For a weakly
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
  have hinner_tendsto :=
    TauCeti.Probability.tendsto_inner_birkhoffAverage_metProjection (𝕜 := 𝕜) (Prod.map T T)
      hTT (Lp.prodMul g (star g)) (Lp.prodMul f₀ (star f₀))
  have hint_prod : ∫ p, Lp.prodMul f₀ (star f₀) p ∂(μ.prod μ) = 0 := by
    rw [Lp.integral_prodMul, hf₀_int, zero_mul]
  rw [TauCeti.Probability.metProjection_eq_const_integral (𝕜 := 𝕜) hT.ergodic_prodMap,
    hint_prod, map_zero, inner_zero_right] at hinner_tendsto
  have hscalar : Tendsto (fun N : ℕ ↦ (((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      ‖⟪g, Lp.compMeasurePreserving (T^[n]) (hT.toMeasurePreserving.iterate n) f⟫_𝕜 -
        (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖ ^ 2 : ℝ) : 𝕜)) atTop (𝓝 0) := by
    refine hinner_tendsto.congr fun N ↦ ?_
    rw [TauCeti.Probability.inner_birkhoffAverage_compMeasurePreserving hTT (Lp.prodMul g (star g))
      (Lp.prodMul f₀ (star f₀)) N, RCLike.ofReal_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast,
      RCLike.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcongr :
        Lp.compMeasurePreserving (Prod.map (T^[n]) (T^[n]))
            ((hT.toMeasurePreserving.iterate n).prod (hT.toMeasurePreserving.iterate n))
            (Lp.prodMul f₀ (star f₀)) =
          Lp.compMeasurePreserving ((Prod.map T T)^[n]) (hTT.iterate n)
            (Lp.prodMul f₀ (star f₀)) :=
      DFunLike.congr_fun
        (Lp.compMeasurePreserving_congr
          ((hT.toMeasurePreserving.iterate n).prod (hT.toMeasurePreserving.iterate n))
          (hTT.iterate n) (Filter.Eventually.of_forall fun p ↦ by simp [Prod.map_iterate]))
        _
    rw [← hcorr n, ← Lp.inner_prodMul_self_star, Lp.star_compMeasurePreserving,
      Lp.prodMul_compMeasurePreserving, hcongr]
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

/-- **Weak mixing implies Cesàro decay of set correlations (1 ⇒ 2).** On a probability space,
for every pair of measurable sets `A, B`, the Cesàro means of the absolute centered correlations
`|μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|` converge to `0`. -/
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
  rw [Lp.indicatorConstLp_compMeasurePreserving,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    integral_indicatorConstLp, integral_indicatorConstLp]
  simp only [conj_trivial, smul_eq_mul, one_mul, mul_one, Real.norm_eq_abs, mul_comm (μ.real B)]

end WeakMixingL2

/-! ### Multiplier property and characterizations -/

section Multiplier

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
  have hleft :=
    TauCeti.Probability.tendsto_inner_birkhoffAverage_metProjection (𝕜 := ℝ) (Prod.map T S) hTS
      (rectL2 hC hD) (rectL2 hA hB)
  have hcorr_eq : ∀ n : ℕ,
      inner ℝ (rectL2 hC hD)
        (Lp.compMeasurePreserving ((Prod.map T S)^[n]) (hTS.iterate n) (rectL2 hA hB)) =
        μ.real (C ∩ T^[n] ⁻¹' A) * ν.real (D ∩ S^[n] ⁻¹' B) := fun n ↦ by
    have hpre : (C ×ˢ D) ∩ (Prod.map T S)^[n] ⁻¹' (A ×ˢ B) =
        (C ∩ T^[n] ⁻¹' A) ×ˢ (D ∩ S^[n] ⁻¹' B) := by
      rw [Prod.map_iterate, Set.preimage_prod_map_prod, Set.prod_inter_prod]
    rw [Lp.indicatorConstLp_compMeasurePreserving,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, hpre, measureReal_prod_prod]
  have hmul := tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub (C := 1)
    (fun _ ↦ (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one) (hT_ces hC hA)
    (TauCeti.Probability.tendsto_cesaro_measureReal_inter_of_ergodic hS hD hB)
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
  rw [inner_sub_right, heq]
  simp only [L2.inner_const_right, integral_indicatorConstLp, measureReal_prod_prod,
    smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial]
  ring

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
  have hUF : Lp.compMeasurePreserving (Prod.map T S) hTS F = F := by
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    congr 1
  have hF_mem : F ∈ TauCeti.Probability.fixedSpace (𝕜 := ℝ) (Prod.map T S) hTS :=
    (TauCeti.Probability.mem_fixedSpace_iff hTS F).mpr hUF
  have hF_const : F = Lp.const 2 (μ.prod ν) ((μ.prod ν).real s) := by
    rw [← sub_eq_zero]
    refine Lp.eq_zero_of_forall_inner_indicatorConstLp_prod _ fun A B hA hB ↦ ?_
    let rect : Lp ℝ 2 (μ.prod ν) :=
      indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod ν) _) (1 : ℝ)
    have hpair : inner ℝ rect F =
        inner ℝ (Lp.const 2 (μ.prod ν) (μ.real A * ν.real B)) F := by
      have horth : inner ℝ F
          (rect - TauCeti.Probability.metProjection (𝕜 := ℝ) (Prod.map T S) hTS rect) = 0 :=
        (Submodule.mem_orthogonal _ _).mp
          (TauCeti.Probability.sub_metProjection_mem_orthogonal (𝕜 := ℝ) (Prod.map T S) hTS rect)
          F hF_mem
      rw [inner_sub_right, sub_eq_zero,
        metProjection_indicatorConstLp_prod hT hT_ces hS hA hB] at horth
      rw [real_inner_comm, horth, real_inner_comm]
    rw [inner_sub_right, hpair]
    simp only [F, L2.inner_const_left, L2.inner_const_right, integral_indicatorConstLp,
      measureReal_prod_prod, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_one]
    ring
  have hnorm_sq : (μ.prod ν).real s * (μ.prod ν).real s = (μ.prod ν).real s := by
    have hself : inner ℝ F F = inner ℝ F (Lp.const 2 (μ.prod ν) ((μ.prod ν).real s)) := by
      conv_rhs => rw [← hF_const]
    rw [L2.inner_const_right, integral_indicatorConstLp, smul_eq_mul, mul_one,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self] at hself
    simpa [RCLike.inner_apply, pow_two] using hself.symm
  exact (μ.prod ν).eventuallyEmptyOrUniv_of_measureReal_sq_eq hs.nullMeasurableSet hnorm_sq

/-- **The multiplier property of weak mixing (1 ⇒ 5).** If `T` is weakly mixing on a probability
space `(X, μ)` and `S` is ergodic on a probability space `(Y, ν)`, then `Prod.map T S` is ergodic
for `μ.prod ν`. -/
theorem WeakMixing.ergodic_prodMap_of_ergodic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : WeakMixing T μ) {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y → Y} (hS : Ergodic S ν) :
    Ergodic (Prod.map T S) (μ.prod ν) :=
  ergodic_prodMap_of_tendsto_cesaro hT.toMeasurePreserving
    (fun _ _ hA hB ↦ hT.tendsto_cesaro_abs_sub hA hB) hS

end Multiplier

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
  ⟨fun h _ _ hA hB ↦ h.tendsto_cesaro_abs_sub hA hB, fun h ↦ by
    have hT_erg : Ergodic T μ :=
      (TauCeti.Probability.ergodic_iff_tendsto_cesaro_measureReal_inter hT).mpr
        fun _ _ hA hB ↦ by
          simpa only [mul_one] using tendsto_cesaro_mul_of_tendsto_cesaro_abs_sub
            (c₂ := fun _ ↦ (1 : ℝ)) (C := 1) (fun _ ↦ by simp) (h hA hB)
            (tendsto_cesaro_const 1)
    exact ⟨hT, ergodic_prodMap_of_tendsto_cesaro hT h hT_erg⟩⟩

/-- **Squared Cesàro characterization of weak mixing (1 ⇔ 3).** A probability-preserving map `T`
is weakly mixing if and only if for all measurable sets `A, B`, the Cesàro means of
`(μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2` tend to `0`. -/
theorem weakMixing_iff_tendsto_cesaro_sq (hT : MeasurePreserving T μ μ) :
    WeakMixing T μ ↔ ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2)
        atTop (𝓝 0) := by
  refine (weakMixing_iff_tendsto_cesaro hT).trans ?_
  have hiff : ∀ ⦃A B : Set X⦄,
      ((Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) atTop (𝓝 0)) ↔
        (Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
          ∑ n ∈ Finset.range N, (μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B) ^ 2)
          atTop (𝓝 0))) := fun A B ↦ by
    have h0 := tendsto_cesaro_iff_tendsto_cesaro_sq
      (a := fun n ↦ |μ.real (A ∩ T^[n] ⁻¹' B) - μ.real A * μ.real B|) (C := 1)
      (fun _ ↦ abs_nonneg _) fun n ↦ abs_le.mpr
        ⟨by nlinarith [measureReal_nonneg (μ := μ) (s := A ∩ T^[n] ⁻¹' B),
            measureReal_nonneg (μ := μ) (s := A), measureReal_le_one (μ := μ) (s := A),
            measureReal_nonneg (μ := μ) (s := B), measureReal_le_one (μ := μ) (s := B)],
          by nlinarith [measureReal_le_one (μ := μ) (s := A ∩ T^[n] ⁻¹' B),
            measureReal_nonneg (μ := μ) (s := A), measureReal_nonneg (μ := μ) (s := B)]⟩
    simpa only [sq_abs] using h0
  exact ⟨fun h _ _ hA hB ↦ hiff.mp (h hA hB), fun h _ _ hA hB ↦ hiff.mpr (h hA hB)⟩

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
      fun _ ↦ (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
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

/-- **Multiplier characterization of weak mixing (1 ⇔ 5).** On a probability space, a map
`T : X → X` (with `X : Type u`) is weakly mixing if and only if `Prod.map T S` is ergodic on
`(X × Y, μ.prod ν)` for every ergodic system `S` on every probability space `(Y, ν)` in the same
universe `u`. See `TauCeti.WeakMixing.ergodic_prodMap_of_ergodic` for the forward implication across
arbitrary universes. -/
theorem weakMixing_iff_forall_ergodic_prodMap {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} :
    WeakMixing T μ ↔
      ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y → Y),
        Ergodic S ν → Ergodic (Prod.map T S) (μ.prod ν) := by
  refine ⟨fun hT _ _ _ _ _ hS ↦ hT.ergodic_prodMap_of_ergodic hS, fun h ↦ ?_⟩
  have hunit : Ergodic (id : PUnit.{u + 1} → PUnit.{u + 1}) (Measure.dirac PUnit.unit) :=
    (WeakMixing.of_subsingleton (MeasurePreserving.id (Measure.dirac PUnit.unit))).ergodic
  have hprod : Ergodic (Prod.map T (id : PUnit.{u + 1} → PUnit.{u + 1}))
      (μ.prod (Measure.dirac PUnit.unit)) :=
    h PUnit.{u + 1} (Measure.dirac PUnit.unit) id hunit
  have hTm : Measurable T :=
    measurable_fst.comp (hprod.toMeasurePreserving.measurable.comp
      (measurable_id.prodMk (measurable_const (a := PUnit.unit))))
  have hT_erg : Ergodic T μ :=
    (IsFactorMap.fst T (id : PUnit.{u + 1} → PUnit.{u + 1})).ergodic hprod hTm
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
  have hπ_apply : ∀ p : X × (X × (Y × Y)),
      (MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := X × Y)).symm
        (Prod.map id (Prod.swap : (X × Y) × Y → Y × (X × Y))
          (Prod.map id (MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := Y)).symm p)) =
        ((p.1, p.2.2.2), (p.2.1, p.2.2.1)) := by
    rintro ⟨x₁, x₂, y₁, y₂⟩
    simp [MeasurableEquiv.prodAssoc, Prod.map_apply]
  have hsemiconj :
      Semiconj
        ((MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := X × Y)).symm ∘
          Prod.map id (Prod.swap : (X × Y) × Y → Y × (X × Y)) ∘
          Prod.map id (MeasurableEquiv.prodAssoc (α := X) (β := Y) (γ := Y)).symm)
        (Prod.map T (Prod.map T (Prod.map S S)))
        (Prod.map (Prod.map T S) (Prod.map T S)) := by
    intro p
    simp only [Function.comp_apply, hπ_apply, Prod.map_fst, Prod.map_snd, Prod.map_apply]
  refine ⟨hT.toMeasurePreserving.prod hS.toMeasurePreserving,
    (IsFactorMap.of_semiconj hπ hsemiconj).ergodic hTTSS
      ((hT.measurable.prodMap hS.measurable).prodMap (hT.measurable.prodMap hS.measurable))⟩

end ProdMap

end TauCeti
