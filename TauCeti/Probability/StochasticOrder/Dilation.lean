/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Strassen's dilation theorem for the convex order

Let `K` be a compact subset of a real Banach space `E`, and let `σ` and `τ` be finite Borel
measures carried by `K`. Then `σ` lies below `τ` in the convex order — `∫ ψ dσ ≤ ∫ ψ dτ` for
every continuous convex function `ψ : E → ℝ` — if and only if there is a Markov kernel
`D : Kernel E E` (a *dilation*) such that `τ = D ∘ₘ σ` and `∫ x, x ∂D s = s` for `σ`-almost
every `s`.

The converse is Jensen's inequality applied fibrewise to `D`, proved here for any closed convex
set `s` and any s-finite measure `σ` with the matching integrability hypotheses.

The forward direction uses a Hahn–Banach extension on `C(K × K, ℝ)` followed by
Riesz–Markov–Kakutani and disintegration. Consider the subspace `M ⊆ C(K × K, ℝ)` of functions
`(x, y) ↦ f x + u y + ∑ᵢ gᵢ x * φᵢ (y - x)` with `f, u, gᵢ ∈ C(K, ℝ)` and `φᵢ ∈ StrongDual ℝ E`.
Whenever such a function is nonnegative on `K × K`, the pointwise supremum over `x ∈ K` of the
continuous affine functions `y ↦ -f x - ∑ᵢ gᵢ x * φᵢ (y - x)` is a continuous convex function
`ψ : E → ℝ` sandwiched between `-f` and `u` on `K`. The convex order hypothesis therefore yields
`0 ≤ ∫ f dσ + ∫ u dτ`, showing that `(f, u, g, φ) ↦ ∫ f dσ + ∫ u dτ` is a well-defined positive
linear functional on `M`. Since `M` contains the constants, Kantorovich's extension theorem
(`TauCeti.exists_positiveLinearMap_extension_apply_eq_sInf`) extends it to a positive linear
functional on `C(K × K, ℝ)`, which Riesz–Markov–Kakutani represents as a Borel probability
measure `γ` on `K × K` with marginals `σ` and `τ` and satisfying
`∫ g x * φ (y - x) dγ = 0`. Disintegrating `γ` along its first coordinate on the compact
metrizable (hence standard Borel) space `K` produces a Markov kernel whose barycentre equals `x`
for `σ`-almost every `x`, and pushing this kernel out to `E` gives the dilation `D`.

## Main results

* `TauCeti.integral_le_of_dilation`: Jensen's inequality along a dilation kernel.
* `TauCeti.exists_dilation_of_convexOrder`: **Strassen's dilation theorem** for finite measures
  carried by a compact subset of a real Banach space.
* `TauCeti.forall_convexOn_integral_le_iff_exists_dilation`: the equivalence between the convex
  order and the existence of a dilation for finite measures carried by a compact set.

## References

* V. Strassen, "The existence of probability measures with given marginals",
  *Annals of Mathematical Statistics* 36 (1965), 423–439, Theorem 8.
* P. A. Meyer, *Probability and Potentials*, Blaisdell, 1966, Chapter XI, Theorem T19.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 7.A.1, p. 324.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

section Converse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- **Jensen's inequality along a dilation.** If `D` is a Markov kernel whose barycentre is `x`
for `σ`-almost every `x`, and `D ∘ₘ σ` is carried by a closed set `s`, then
`∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂(D ∘ₘ σ)` for every continuous convex function `ψ` on `s` with the
required integrability. -/
theorem integral_le_of_dilation {s : Set E} (hs : IsClosed s) {σ : Measure E} [SFinite σ]
    {D : Kernel E E} [IsMarkovKernel D] (hD : (D ∘ₘ σ) sᶜ = 0)
    (hbary : ∀ᵐ x ∂σ, ∫ y, y ∂D x = x) {ψ : E → ℝ} (hψ : ConvexOn ℝ s ψ)
    (hψc : ContinuousOn ψ s) (hid : Integrable id (D ∘ₘ σ)) (hψσ : Integrable ψ σ)
    (hψD : Integrable ψ (D ∘ₘ σ)) :
    ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂(D ∘ₘ σ) := by
  have hDs : ∀ᵐ x ∂σ, ∀ᵐ y ∂D x, y ∈ s := Measure.ae_ae_of_ae_comp (mem_ae_iff.2 hD)
  have hcomp_int : Integrable (fun p : E × E ↦ ψ p.2) (σ ⊗ₘ D) :=
    (Measure.integrable_compProd_snd_iff hψD.1).2 hψD
  have hpt : ∀ᵐ x ∂σ, ψ x ≤ ∫ y, ψ y ∂D x := by
    filter_upwards [hbary, hDs, Measure.ae_integrable_of_integrable_comp hid,
      Measure.ae_integrable_of_integrable_comp hψD] with x hx hxs hxi hψi
    simpa only [hx, id_eq] using hψ.map_integral_le hψc hs hxs hxi hψi
  have hψ_snd : AEStronglyMeasurable ψ ((σ ⊗ₘ D).map Prod.snd) := by
    rw [← Measure.snd, Measure.snd_compProd]
    exact hψD.1
  calc ∫ x, ψ x ∂σ
      ≤ ∫ x, ∫ y, ψ y ∂D x ∂σ := integral_mono_ae hψσ hcomp_int.integral_compProd hpt
    _ = ∫ p, ψ p.2 ∂(σ ⊗ₘ D) := (Measure.integral_compProd hcomp_int).symm
    _ = ∫ y, ψ y ∂((σ ⊗ₘ D).map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hψ_snd).symm
    _ = ∫ y, ψ y ∂(D ∘ₘ σ) := by rw [← Measure.snd, Measure.snd_compProd]

end Converse

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Representation of an element of the Strassen test subspace on `K × K` as
`f x + u y + ∑ᵢ gᵢ x * φᵢ (y - x)`. -/
private def StrassenRepr {K : Set E} (h : C(K × K, ℝ)) (f u : C(K, ℝ))
    (ts : List (C(K, ℝ) × StrongDual ℝ E)) : Prop :=
  ∀ p : K × K, h p = f p.1 + u p.2 + (ts.map fun t ↦ t.1 p.1 * t.2 (p.2.val - p.1.val)).sum

omit [MeasurableSpace E] [BorelSpace E] in
/-- Scaling the first factors in a list of martingale terms scales the sum by `c`. -/
private theorem list_sum_martingale_smul {K : Set E} (c : ℝ)
    (ts : List (C(K, ℝ) × StrongDual ℝ E)) (x y : K) :
    ((ts.map fun t ↦ (c • t.1, t.2)).map fun t ↦ t.1 x * t.2 (y.val - x.val)).sum =
      c * (ts.map fun t ↦ t.1 x * t.2 (y.val - x.val)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- A finite sum of martingale terms `(y, x) ↦ ∑ᵢ gᵢ x * φᵢ (y - x)` is jointly continuous. -/
private theorem continuous_list_sum_martingale {K : Set E}
    (ts : List (C(K, ℝ) × StrongDual ℝ E)) :
    Continuous fun p : E × K ↦ (ts.map fun t ↦ t.1 p.2 * t.2 (p.1 - p.2.val)).sum := by
  induction ts with
  | nil => simpa using continuous_const
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((t.1.continuous.comp continuous_snd).mul
      (t.2.continuous.comp (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd)))).add ih

omit [MeasurableSpace E] [BorelSpace E] in
/-- A finite sum of martingale terms is affine in its first argument `y ∈ E`. -/
private theorem list_sum_martingale_affine {K : Set E}
    (ts : List (C(K, ℝ) × StrongDual ℝ E)) (x : K) (y₁ y₂ : E) {r s : ℝ} (hrs : r + s = 1) :
    (ts.map fun t ↦ t.1 x * t.2 (r • y₁ + s • y₂ - x.val)).sum =
      r * (ts.map fun t ↦ t.1 x * t.2 (y₁ - x.val)).sum +
      s * (ts.map fun t ↦ t.1 x * t.2 (y₂ - x.val)).sum := by
  have hsub : r • y₁ + s • y₂ - x.val = r • (y₁ - x.val) + s • (y₂ - x.val) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hrs, one_smul]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The subspace of `C(K × K, ℝ)` spanned by functions of the first coordinate, functions of the
second coordinate, and martingale terms `g x * φ (y - x)`. -/
private def strassenSubspace (K : Set E) : Submodule ℝ C(K × K, ℝ) where
  carrier := {h | ∃ f u ts, StrassenRepr h f u ts}
  zero_mem' := ⟨0, 0, [], fun _ ↦ by simp⟩
  add_mem' := by
    rintro h₁ h₂ ⟨f₁, u₁, ts₁, hh₁⟩ ⟨f₂, u₂, ts₂, hh₂⟩
    refine ⟨f₁ + f₂, u₁ + u₂, ts₁ ++ ts₂, fun p ↦ ?_⟩
    simp only [add_apply, hh₁ p, hh₂ p, List.map_append, List.sum_append]
    ring
  smul_mem' := by
    rintro c h ⟨f, u, ts, hh⟩
    refine ⟨c • f, c • u, ts.map fun t ↦ (c • t.1, t.2), fun p ↦ ?_⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hh p,
      list_sum_martingale_smul c ts p.1 p.2]
    ring

/-- The key sandwich estimate on `K × K`: if
`f x + u y + ∑ t ∈ ts, t.1 x * t.2 (y - x) ≥ 0` on `K × K`, then `0 ≤ ∫ f dσK + ∫ u dτK`
whenever `σ` is below `τ` in the convex order. -/
private theorem add_integral_nonneg_of_convexOrder {K : Set E} (hK : IsCompact K)
    [CompactSpace K] [Nonempty K]
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ)
    (f u : C(K, ℝ)) (ts : List (C(K, ℝ) × StrongDual ℝ E))
    (hpos : ∀ x y : K, 0 ≤ f x + u y + (ts.map fun t ↦ t.1 x * t.2 (y.val - x.val)).sum) :
    0 ≤ ∫ x : K, f x ∂(σ.comap ((↑) : K → E)) + ∫ y : K, u y ∂(τ.comap ((↑) : K → E)) := by
  let σK : Measure K := σ.comap ((↑) : K → E)
  let τK : Measure K := τ.comap ((↑) : K → E)
  have hσK_map : σK.map ((↑) : K → E) = σ :=
    σ.map_comap_subtype_coe_eq_self hK.isClosed.measurableSet hσ
  have hτK_map : τK.map ((↑) : K → E) = τ :=
    τ.map_comap_subtype_coe_eq_self hK.isClosed.measurableSet hτ
  have : IsProbabilityMeasure σK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hσ)
  have : IsProbabilityMeasure τK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hτ)
  let a : E → K → ℝ := fun y x ↦ -f x - (ts.map fun t ↦ t.1 x * t.2 (y - x.val)).sum
  have ha_cont : Continuous (Function.uncurry a) :=
    (f.continuous.neg.comp continuous_snd).sub (continuous_list_sum_martingale ts)
  let ψ : E → ℝ := fun y ↦ sSup (a y '' Set.univ)
  have hψ_cont : Continuous ψ := isCompact_univ.continuous_sSup ha_cont
  have hbdd (y : E) : BddAbove (a y '' Set.univ) :=
    isCompact_univ.bddAbove_image (ha_cont.comp (.prodMk_right y)).continuousOn
  have hψ_conv : ConvexOn ℝ univ ψ := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ r s hr hs hrs ↦
      csSup_le ((Set.univ_nonempty (α := K)).image _) ?_⟩
    rintro _ ⟨x, -, rfl⟩
    have haff : a (r • y₁ + s • y₂) x = r * a y₁ x + s * a y₂ x := by
      simp only [a, list_sum_martingale_affine ts x y₁ y₂ hrs]
      linear_combination f x * hrs
    rw [haff, smul_eq_mul, smul_eq_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd y₁) (mem_image_of_mem _ (mem_univ x))) hr)
      (mul_le_mul_of_nonneg_left (le_csSup (hbdd y₂) (mem_image_of_mem _ (mem_univ x))) hs)
  have h1 : -(∫ x : K, f x ∂σK) ≤ ∫ x, ψ x ∂σ := by
    rw [← integral_neg, ← hσK_map,
      integral_map measurable_subtypeVal.aemeasurable hψ_cont.aestronglyMeasurable]
    refine integral_mono f.continuous.neg.integrable_of_compactSpace
      (hψ_cont.comp continuous_subtypeVal).integrable_of_compactSpace fun x ↦ ?_
    have hax : a x.val x = -f x := by simp [a]
    rw [← hax]
    exact le_csSup (hbdd x.val) (mem_image_of_mem _ (mem_univ x))
  have h2 : ∫ y, ψ y ∂τ ≤ ∫ y : K, u y ∂τK := by
    rw [← hτK_map, integral_map measurable_subtypeVal.aemeasurable hψ_cont.aestronglyMeasurable]
    refine integral_mono (hψ_cont.comp continuous_subtypeVal).integrable_of_compactSpace
      u.continuous.integrable_of_compactSpace fun y ↦
        csSup_le ((Set.univ_nonempty (α := K)).image _) ?_
    rintro _ ⟨x, -, rfl⟩
    dsimp only [a]
    linarith [hpos x y]
  linarith [horder ψ hψ_conv hψ_cont]

/-- Two representations of the same element of `strassenSubspace K` yield the same value of
`∫ f dσK + ∫ u dτK`. -/
private theorem add_integral_eq_of_strassenRepr {K : Set E} (hK : IsCompact K)
    [CompactSpace K] [Nonempty K]
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ)
    {h : C(K × K, ℝ)} {f₁ u₁ f₂ u₂ : C(K, ℝ)} {ts₁ ts₂ : List (C(K, ℝ) × StrongDual ℝ E)}
    (h₁ : StrassenRepr h f₁ u₁ ts₁) (h₂ : StrassenRepr h f₂ u₂ ts₂) :
    ∫ x : K, f₁ x ∂(σ.comap ((↑) : K → E)) + ∫ y : K, u₁ y ∂(τ.comap ((↑) : K → E)) =
      ∫ x : K, f₂ x ∂(σ.comap ((↑) : K → E)) + ∫ y : K, u₂ y ∂(τ.comap ((↑) : K → E)) := by
  let σK : Measure K := σ.comap ((↑) : K → E)
  let τK : Measure K := τ.comap ((↑) : K → E)
  have : IsProbabilityMeasure σK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hσ)
  have : IsProbabilityMeasure τK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hτ)
  have hdiff {a₁ b₁ a₂ b₂ : C(K, ℝ)} {s₁ s₂ : List (C(K, ℝ) × StrongDual ℝ E)}
      (ha : StrassenRepr h a₁ b₁ s₁) (hb : StrassenRepr h a₂ b₂ s₂) :
      0 ≤ ∫ x, (a₁ - a₂) x ∂σK + ∫ y, (b₁ - b₂) y ∂τK :=
    add_integral_nonneg_of_convexOrder hK hσ hτ horder (a₁ - a₂) (b₁ - b₂)
      (s₁ ++ s₂.map fun t ↦ ((-1 : ℝ) • t.1, t.2)) fun x y ↦ by
        have heq := (ha (x, y)).symm.trans (hb (x, y))
        simp only [sub_apply, List.map_append, List.sum_append,
          list_sum_martingale_smul (-1 : ℝ) s₂ x y]
        linarith
  have hle1 := hdiff h₁ h₂
  have hle2 := hdiff h₂ h₁
  simp only [sub_apply,
    integral_sub f₁.continuous.integrable_of_compactSpace f₂.continuous.integrable_of_compactSpace,
    integral_sub f₂.continuous.integrable_of_compactSpace f₁.continuous.integrable_of_compactSpace,
    integral_sub u₁.continuous.integrable_of_compactSpace u₂.continuous.integrable_of_compactSpace,
    integral_sub u₂.continuous.integrable_of_compactSpace u₁.continuous.integrable_of_compactSpace]
    at hle1 hle2
  linarith

/-- Extend the Strassen functional `(f, u, ts) ↦ ∫ f dσK + ∫ u dτK` from `strassenSubspace K` to
a positive linear functional on all of `C(K × K, ℝ)`. -/
private theorem exists_positiveLinearMap_of_convexOrder {K : Set E} (hK : IsCompact K)
    [CompactSpace K] [Nonempty K]
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ L : C(K × K, ℝ) →ₚ[ℝ] ℝ, ∀ (F : C(K × K, ℝ)) (f u : C(K, ℝ))
      (ts : List (C(K, ℝ) × StrongDual ℝ E)), StrassenRepr F f u ts →
        L F = ∫ x : K, f x ∂(σ.comap ((↑) : K → E)) + ∫ y : K, u y ∂(τ.comap ((↑) : K → E)) := by
  let σK : Measure K := σ.comap ((↑) : K → E)
  let τK : Measure K := τ.comap ((↑) : K → E)
  have : IsProbabilityMeasure σK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hσ)
  have : IsProbabilityMeasure τK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hτ)
  let ℓFun (h : strassenSubspace K) : ℝ :=
    ∫ x, h.property.choose x ∂σK + ∫ y, h.property.choose_spec.choose y ∂τK
  have hℓ_eq (h : strassenSubspace K) {f u : C(K, ℝ)} {ts : List (C(K, ℝ) × StrongDual ℝ E)}
      (hh : StrassenRepr h.val f u ts) : ℓFun h = ∫ x, f x ∂σK + ∫ y, u y ∂τK :=
    add_integral_eq_of_strassenRepr hK hσ hτ horder
      h.property.choose_spec.choose_spec.choose_spec hh
  let ℓ : strassenSubspace K →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := ℓFun
      map_add' := fun h₁ h₂ ↦ by
        obtain ⟨f₁, u₁, ts₁, hh₁⟩ := h₁.property
        obtain ⟨f₂, u₂, ts₂, hh₂⟩ := h₂.property
        rw [hℓ_eq (h₁ + h₂) (f := f₁ + f₂) (u := u₁ + u₂) (ts := ts₁ ++ ts₂) (fun p ↦ by
            simp only [Submodule.coe_add, add_apply, hh₁ p, hh₂ p, List.map_append, List.sum_append]
            ring), hℓ_eq _ hh₁, hℓ_eq _ hh₂]
        simp only [add_apply, integral_add (f₁.integrable _) (f₂.integrable _),
          integral_add (u₁.integrable _) (u₂.integrable _)]
        ring
      map_smul' := fun c h ↦ by
        obtain ⟨f, u, ts, hh⟩ := h.property
        rw [hℓ_eq (c • h) (f := c • f) (u := c • u) (ts := ts.map fun t ↦ (c • t.1, t.2))
          (fun p ↦ by
            simp only [SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hh p,
              list_sum_martingale_smul c ts p.1 p.2]
            ring), hℓ_eq _ hh]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul,
          RingHom.id_apply]
        ring }
    (fun h hh ↦ by
      obtain ⟨f, u, ts, hrep⟩ := h.property
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hℓ_eq h hrep]
      exact add_integral_nonneg_of_convexOrder hK hσ hτ horder f u ts fun x y ↦ by
        have hxy : 0 ≤ h.val (x, y) := ContinuousMap.le_def.1 hh (x, y)
        rwa [hrep (x, y)] at hxy)
  have hM_cofinal (F : C(K × K, ℝ)) : ∃ a : strassenSubspace K, F ≤ a :=
    ⟨⟨ContinuousMap.const _ ‖F‖, ContinuousMap.const K ‖F‖, 0, [], fun _ ↦ by simp⟩,
      ContinuousMap.le_def.2 fun p ↦ (le_abs_self _).trans (F.norm_coe_le_norm p)⟩
  obtain ⟨L, hLM, -⟩ := TauCeti.exists_positiveLinearMap_extension_apply_eq_sInf hM_cofinal ℓ 0
  exact ⟨L, fun F f u ts hF ↦ (hLM ⟨F, f, u, ts, hF⟩).trans (hℓ_eq _ hF)⟩

/-- Represent the positive linear extension by a Borel probability measure `γ` on `K × K` with
marginals `σK`, `τK` satisfying the martingale identity. -/
private theorem exists_coupling_on_compact {K : Set E} (hK : IsCompact K)
    [CompactSpace K] [Nonempty K]
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ γ : Measure (K × K), IsProbabilityMeasure γ ∧
      γ.fst = σ.comap ((↑) : K → E) ∧ γ.snd = τ.comap ((↑) : K → E) ∧
      ∀ (g : C(K, ℝ)) (φ : StrongDual ℝ E),
        ∫ p : K × K, g p.1 * φ (p.2.val - p.1.val) ∂γ = 0 := by
  let σK : Measure K := σ.comap ((↑) : K → E)
  let τK : Measure K := τ.comap ((↑) : K → E)
  have : IsProbabilityMeasure σK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hσ)
  have : IsProbabilityMeasure τK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hτ)
  obtain ⟨L, hL_eq⟩ := exists_positiveLinearMap_of_convexOrder hK hσ hτ horder
  have hL1 : L 1 = 1 := by
    rw [hL_eq 1 1 0 [] fun _ ↦ by simp]
    simp
  obtain ⟨γ, hγ_prob, -, hγ⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    L.toLinearMap (by simp [hL1]) fun F hF ↦ map_nonneg L hF
  have hγ_eq (F : C(K × K, ℝ)) : ∫ p, F p ∂γ = L F := by simpa [hL1] using hγ F
  have hfst : γ.fst = σK := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let F : C(K × K, ℝ) := ⟨fun p ↦ f p.1, f.continuous.comp continuous_fst⟩
    calc ∫ x, f x ∂γ.fst
        = ∫ p, F p ∂γ := integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable
      _ = L F := hγ_eq F
      _ = ∫ x, f x ∂σK := by rw [hL_eq F ⟨f, f.continuous⟩ 0 [] fun _ ↦ by simp [F]]; simp [σK]
  have hsnd : γ.snd = τK := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun u ↦ ?_
    let F : C(K × K, ℝ) := ⟨fun p ↦ u p.2, u.continuous.comp continuous_snd⟩
    calc ∫ y, u y ∂γ.snd
        = ∫ p, F p ∂γ := integral_map measurable_snd.aemeasurable u.continuous.aestronglyMeasurable
      _ = L F := hγ_eq F
      _ = ∫ y, u y ∂τK := by rw [hL_eq F 0 ⟨u, u.continuous⟩ [] fun _ ↦ by simp [F]]; simp [τK]
  refine ⟨γ, hγ_prob, hfst, hsnd, fun g φ ↦ ?_⟩
  let F : C(K × K, ℝ) := ⟨fun p ↦ g p.1 * φ (p.2.val - p.1.val),
    (g.continuous.comp continuous_fst).mul
      (φ.continuous.comp ((continuous_subtypeVal.comp continuous_snd).sub
        (continuous_subtypeVal.comp continuous_fst)))⟩
  have hF_int : ∫ p : K × K, g p.1 * φ (p.2.val - p.1.val) ∂γ = ∫ p, F p ∂γ := by
    simp only [F, ContinuousMap.coe_mk]
  rw [hF_int, hγ_eq F, hL_eq F 0 0 [(g, φ)] fun _ ↦ by simp [F]]
  simp

variable [CompleteSpace E]

/-- Disintegrate the coupling on `K × K` and verify the barycentre identity. -/
private theorem exists_dilation_on_compact {K : Set E} (hK : IsCompact K)
    [CompactSpace K] [Nonempty K]
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ κ : Kernel K K, IsMarkovKernel κ ∧
      τ.comap ((↑) : K → E) = κ ∘ₘ σ.comap ((↑) : K → E) ∧
      ∀ᵐ x ∂σ.comap ((↑) : K → E), ∫ y : K, y.val ∂κ x = x.val := by
  let σK : Measure K := σ.comap ((↑) : K → E)
  have : IsProbabilityMeasure σK := (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet
    ).isProbabilityMeasure_comap (by simpa [Subtype.range_coe] using mem_ae_iff.2 hσ)
  obtain ⟨γ, _, hfst, hsnd, hmart⟩ := exists_coupling_on_compact hK hσ hτ horder
  have : CompleteSpace K := hK.isClosed.completeSpace_coe
  have : PolishSpace K := inferInstance
  let κ : Kernel K K := γ.condKernel
  have hdis : σK ⊗ₘ κ = γ := by simpa [hfst] using Measure.disintegrate γ γ.condKernel
  have hcomp : τ.comap ((↑) : K → E) = κ ∘ₘ σK := by
    rw [← hsnd, ← hdis, Measure.snd_compProd]
  let diff : K × K → E := fun p ↦ p.2.val - p.1.val
  have hdiff_cont : Continuous diff :=
    (continuous_subtypeVal.comp continuous_snd).sub (continuous_subtypeVal.comp continuous_fst)
  have hdiff_int : Integrable diff (σK ⊗ₘ κ) := hdis ▸ hdiff_cont.integrable_of_compactSpace
  let f : K → E := fun x ↦ ∫ y : K, (y.val - x.val) ∂κ x
  have hf_int : Integrable f σK := hdiff_int.integral_compProd
  have hf_zero : f =ᵐ[σK] 0 := by
    refine hf_int.ae_eq_zero_of_forall_integral_smul_eq_zero fun g ↦
      SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
    have hgf_int : Integrable (fun x ↦ g x • f x) σK :=
      hf_int.bdd_smul ‖g‖ g.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ g.norm_coe_le_norm x)
    have hprod_int : Integrable (fun p : K × K ↦ g p.1 * φ (p.2.val - p.1.val)) (σK ⊗ₘ κ) :=
      hdis ▸ ((g.continuous.comp continuous_fst).mul
        (φ.continuous.comp hdiff_cont)).integrable_of_compactSpace
    have hdiff_ae : ∀ᵐ x ∂σK, Integrable (fun y : K ↦ y.val - x.val) (κ x) :=
      ((Measure.integrable_compProd_iff hdiff_int.1).1 hdiff_int).1
    rw [← φ.integral_comp_comm hgf_int]
    have heq : (fun x ↦ φ (g x • f x)) =ᵐ[σK]
        fun x ↦ ∫ y : K, g x * φ (y.val - x.val) ∂κ x := by
      filter_upwards [hdiff_ae] with x hx
      rw [map_smul, smul_eq_mul, ← φ.integral_comp_comm hx, ← integral_const_mul]
    rw [integral_congr_ae heq, ← Measure.integral_compProd hprod_int, hdis]
    exact hmart ⟨g, g.continuous⟩ φ
  refine ⟨κ, inferInstance, hcomp, ?_⟩
  filter_upwards [hf_zero] with x hx
  have hsub : ∫ y : K, y.val ∂κ x - x.val = 0 := by
    simpa [f, integral_sub continuous_subtypeVal.integrable_of_compactSpace (integrable_const _)]
      using hx
  exact sub_eq_zero.1 hsub

/-- **Strassen's dilation theorem** for probability measures carried by a compact set. -/
private theorem exists_dilation_of_convexOrder_prob {K : Set E} (hK : IsCompact K)
    {σ τ : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  have hK_ne : K.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hσ
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := hK_ne.to_subtype
  obtain ⟨κ, _, hcomp, hbary⟩ := exists_dilation_on_compact hK hσ hτ horder
  obtain ⟨x₀, hx₀⟩ := hK_ne
  classical
  let p : E → K := fun x ↦ ⟨K.piecewise id (fun _ ↦ x₀) x, by
    by_cases hx : x ∈ K <;> simp [Set.piecewise, hx, hx₀]⟩
  have hp_meas : Measurable p :=
    (measurable_id.piecewise hK.isClosed.measurableSet measurable_const).subtype_mk
  have : IsMarkovKernel (κ.map ((↑) : K → E)) := Kernel.IsMarkovKernel.map κ measurable_subtypeVal
  let D : Kernel E E := (κ.map ((↑) : K → E)).comap p hp_meas
  have hσ_map_p : σ.map p = σ.comap ((↑) : K → E) := by
    have hcomp_id : p ∘ ((↑) : K → E) = id := by ext ⟨x, hx⟩; simp [p, Set.piecewise, hx]
    calc σ.map p
        = ((σ.comap ((↑) : K → E)).map ((↑) : K → E)).map p := by
            rw [σ.map_comap_subtype_coe_eq_self hK.isClosed.measurableSet hσ]
      _ = (σ.comap ((↑) : K → E)).map (p ∘ ((↑) : K → E)) :=
            Measure.map_map hp_meas measurable_subtypeVal
      _ = σ.comap ((↑) : K → E) := by rw [hcomp_id, Measure.map_id]
  have hD_comp : τ = D ∘ₘ σ := by
    have h1 : D ∘ₘ σ = (κ.map ((↑) : K → E)) ∘ₘ (σ.map p) := by
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.bind_apply hs (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hs) hp_meas]
      simp only [D, Kernel.comap_apply]
    rw [h1, hσ_map_p, ← Measure.map_comp _ κ measurable_subtypeVal, ← hcomp,
      τ.map_comap_subtype_coe_eq_self hK.isClosed.measurableSet hτ]
  refine ⟨D, inferInstance, hD_comp, ?_⟩
  let bad := toMeasurable (σ.comap ((↑) : K → E)) {x : K | ∫ y : K, y.val ∂κ x ≠ x.val}
  have hbad_zero : σ (p ⁻¹' bad) = 0 := by
    rw [← Measure.map_apply hp_meas (measurableSet_toMeasurable _ _), hσ_map_p,
      measure_toMeasurable, ← ae_iff]
    exact hbary
  filter_upwards [mem_ae_iff.2 hσ, compl_mem_ae_iff.2 hbad_zero] with s hs hns
  have hps : p s = ⟨s, hs⟩ := Subtype.ext (by simp [p, Set.piecewise, hs])
  dsimp only [D]
  rw [Kernel.comap_apply, hps, Kernel.map_apply _ measurable_subtypeVal,
    (MeasurableEmbedding.subtypeVal hK.isClosed.measurableSet).integral_map]
  by_contra hne
  exact hns (by simpa [hps] using subset_toMeasurable _ _ hne)

/-- **Strassen's dilation theorem.** Let `σ` and `τ` be finite Borel measures carried by a compact
subset `K` of a real Banach space `E`. If `∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ` for every continuous convex
function `ψ : E → ℝ`, then there exists a Markov kernel `D : Kernel E E` such that `τ = D ∘ₘ σ`
and `∫ x, x ∂D s = s` for `σ`-almost every `s`. -/
theorem exists_dilation_of_convexOrder {K : Set E} (hK : IsCompact K) {σ τ : Measure E}
    [IsFiniteMeasure σ] [IsFiniteMeasure τ] (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  have hmass : σ univ = τ univ := by
    have h1 := horder (fun _ ↦ 1) (convexOn_const 1 convex_univ) continuous_const
    have h2 := horder (fun _ ↦ -1) (convexOn_const (-1) convex_univ) continuous_const
    simp only [integral_const, smul_eq_mul, mul_one, mul_neg] at h1 h2
    have hreal : σ.real univ = τ.real univ := le_antisymm h1 (by linarith)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ univ) (measure_ne_top τ univ)).1 hreal
  by_cases h0 : σ = 0
  · have hτ0 : τ = 0 := Measure.measure_univ_eq_zero.1 (by rw [← hmass, h0]; simp)
    exact ⟨Kernel.id, inferInstance, by simp [h0, hτ0], by simp [h0]⟩
  · have hσ_ne : σ univ ≠ 0 := mt Measure.measure_univ_eq_zero.1 h0
    have hτ_ne : τ univ ≠ 0 := hmass ▸ hσ_ne
    let σ' : Measure E := (σ univ)⁻¹ • σ
    let τ' : Measure E := (τ univ)⁻¹ • τ
    have : IsProbabilityMeasure σ' :=
      ⟨by simp [σ', ENNReal.inv_mul_cancel hσ_ne (measure_ne_top σ univ)]⟩
    have : IsProbabilityMeasure τ' :=
      ⟨by simp [τ', ENNReal.inv_mul_cancel hτ_ne (measure_ne_top τ univ)]⟩
    have horder' : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
        ∫ x, ψ x ∂σ' ≤ ∫ x, ψ x ∂τ' := fun ψ hψ hψc ↦ by
      simp only [σ', τ', integral_smul_measure, hmass, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (horder ψ hψ hψc) ENNReal.toReal_nonneg
    obtain ⟨D, hD_markov, hD_comp, hD_bary⟩ :=
      exists_dilation_of_convexOrder_prob hK (by simp [σ', hσ]) (by simp [τ', hτ]) horder'
    refine ⟨D, hD_markov, ?_, ?_⟩
    · have h1 := congrArg (fun m : Measure E ↦ σ univ • m) hD_comp
      rw [← Measure.comp_smul] at h1
      simpa [σ', τ', hmass, smul_smul, ENNReal.mul_inv_cancel hτ_ne (measure_ne_top τ univ)]
        using h1
    · have hc0 : (σ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top σ univ)
      rw [ae_iff] at hD_bary ⊢
      simpa [σ', hc0] using hD_bary

/-- **Strassen's dilation theorem (equivalence form).** For finite Borel measures `σ` and `τ`
carried by a compact subset `K` of a real Banach space `E`, `∫ ψ dσ ≤ ∫ ψ dτ` holds for every
continuous convex function `ψ : E → ℝ` if and only if `τ = D ∘ₘ σ` for a Markov kernel `D`
whose barycentre is `s` for `σ`-almost every `s`. -/
theorem forall_convexOn_integral_le_iff_exists_dilation {K : Set E} (hK : IsCompact K)
    {σ τ : Measure E} [IsFiniteMeasure σ] [IsFiniteMeasure τ] (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0) :
    (∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) ↔
      ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  refine ⟨exists_dilation_of_convexOrder hK hσ hτ, ?_⟩
  rintro ⟨D, _, rfl, hD_bary⟩ ψ hψ hψc
  have hid : Integrable id (D ∘ₘ σ) := by
    have h := continuous_id.continuousOn.integrableOn_compact hK (μ := D ∘ₘ σ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hτ)] at h
  have hψσ : Integrable ψ σ := by
    have h := hψc.continuousOn.integrableOn_compact hK (μ := σ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσ)] at h
  have hψD : Integrable ψ (D ∘ₘ σ) := by
    have h := hψc.continuousOn.integrableOn_compact hK (μ := D ∘ₘ σ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hτ)] at h
  exact integral_le_of_dilation isClosed_univ (by simp) hD_bary hψ hψc.continuousOn hid hψσ hψD

end Dilation

end TauCeti
