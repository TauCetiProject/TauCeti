/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Convex.Cone.Extension
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Strassen's dilation theorem

Let `E` be a finite-dimensional real normed space and let `K ⊆ E` be compact. Suppose `σ` and `τ`
are Borel probability measures carried by `K` that are ordered in the convex order:
`∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ` for every continuous convex function `ψ : E → ℝ`. Then there is a
Markov kernel `D : Kernel E E` concentrated on `K` (a *dilation*) such that `τ = D ∘ₘ σ` and
`∫ x, x ∂D s = s` for `σ`-almost every `s`.

The proof follows the Hahn–Banach argument on `C(K × K, ℝ)`. Writing `M` for the subspace spanned
by the functions `(x, y) ↦ g x * (ℓ y - ℓ x)` with `g ∈ C(K, ℝ)` and `ℓ ∈ E⋆`, the functional
`p F = inf {∫ g dσ | ∃ m ∈ M, ∀ x y ∈ K, F (x, y) ≤ g x + m (x, y)}` is sublinear on
`C(K × K, ℝ)`. For `h ∈ C(K, ℝ)` and any upper bound `h y ≤ g x + m (x, y)`, compactness of `K`
gives finitely many affine functions `aᵢ ≥ h` on `K` whose pointwise minimum stays below `g + ε`
on `K`; applying the convex order to the continuous convex function `maxᵢ (-aᵢ)` yields
`∫ h dτ ≤ p (h ∘ Prod.snd)`. Hahn–Banach extends `h ∘ Prod.snd ↦ ∫ h dτ` below `p` to a positive
linear functional on `C(K × K, ℝ)` with marginals `σ` and `τ` that vanishes on `M`. The
Riesz–Markov–Kakutani theorem represents it as a probability measure `ρ` on `K × K`, and
disintegrating `ρ` along its first coordinate gives the dilation kernel.

Note that `K` need not be convex: the convex functions used in the separation step are finite
maxima of continuous affine functions defined on all of `E`, and the constructed kernel sends
every point to a measure carried by `K` itself.

## Main results

* `TauCeti.exists_dilation_of_convexOrder`: Strassen's dilation theorem for probability measures
  carried by a compact subset of a finite-dimensional real normed space.

## References

* V. Strassen, *The existence of probability measures with given marginals*, Ann. Math. Statist.
  36 (1965), 423–439, Theorem 8.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Theorem 7.A.1, p. 324.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace TauCeti

section StrassenHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- A generator `(x, y) ↦ g x * (ℓ y - ℓ x)` of the space of martingale test functions on
`K × K`. -/
private def martingaleTerm (g : C(K, ℝ)) (ℓ : StrongDual ℝ E) : C(K × K, ℝ) :=
  ⟨fun p ↦ g p.1 * (ℓ (p.2 : E) - ℓ (p.1 : E)), by fun_prop⟩

/-- The linear subspace of `C(K × K, ℝ)` spanned by functions `(x, y) ↦ g x * (ℓ y - ℓ x)` with
`g ∈ C(K, ℝ)` and `ℓ ∈ E⋆`. -/
private def martingaleSubspace (K : Set E) : Submodule ℝ C(K × K, ℝ) :=
  Submodule.span ℝ {m | ∃ (g : C(K, ℝ)) (ℓ : StrongDual ℝ E), m = martingaleTerm g ℓ}

/-- Every function in `martingaleSubspace K` vanishes on the diagonal. -/
private lemma martingaleSubspace_diag_eq_zero {m : C(K × K, ℝ)}
    (hm : m ∈ martingaleSubspace K) (x : K) : m (x, x) = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    rcases hm with ⟨g, ℓ, rfl⟩
    simp [martingaleTerm]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ h => simp [h]

/-- Every `m ∈ martingaleSubspace K` extends in its second variable to a jointly continuous family
of real affine functions on `E`. -/
private lemma exists_continuous_affineMap_eq {m : C(K × K, ℝ)}
    (hm : m ∈ martingaleSubspace K) :
    ∃ a : K → E →ᵃ[ℝ] ℝ, Continuous (fun p : K × E ↦ a p.1 p.2) ∧
      ∀ x y : K, a x (y : E) = m (x, y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    rcases hm with ⟨g, ℓ, rfl⟩
    refine ⟨fun x ↦ g x • (ℓ.toAffineMap - AffineMap.const ℝ E (ℓ (x : E))), ?_, fun x y ↦ ?_⟩
    · simp only [FunLike.coe_smul, FunLike.coe_sub, LinearMap.coe_toAffineMap,
        ContinuousLinearMap.coe_coe, AffineMap.const_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      fun_prop
    · simp [martingaleTerm]
  | zero => exact ⟨fun _ ↦ 0, continuous_const, fun _ _ ↦ by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    rcases h₁ with ⟨a₁, hc₁, heq₁⟩
    rcases h₂ with ⟨a₂, hc₂, heq₂⟩
    refine ⟨fun x ↦ a₁ x + a₂ x, ?_, fun x y ↦ by simp [heq₁, heq₂]⟩
    simp only [FunLike.coe_add, Pi.add_apply]
    exact hc₁.add hc₂
  | smul c _ _ h =>
    rcases h with ⟨a, hc, heq⟩
    refine ⟨fun x ↦ c • a x, ?_, fun x y ↦ by simp [heq]⟩
    simp only [FunLike.coe_smul, Pi.smul_apply]
    exact hc.const_smul c

/-- The set of integrals `∫ g ∂σK` for continuous functions `g : K → ℝ` such that `F (x, y)` is
bounded above by `g x + m (x, y)` for some `m ∈ martingaleSubspace K`. -/
private def strassenUpperBounds [MeasurableSpace E] (σK : Measure K) (F : C(K × K, ℝ)) :
    Set ℝ :=
  {r | ∃ (g : C(K, ℝ)) (m : C(K × K, ℝ)), m ∈ martingaleSubspace K ∧
    (∀ x y : K, F (x, y) ≤ g x + m (x, y)) ∧ r = ∫ x, g x ∂σK}

/-- The sublinear functional driving the Hahn–Banach step of Strassen's dilation theorem. -/
private def strassenSublinear [MeasurableSpace E] (σK : Measure K) (F : C(K × K, ℝ)) : ℝ :=
  sInf (strassenUpperBounds σK F)

private lemma strassenUpperBounds_nonempty [CompactSpace K] [MeasurableSpace E]
    (σK : Measure K) (F : C(K × K, ℝ)) : (strassenUpperBounds σK F).Nonempty :=
  ⟨∫ _ : K, ‖F‖ ∂σK, ContinuousMap.const K ‖F‖, 0, Submodule.zero_mem _,
    fun x y ↦ by
      simpa [Real.norm_eq_abs] using (le_abs_self (F (x, y))).trans (F.norm_coe_le_norm (x, y)),
    rfl⟩

private lemma strassenUpperBounds_bddBelow [CompactSpace K] [MeasurableSpace E]
    [OpensMeasurableSpace E] (σK : Measure K) [IsFiniteMeasure σK] (F : C(K × K, ℝ)) :
    BddBelow (strassenUpperBounds σK F) := by
  refine ⟨∫ x : K, F (x, x) ∂σK, ?_⟩
  rintro r ⟨g, m, hm, hle, rfl⟩
  have hdiag (x : K) : F (x, x) ≤ g x := by
    have := hle x x
    rwa [martingaleSubspace_diag_eq_zero hm x, add_zero] at this
  exact integral_mono (F.continuous.comp (continuous_id.prodMk continuous_id) :
      Continuous fun x : K ↦ F (x, x)).integrable_of_compactSpace
    g.continuous.integrable_of_compactSpace hdiag

private lemma strassenSublinear_le_integral [CompactSpace K] [MeasurableSpace E]
    [OpensMeasurableSpace E] {σK : Measure K} [IsFiniteMeasure σK] {F : C(K × K, ℝ)}
    {g : C(K, ℝ)} {m : C(K × K, ℝ)} (hm : m ∈ martingaleSubspace K)
    (hle : ∀ x y : K, F (x, y) ≤ g x + m (x, y)) :
    strassenSublinear σK F ≤ ∫ x, g x ∂σK :=
  csInf_le (strassenUpperBounds_bddBelow σK F) ⟨g, m, hm, hle, rfl⟩

private lemma strassenSublinear_smul_le [CompactSpace K] [MeasurableSpace E]
    [OpensMeasurableSpace E] (σK : Measure K) [IsFiniteMeasure σK] {c : ℝ} (hc : 0 < c)
    (F : C(K × K, ℝ)) :
    strassenSublinear σK (c • F) ≤ c * strassenSublinear σK F := by
  have hdiv : c⁻¹ * strassenSublinear σK (c • F) ≤ strassenSublinear σK F := by
    refine le_csInf (strassenUpperBounds_nonempty σK F) ?_
    rintro r ⟨g, m, hm, hle, rfl⟩
    have hsmul : strassenSublinear σK (c • F) ≤ c * ∫ x, g x ∂σK := by
      have := strassenSublinear_le_integral (σK := σK) (F := c • F) (g := c • g) (m := c • m)
        (Submodule.smul_mem _ c hm) fun x y ↦ by
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          nlinarith [hle x y]
      simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul] using this
    exact (mul_le_mul_of_nonneg_left hsmul (inv_nonneg.2 hc.le)).trans_eq
      (inv_mul_cancel_left₀ hc.ne' _)
  calc strassenSublinear σK (c • F)
      = c * (c⁻¹ * strassenSublinear σK (c • F)) := (mul_inv_cancel_left₀ hc.ne' _).symm
    _ ≤ c * strassenSublinear σK F := mul_le_mul_of_nonneg_left hdiv hc.le

private lemma strassenSublinear_smul [CompactSpace K] [MeasurableSpace E]
    [OpensMeasurableSpace E] (σK : Measure K) [IsFiniteMeasure σK] (c : ℝ) (hc : 0 < c)
    (F : C(K × K, ℝ)) :
    strassenSublinear σK (c • F) = c * strassenSublinear σK F := by
  refine le_antisymm (strassenSublinear_smul_le σK hc F) ?_
  have h := strassenSublinear_smul_le σK (inv_pos.2 hc) (c • F)
  rw [inv_smul_smul₀ hc.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hc.le).trans_eq (mul_inv_cancel_left₀ hc.ne' _)

private lemma strassenSublinear_add_le [CompactSpace K] [MeasurableSpace E]
    [OpensMeasurableSpace E] (σK : Measure K) [IsFiniteMeasure σK] (F₁ F₂ : C(K × K, ℝ)) :
    strassenSublinear σK (F₁ + F₂) ≤ strassenSublinear σK F₁ + strassenSublinear σK F₂ := by
  have h₁ : ∀ r₁ ∈ strassenUpperBounds σK F₁,
      strassenSublinear σK (F₁ + F₂) - r₁ ≤ strassenSublinear σK F₂ := by
    rintro r₁ ⟨g₁, m₁, hm₁, hle₁, rfl⟩
    refine le_csInf (strassenUpperBounds_nonempty σK F₂) ?_
    rintro r₂ ⟨g₂, m₂, hm₂, hle₂, rfl⟩
    have hsum : strassenSublinear σK (F₁ + F₂) ≤ ∫ x, g₁ x ∂σK + ∫ x, g₂ x ∂σK := by
      have := strassenSublinear_le_integral (σK := σK) (F := F₁ + F₂) (g := g₁ + g₂)
        (m := m₁ + m₂) (Submodule.add_mem _ hm₁ hm₂) fun x y ↦ by
          simp only [FunLike.coe_add, Pi.add_apply]
          linarith [hle₁ x y, hle₂ x y]
      simpa only [FunLike.coe_add, Pi.add_apply,
        integral_add g₁.continuous.integrable_of_compactSpace
          g₂.continuous.integrable_of_compactSpace] using this
    linarith
  have h₂ : strassenSublinear σK (F₁ + F₂) - strassenSublinear σK F₂ ≤
      strassenSublinear σK F₁ :=
    le_csInf (strassenUpperBounds_nonempty σK F₁) fun r₁ hr₁ ↦ by linarith [h₁ r₁ hr₁]
  linarith

/-- For `h, g ∈ C(K, ℝ)` and a jointly continuous family `a : K → E →ᵃ[ℝ] ℝ` with `a x x = 0`
and `h y ≤ g x + a x y`, compactness of `K` produces a continuous convex `φ : E → ℝ` with
`h y ≤ -φ y ≤ g y + ε` for every `y ∈ K`. -/
private lemma exists_convex_continuous_sandwich [CompactSpace K] [Nonempty K]
    {g h : C(K, ℝ)} {a : K → E →ᵃ[ℝ] ℝ} (ha_cont : Continuous fun p : K × E ↦ a p.1 p.2)
    (ha_diag : ∀ x : K, a x (x : E) = 0) (hle : ∀ x y : K, h y ≤ g x + a x (y : E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Continuous φ ∧
      (∀ y : K, h y ≤ -φ (y : E)) ∧ ∀ z : K, -φ (z : E) ≤ g z + ε := by
  let V : K → Set K := fun x ↦ {z : K | g x + a x (z : E) < g z + ε}
  have hVopen (x : K) : IsOpen (V x) := isOpen_lt
    (continuous_const.add (ha_cont.comp (continuous_const.prodMk continuous_subtypeVal)))
    (g.continuous.add continuous_const)
  have hcov : (univ : Set K) ⊆ ⋃ x : K, V x := fun x _ ↦
    mem_iUnion.2 ⟨x, by simp only [V, mem_ofPred_eq, ha_diag, add_zero]; linarith⟩
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover V hVopen hcov
  have ht : t.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty K›
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.1 (ht_cov (mem_univ x₀))
    exact ⟨x, hx⟩
  refine ⟨fun z ↦ t.sup' ht (fun x ↦ -(g x + a x z)), ?_, ?_, ?_, ?_⟩
  · have hconv_pt (x : K) : ConvexOn ℝ univ (fun z ↦ -(g x + a x z)) := by
      have h : ⇑(-(AffineMap.const ℝ E (g x) + a x)) = fun z ↦ -(g x + a x z) := by
        ext z
        simp only [FunLike.coe_neg, FunLike.coe_add, AffineMap.const_apply, Pi.neg_apply,
          Pi.add_apply]
      exact h ▸ (-(AffineMap.const ℝ E (g x) + a x)).convexOn convex_univ
    have hsup : ConvexOn ℝ univ (t.sup' ht fun x z ↦ -(g x + a x z)) :=
      Finset.sup'_induction ht (fun x z ↦ -(g x + a x z)) (fun _ h₁ _ h₂ ↦ h₁.sup h₂)
        fun x _ ↦ hconv_pt x
    have hfun : (t.sup' ht fun x z ↦ -(g x + a x z)) = fun z ↦ t.sup' ht (fun x ↦ -(g x + a x z)) :=
      funext fun z ↦ Finset.sup'_apply ht _ z
    exact hfun ▸ hsup
  · exact Continuous.finset_sup'_apply ht fun x _ ↦
      (continuous_const.add (ha_cont.comp (continuous_const.prodMk continuous_id))).neg
  · intro y
    exact le_neg.2 (Finset.sup'_le ht _ fun x _ ↦ neg_le_neg (hle x y))
  · intro z
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht_cov (mem_univ z))
    have hle_φ : -(g x + a x (z : E)) ≤ t.sup' ht (fun w ↦ -(g w + a w (z : E))) :=
      Finset.le_sup' (fun w ↦ -(g w + a w (z : E))) hxt
    simp only [V, mem_ofPred_eq] at hzx
    linarith

/-- Key inequality of Strassen's proof: under the convex order, `∫ h dτK` is bounded above by
`strassenSublinear σK (h.comp ContinuousMap.snd)` for every continuous `h : K → ℝ`. -/
private lemma integral_le_strassenSublinear [MeasurableSpace E] [BorelSpace E]
    (hK : IsCompact K) {σK τK : Measure K} [IsProbabilityMeasure σK] [IsProbabilityMeasure τK]
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : K, ψ (x : E) ∂σK ≤ ∫ x : K, ψ (x : E) ∂τK)
    (h : C(K, ℝ)) :
    ∫ y : K, h y ∂τK ≤ strassenSublinear σK (h.comp ContinuousMap.snd) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := nonempty_of_isProbabilityMeasure σK
  refine le_csInf (strassenUpperBounds_nonempty σK (h.comp ContinuousMap.snd)) ?_
  rintro r ⟨g, m, hm, hle, rfl⟩
  obtain ⟨a, ha_cont, ha_eq⟩ := exists_continuous_affineMap_eq hm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨φ, hφ_conv, hφ_cont, hlow, hupp⟩ := exists_convex_continuous_sandwich ha_cont
    (fun x ↦ (ha_eq x x).trans (martingaleSubspace_diag_eq_zero hm x))
    (fun x y ↦ by
      simpa only [ContinuousMap.comp_apply, ContinuousMap.snd_apply, ← ha_eq x y] using hle x y) hε
  have hφσ := (hφ_cont.comp continuous_subtypeVal).integrable_of_compactSpace (μ := σK)
  have hφτ := (hφ_cont.comp continuous_subtypeVal).integrable_of_compactSpace (μ := τK)
  calc ∫ y : K, h y ∂τK
      ≤ ∫ y : K, -φ (y : E) ∂τK := integral_mono h.continuous.integrable_of_compactSpace
        hφτ.neg hlow
    _ = -∫ y : K, φ (y : E) ∂τK := integral_neg _
    _ ≤ -∫ x : K, φ (x : E) ∂σK := neg_le_neg (horder φ hφ_conv hφ_cont)
    _ = ∫ x : K, -φ (x : E) ∂σK := (integral_neg _).symm
    _ ≤ ∫ x : K, (g x + ε) ∂σK := integral_mono hφσ.neg
        (g.continuous.integrable_of_compactSpace.add (integrable_const _)) hupp
    _ = ∫ x : K, g x ∂σK + ε := by
        rw [integral_add g.continuous.integrable_of_compactSpace (integrable_const _),
          integral_const, probReal_univ, one_smul]

/-- Properties of any linear functional dominated by `strassenSublinear σK`. -/
private lemma linearMap_properties_of_le_strassenSublinear [CompactSpace K] [MeasurableSpace E]
    [OpensMeasurableSpace E] {σK : Measure K} [IsFiniteMeasure σK] {Λ : C(K × K, ℝ) →ₗ[ℝ] ℝ}
    (hΛ_le : ∀ F, Λ F ≤ strassenSublinear σK F) :
    (∀ F, 0 ≤ F → 0 ≤ Λ F) ∧
      (∀ g : C(K, ℝ), Λ (g.comp ContinuousMap.fst) = ∫ x, g x ∂σK) ∧
      (∀ (g : C(K, ℝ)) (ℓ : StrongDual ℝ E), Λ (martingaleTerm g ℓ) = 0) := by
  refine ⟨fun F hF ↦ ?_, fun g ↦ ?_, fun g ℓ ↦ ?_⟩
  · have hneg : strassenSublinear σK (-F) ≤ 0 := by
      have := strassenSublinear_le_integral (σK := σK) (F := -F) (g := 0) (m := 0)
        (Submodule.zero_mem _) fun x y ↦ by
          simp only [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_zero, Pi.zero_apply, add_zero,
            neg_nonpos]
          exact hF (x, y)
      simpa using this
    linarith [show -Λ F ≤ 0 by simpa [map_neg] using (hΛ_le (-F)).trans hneg]
  · have h1 : Λ (g.comp ContinuousMap.fst) ≤ ∫ x, g x ∂σK :=
      (hΛ_le _).trans (strassenSublinear_le_integral (Submodule.zero_mem _) fun x y ↦ by simp)
    have h2 : Λ (-(g.comp ContinuousMap.fst)) ≤ ∫ x, (-g) x ∂σK :=
      (hΛ_le _).trans (strassenSublinear_le_integral (Submodule.zero_mem _) fun x y ↦ by simp)
    simp only [map_neg, FunLike.coe_neg, Pi.neg_apply, integral_neg] at h2
    linarith
  · have hmem : martingaleTerm g ℓ ∈ martingaleSubspace K := Submodule.subset_span ⟨g, ℓ, rfl⟩
    have h1 : Λ (martingaleTerm g ℓ) ≤ 0 := by
      have := (hΛ_le _).trans (strassenSublinear_le_integral (g := 0) hmem fun x y ↦ by
        simp only [FunLike.coe_zero, Pi.zero_apply, zero_add]; exact le_rfl)
      simpa using this
    have h2 : Λ (-martingaleTerm g ℓ) ≤ 0 := by
      have := (hΛ_le _).trans (strassenSublinear_le_integral (g := 0)
        (Submodule.neg_mem _ hmem) fun x y ↦ by
          simp only [FunLike.coe_zero, Pi.zero_apply, zero_add]; exact le_rfl)
      simpa using this
    rw [map_neg] at h2
    linarith

/-- The Hahn–Banach functional on `C(K × K, ℝ)` with marginals `σK`, `τK` that vanishes on
`martingaleSubspace K`. -/
private lemma exists_positive_linearMap_marginals [MeasurableSpace E] [BorelSpace E]
    (hK : IsCompact K) {σK τK : Measure K} [IsProbabilityMeasure σK] [IsProbabilityMeasure τK]
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : K, ψ (x : E) ∂σK ≤ ∫ x : K, ψ (x : E) ∂τK) :
    ∃ Λ : C(K × K, ℝ) →ₗ[ℝ] ℝ,
      (∀ F, 0 ≤ F → 0 ≤ Λ F) ∧
      (∀ g : C(K, ℝ), Λ (g.comp ContinuousMap.fst) = ∫ x, g x ∂σK) ∧
      (∀ h : C(K, ℝ), Λ (h.comp ContinuousMap.snd) = ∫ y, h y ∂τK) ∧
      (∀ (g : C(K, ℝ)) (ℓ : StrongDual ℝ E), Λ (martingaleTerm g ℓ) = 0) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let sndMap : C(K, ℝ) →ₗ[ℝ] C(K × K, ℝ) :=
    (ContinuousMap.compRightAlgHom ℝ ℝ (ContinuousMap.snd : C(K × K, K))).toLinearMap
  let intτ : C(K, ℝ) →ₗ[ℝ] ℝ := (ContinuousMap.integralPositiveLinearMap (𝕜 := ℝ) τK).toLinearMap
  obtain ⟨Λ, hΛ_le, hΛA⟩ := exists_linearMap_le_sublinear_comp_eq sndMap (strassenSublinear σK)
    (fun c hc F ↦ strassenSublinear_smul σK c hc F) (strassenSublinear_add_le σK) intτ
    fun h ↦ by
      simp only [intτ, sndMap, PositiveLinearMap.coe_toLinearMap,
        ContinuousMap.integralPositiveLinearMap_apply, AlgHom.toLinearMap_apply,
        ContinuousMap.compRightAlgHom_apply]
      exact integral_le_strassenSublinear hK horder h
  obtain ⟨hpos, hfst, hmart⟩ := linearMap_properties_of_le_strassenSublinear hΛ_le
  refine ⟨Λ, hpos, hfst, fun h ↦ ?_, hmart⟩
  simpa only [sndMap, intτ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ContinuousMap.compRightAlgHom_apply, PositiveLinearMap.coe_toLinearMap,
    ContinuousMap.integralPositiveLinearMap_apply] using LinearMap.congr_fun hΛA h

/-- If the integrals of `martingaleTerm g ℓ` against `σK ⊗ₘ DK` vanish for all continuous `g`
and `ℓ ∈ E⋆`, then `DK x` has barycentre `x` for `σK`-a.e. `x`. -/
private lemma ae_integral_eq_of_forall_integral_martingaleTerm_eq_zero
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompactSpace K]
    {σK : Measure K} [IsProbabilityMeasure σK] {DK : Kernel K K} [IsMarkovKernel DK]
    (hvanish : ∀ (g : C(K, ℝ)) (ℓ : StrongDual ℝ E),
      ∫ p : K × K, martingaleTerm g ℓ p ∂(σK ⊗ₘ DK) = 0) :
    ∀ᵐ x ∂σK, ∫ y : K, (y : E) ∂DK x = (x : E) := by
  have hdual (ℓ : StrongDual ℝ E) :
      ∀ᵐ x ∂σK, ℓ (∫ y : K, (y : E) ∂DK x) = ℓ (x : E) := by
    have hℓ_cont : Continuous fun y : K ↦ ℓ (y : E) := ℓ.continuous.comp continuous_subtypeVal
    let f : K → ℝ := fun x ↦ (∫ y : K, ℓ (y : E) ∂DK x) - ℓ (x : E)
    have hf_meas : AEStronglyMeasurable f σK :=
      ((hℓ_cont.stronglyMeasurable.comp_snd).integral_kernel_prod_right'.sub
        hℓ_cont.stronglyMeasurable).aestronglyMeasurable
    have hf_int : Integrable f σK := by
      obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (univ : Set K)).exists_bound_of_continuousOn
        hℓ_cont.continuousOn
      refine Integrable.of_bound hf_meas (2 * C) (ae_of_all _ fun x ↦ ?_)
      have h1 : ‖∫ y : K, ℓ (y : E) ∂DK x‖ ≤ C := by
        simpa using norm_integral_le_of_norm_le_const (μ := DK x)
          (ae_of_all _ fun y ↦ hC y (mem_univ y))
      linarith [norm_sub_le (∫ y : K, ℓ (y : E) ∂DK x) (ℓ (x : E)), hC x (mem_univ x)]
    have hf_zero : f =ᵐ[σK] 0 := hf_int.ae_eq_zero_of_forall_integral_smul_eq_zero fun g ↦ by
      have hmt : Integrable (martingaleTerm g.toContinuousMap ℓ) (σK ⊗ₘ DK) :=
        (martingaleTerm g.toContinuousMap ℓ).continuous.integrable_of_compactSpace
      have hinner (x : K) :
          ∫ y : K, martingaleTerm g.toContinuousMap ℓ (x, y) ∂DK x = g x * f x := by
        simp only [martingaleTerm, ContinuousMap.coe_mk,
          BoundedContinuousFunction.coe_toContinuousMap, f]
        rw [integral_const_mul,
          integral_sub (hℓ_cont.integrable_of_compactSpace (μ := DK x)) (integrable_const _),
          integral_const, probReal_univ, one_smul]
      calc ∫ x : K, g x • f x ∂σK
          = ∫ x : K, ∫ y : K, martingaleTerm g.toContinuousMap ℓ (x, y) ∂DK x ∂σK :=
              integral_congr_ae (ae_of_all _ fun x ↦ by
                simpa only [smul_eq_mul] using (hinner x).symm)
        _ = ∫ p : K × K, martingaleTerm g.toContinuousMap ℓ p ∂(σK ⊗ₘ DK) :=
              (Measure.integral_compProd hmt).symm
        _ = 0 := hvanish g.toContinuousMap ℓ
    filter_upwards [hf_zero] with x hx
    rw [← ℓ.integral_comp_comm
      ((continuous_subtypeVal : Continuous (Subtype.val : K → E)).integrable_of_compactSpace
        (μ := DK x))]
    exact sub_eq_zero.1 hx
  let b := Module.finBasis ℝ E
  filter_upwards [ae_all_iff.2 fun i ↦ hdual (b.coord i).toContinuousLinearMap] with x hx
  exact b.ext_elem fun i ↦ hx i

/-- On a compact subset `K` of a finite-dimensional real normed space, probability measures `σK`
and `τK` satisfying the convex order are linked by a Markov kernel `DK : Kernel K K` with
`τK = DK ∘ₘ σK` and barycentre `∫ y, (y : E) ∂DK x = (x : E)` for `σK`-a.e. `x`. -/
private lemma exists_dilation_of_convexOrder_compact [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hK : IsCompact K)
    {σK τK : Measure K} [IsProbabilityMeasure σK] [IsProbabilityMeasure τK]
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ →
      ∫ x : K, ψ (x : E) ∂σK ≤ ∫ x : K, ψ (x : E) ∂τK) :
    ∃ DK : Kernel K K, IsMarkovKernel DK ∧ τK = DK ∘ₘ σK ∧
      ∀ᵐ x ∂σK, ∫ y : K, (y : E) ∂DK x = (x : E) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : PolishSpace K := hK.isClosed.polishSpace
  have : Nonempty K := nonempty_of_isProbabilityMeasure σK
  obtain ⟨Λ, hΛ_pos, hΛ_fst, hΛ_snd, hΛ_mart⟩ := exists_positive_linearMap_marginals hK horder
  have hΛ1 : Λ 1 = 1 := by
    have h1eq : (1 : C(K, ℝ)).comp (ContinuousMap.snd : C(K × K, K)) = 1 := by ext; simp
    rw [← h1eq, hΛ_snd 1]
    simp
  obtain ⟨ρ, _, -, hρ'⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div Λ
    (by rw [hΛ1]; exact one_pos) hΛ_pos
  have hρ (F : C(K × K, ℝ)) : ∫ p, F p ∂ρ = Λ F := by simpa [hΛ1] using hρ' F
  have hρ_fst : ρ.fst = σK := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    rw [Measure.fst, integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]
    simpa only [ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      BoundedContinuousFunction.coe_toContinuousMap] using
      (hρ (g.toContinuousMap.comp ContinuousMap.fst)).trans (hΛ_fst g.toContinuousMap)
  have hρ_snd : ρ.snd = τK := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ ?_
    rw [Measure.snd, integral_map measurable_snd.aemeasurable h.continuous.aestronglyMeasurable]
    simpa only [ContinuousMap.comp_apply, ContinuousMap.snd_apply,
      BoundedContinuousFunction.coe_toContinuousMap] using
      (hρ (h.toContinuousMap.comp ContinuousMap.snd)).trans (hΛ_snd h.toContinuousMap)
  let DK : Kernel K K := ρ.condKernel
  have hcomp : σK ⊗ₘ DK = ρ := by
    rw [← hρ_fst]
    exact ρ.disintegrate ρ.condKernel
  refine ⟨DK, inferInstance, ?_, ae_integral_eq_of_forall_integral_martingaleTerm_eq_zero
    fun g ℓ ↦ by rw [hcomp, hρ, hΛ_mart]⟩
  rw [← hρ_snd, ← hcomp, Measure.snd_compProd]

/-- Lifts a dilation kernel `DK : Kernel K K` on a measurable subset `K ⊆ E` to a Markov kernel
`D : Kernel E E` concentrated on `K` along a measurable retraction onto `K`. -/
private lemma exists_dilation_of_subtype_dilation [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    (hKm : MeasurableSet K) {σ τ : Measure E} (hσ : σ Kᶜ = 0)
    {σK τK : Measure K} (hσ_map : σK.map Subtype.val = σ) (hτ_map : τK.map Subtype.val = τ)
    {k₀ : E} (hk₀ : k₀ ∈ K) (DK : Kernel K K) [IsMarkovKernel DK] (hτK : τK = DK ∘ₘ σK)
    (hbar : ∀ᵐ x ∂σK, ∫ y : K, (y : E) ∂DK x = (x : E)) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧
      (∀ s, D s Kᶜ = 0) ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  classical
  let r : E → K := fun s ↦ if hs : s ∈ K then ⟨s, hs⟩ else ⟨k₀, hk₀⟩
  have hr : Measurable r := by
    have hval : (fun s : E ↦ (r s : E)) = fun s ↦ if s ∈ K then s else k₀ := by
      ext s; by_cases hs : s ∈ K <;> simp [r, hs]
    exact (hval ▸ Measurable.ite hKm measurable_id measurable_const).subtype_mk
  let D : Kernel E E := (DK.map Subtype.val).comap r hr
  have : IsMarkovKernel (DK.map Subtype.val) := Kernel.IsMarkovKernel.map DK measurable_subtypeVal
  have hD_apply (s : E) : D s = (DK (r s)).map Subtype.val := by
    rw [Kernel.comap_apply, Kernel.map_apply _ measurable_subtypeVal]
  have hσ_r : σ.map r = σK := by
    rw [← hσ_map, Measure.map_map hr measurable_subtypeVal]
    convert Measure.map_id (μ := σK) using 2
    ext x
    simp [r]
  have hcomap : D ∘ₘ σ = (DK.map Subtype.val) ∘ₘ (σ.map r) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) hr]
    simp_rw [D, Kernel.comap_apply']
  refine ⟨D, inferInstance, ?_, ?_, ?_⟩
  · calc τ = τK.map Subtype.val := hτ_map.symm
      _ = (DK ∘ₘ σK).map Subtype.val := by rw [hτK]
      _ = (DK.map Subtype.val) ∘ₘ σK := Measure.map_comp σK DK measurable_subtypeVal
      _ = (DK.map Subtype.val) ∘ₘ (σ.map r) := by rw [hσ_r]
      _ = D ∘ₘ σ := hcomap.symm
  · intro s
    rw [hD_apply, Measure.map_apply measurable_subtypeVal hKm.compl]
    simp [show (Subtype.val : K → E) ⁻¹' Kᶜ = ∅ by ext x; simp]
  · filter_upwards [ae_of_ae_map hr.aemeasurable (hσ_r.symm ▸ hbar), mem_ae_iff.2 hσ] with s hs hsK
    rw [hD_apply, integral_map (f := fun x : E ↦ x) measurable_subtypeVal.aemeasurable
      aestronglyMeasurable_id, hs]
    simp [r, hsK]

end StrassenHelpers

/-- **Strassen's dilation theorem** (Strassen, Theorem 8; Shaked–Shanthikumar, Theorem 7.A.1).
Let `K` be a compact subset of a finite-dimensional real normed space `E`, and let `σ` and `τ` be
Borel probability measures carried by `K` such that `∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ` for every
continuous convex function `ψ : E → ℝ`. Then there exists a Markov kernel `D : Kernel E E` whose
laws are carried by `K`, such that `τ = D ∘ₘ σ` and `∫ x, x ∂D s = s` for `σ`-almost every `s`. -/
theorem exists_dilation_of_convexOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsCompact K) (σ τ : Measure E)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hσ : σ Kᶜ = 0) (hτ : τ Kᶜ = 0)
    (horder : ∀ ψ : E → ℝ, ConvexOn ℝ univ ψ → Continuous ψ → ∫ x, ψ x ∂σ ≤ ∫ x, ψ x ∂τ) :
    ∃ D : Kernel E E, IsMarkovKernel D ∧ τ = D ∘ₘ σ ∧
      (∀ s, D s Kᶜ = 0) ∧ ∀ᵐ s ∂σ, ∫ x, x ∂D s = s := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨k₀, hk₀⟩ : K.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hσ
  let σK : Measure K := σ.comap Subtype.val
  let τK : Measure K := τ.comap Subtype.val
  have hσ_map : σK.map Subtype.val = σ := by
    rw [map_comap_subtypeVal hKm, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hσ)]
  have hτ_map : τK.map Subtype.val = τ := by
    rw [map_comap_subtypeVal hKm, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hτ)]
  have : IsProbabilityMeasure σK := (MeasurableEmbedding.subtypeVal hKm).isProbabilityMeasure_comap
    (Filter.Eventually.mono (mem_ae_iff.2 hσ) fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  have : IsProbabilityMeasure τK := (MeasurableEmbedding.subtypeVal hKm).isProbabilityMeasure_comap
    (Filter.Eventually.mono (mem_ae_iff.2 hτ) fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  obtain ⟨DK, hDK, hτK, hbar⟩ := exists_dilation_of_convexOrder_compact hK (σK := σK) (τK := τK)
    fun ψ hψ hψc ↦ by
      rw [← integral_map measurable_subtypeVal.aemeasurable hψc.aestronglyMeasurable, hσ_map,
        ← integral_map measurable_subtypeVal.aemeasurable hψc.aestronglyMeasurable, hτ_map]
      exact horder ψ hψ hψc
  exact exists_dilation_of_subtype_dilation hKm hσ hσ_map hτ_map hk₀ DK hτK hbar

end TauCeti
