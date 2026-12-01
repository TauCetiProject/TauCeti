/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
import TauCeti.Analysis.Sobolev.Cylinder.Frame
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Fredholm operators on the cylinder with invertible models at the ends

Let `1 ≤ p < ∞` and let `D ξ = M (ξ, ∂s ξ, ∂t ξ)` be a first-order operator on the cylinder
`ℝ × S¹` with an essentially bounded coefficient field `M`, realized from the Sobolev space
`W^{1,p}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.W1p V p`) to `Lᵖ(ℝ × S¹, W)` by
`TauCeti.jetOperator p stripMeasure`. This file proves that `D` is Fredholm as soon as it is
asymptotic, as `s → -∞` and as `s → +∞`, to operators `Dneg` and `Dpos` with the same principal
part which are invertible from `W^{1,p}` onto `Lᵖ`
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`).
The invertibility of `Dneg` and `Dpos` is a hypothesis. The result is designed to apply to the
linearized Floer operator `∂s + J₀ ∂t + S(s, t)` along a Floer trajectory, written in a unitary
frame as a `jetOperator`, with models the stationary cylinder operators `∂s + J₀ (∂t - S±(t))` at
the two asymptotic orbits, once their invertibility is supplied; for `p = 2` this is done in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix`. For `p > 2`, where elements of `W^{1,p}`
are continuous (`TauCeti.CylinderSobolev.continuousValue`), it is the Fredholm setting in which the
nonlinear Floer section is analysed.

The proof constructs a two-sided parametrix modulo compact operators, so that Atkinson's theorem
(`ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one`) applies. It uses no
regularity theory for weak solutions of the adjoint equation.

* **Cutoffs in `s`.** Multiplication by a `C²` function `β(s)` with `β` and `β'` bounded acts on
  jets through the coefficient field `TauCeti.StripSobolev.cutoffCoeff`,
  `(ξ, ξ_s, ξ_t) ↦ (β ξ, β ξ_s + β' ξ, β ξ_t)`, and preserves `W^{1,p}` for every exponent
  `p ≥ 1` (`TauCeti.CylinderSobolev.jetOperator_cutoffCoeff_mem_W1p`).
* **Compact zeroth-order operators.** A coefficient field that acts on the value of a jet only and
  tends to zero as `|s| → ∞` gives a compact operator from `W^{1,p}` to `Lᵖ`
  (`TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`): over
  each compact piece `[-R, R] × S¹` this is Rellich's theorem
  (`TauCeti.CylinderSobolev.isCompactOperator_restrictValue_comp_subtypeL`), the remainder is small
  in operator norm, and compact operators form a closed set.
* **The parametrix.** Choose smooth cutoffs `γneg + γpos = 1` in `s`, with `γneg` vanishing for
  `s ≥ 1` and `γpos` for `s ≤ 0`, and cutoffs `βneg`, `βpos` equal to one on the supports of
  `γneg`, `γpos`. For `Q = βneg Dneg⁻¹ γneg + βpos Dpos⁻¹ γpos`, the remainders `D Q - 1` and
  `Q D - 1` are sums of zeroth-order operators composed with bounded ones. Each zeroth-order
  operator is the error of commuting `D` with a cutoff `β`: since `D` and a model `D'` with
  coefficient field `M'` have equal principal parts,
  `D (β ξ) = β D' ξ + β (M - M') (ξ, 0, 0) + β' M' (0, ξ, 0)`. Its coefficient tends to zero as
  `|s| → ∞`, because `M - Mneg` does at `-∞`, `M - Mpos` does at `+∞`, `β'` vanishes far out, and
  each cutoff vanishes at the end opposite to its model. So both remainders are compact.
* **Small first-order errors.** The parametrix depends only on the models. If the operator differs
  from one with the principal part of the models by a first-order operator `N` of norm less than
  `1 / ‖Q‖`, then `Q D - 1` and `D Q - 1` are compact up to operators of norm less than one, which
  still gives the Fredholm property
  (`ContinuousLinearMap.IsFredholm.of_comp_eq_one_add_add`).

## Main results

* `TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`: a first-order
  operator on the cylinder with the principal part of, and asymptotic to, invertible models at
  both ends is Fredholm on `W^{1,p}`.
* `TauCeti.CylinderSobolev.exists_pos_forall_isFredholm_jetOperator_comp_subtypeL`: the same up to
  a first-order error below a bound that depends only on the models, which may change the
  principal part everywhere by a small amount.
* `TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`:
  zeroth-order operators with coefficients vanishing at infinity are compact on `W^{1,p}`.
* `TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero_of_le_or_le`:
  zeroth-order operators with coefficients supported in a band `T₀ < s < T₁` are compact on
  `W^{1,p}`.
* `TauCeti.CylinderSobolev.exists_pos_forall_isInvertible_jetOperator_add_comp_subtypeL`: an
  invertible first-order operator on the cylinder stays invertible under small perturbations of
  its coefficient field.
* `TauCeti.CylinderSobolev.isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le`: the
  quantitative form, with the inverse of the perturbed operator at most twice that of the original.
* `TauCeti.CylinderSobolev.jetOperator_cutoffCoeff_mem_W1p`: multiplication by a cutoff in `s`
  preserves `W^{1,p}`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of `∂s + J₀ ∂t + S(s, t)` on the
  cylinder.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33.
* F. V. Atkinson, *The normal solubility of linear equations in normed spaces*, Mat. Sbornik
  N.S. 28 (70) (1951), 3–14.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Multiplication by a function of `s` -/

section Cutoff

/-- **Multiplication by a function of `s` preserves `W^{1,p}`.** For a `C²` function `β` with `β`
and `β'` bounded, the operator of the coefficient field `cutoffCoeff V β`, which multiplies a
section by `β(s)`, maps `W1p V p` into itself, for every exponent `p ≥ 1`. -/
theorem jetOperator_cutoffCoeff_mem_W1p {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ}
    (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) {f : Lp (V × V × V) p stripMeasure}
    (hf : f ∈ W1p V p) : jetOperator p stripMeasure (cutoffCoeff V β) f ∈ W1p V p := by
  -- Multiplication by `β(s)` is the change of frame by `β(s) • id`.
  have hcoeff : cutoffCoeff V β = frameJetCoeff fun w ↦ β w.1 • ContinuousLinearMap.id ℝ V :=
    funext fun z ↦ cutoffCoeff_eq_frameJetCoeff ((hβ.differentiable (by norm_num)) z.1)
  have hN := memLp_cutoffCoeff (V := V) (hβ.of_le one_le_two) hβB hβ'B
  rw [hcoeff] at hN ⊢
  exact jetOperator_frameJetCoeff_mem_W1p ((hβ.comp contDiff_fst).smul contDiff_const)
    (fun _ _ ↦ rfl) hN hf

variable (p) in
/-- Multiplication by a `C²` function `β(s)` with `β` and `β'` bounded, as an operator on
`W1p V p`: the operator of the coefficient field `cutoffCoeff V β`, restricted to `W1p V p`
(`TauCeti.CylinderSobolev.coe_cutoffL`). -/
def cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) : W1p V p →L[ℝ] W1p V p :=
  ((jetOperator p stripMeasure (cutoffCoeff V β)).comp (W1p V p).subtypeL).codRestrict (W1p V p)
    fun x ↦ jetOperator_cutoffCoeff_mem_W1p hβ hβB hβ'B x.property

/-- As an `Lᵖ` jet, `cutoffL` is the operator of the coefficient field `cutoffCoeff V β`. -/
@[simp]
theorem coe_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : W1p V p) :
    (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =
      jetOperator p stripMeasure (cutoffCoeff V β) (x : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- Almost everywhere on the strip, the jet of `cutoffL x` is the jet of `β(s) x`, namely
`cutoffCoeff V β z` applied to the jet of `x`. -/
theorem coeFn_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : W1p V p) :
    (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ cutoffCoeff V β z ((x : Lp (V × V × V) p stripMeasure) z) := by
  rw [coe_cutoffL]
  exact coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B) _

/-- The cutoff operator does not depend on the bound used to define it. -/
theorem cutoffL_congr {β : ℝ → ℝ} (hβ hβ' : ContDiff ℝ 2 β) {B B' : ℝ}
    (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) (hβB' : ∀ s, |β s| ≤ B')
    (hβ'B' : ∀ s, |deriv β s| ≤ B') :
    cutoffL (V := V) p hβ hβB hβ'B = cutoffL p hβ' hβB' hβ'B' :=
  ContinuousLinearMap.ext fun x ↦ Subtype.ext (by rw [coe_cutoffL, coe_cutoffL])

/-- Multiplication by `β(s)` with `|β| ≤ B` and `|β'| ≤ B` has norm at most `2 B` on `W1p V p`. -/
theorem norm_cutoffL_apply_le {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : W1p V p) : ‖cutoffL p hβ hβB hβ'B x‖ ≤ (B + B) * ‖x‖ := by
  have hb : ∀ᵐ z ∂stripMeasure, ‖cutoffCoeff V β z‖ ≤ B + B :=
    ae_of_all _ fun z ↦ (norm_cutoffCoeff_le β z).trans (add_le_add (hβB _) (hβ'B _))
  have h := norm_jetOperator_apply_le (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B) hb
    (x : Lp (V × V × V) p stripMeasure)
  rw [← Submodule.norm_coe, coe_cutoffL, ← Submodule.norm_coe x]
  exact h

/-- Two cutoff operators on `W1p V p` with `γ₁ + γ₂ = 1` add up to the identity. -/
theorem cutoffL_add_cutoffL {γ₁ γ₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hγ₁ : ContDiff ℝ 2 γ₁)
    (hγ₁B : ∀ s, |γ₁ s| ≤ B₁) (hγ₁'B : ∀ s, |deriv γ₁ s| ≤ B₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₂B : ∀ s, |γ₂ s| ≤ B₂) (hγ₂'B : ∀ s, |deriv γ₂ s| ≤ B₂) (h : γ₁ + γ₂ = 1) (x : W1p V p) :
    cutoffL p hγ₁ hγ₁B hγ₁'B x + cutoffL p hγ₂ hγ₂B hγ₂'B x = x := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add, coe_cutoffL, coe_cutoffL]
  filter_upwards [Lp.coeFn_add
      (jetOperator p stripMeasure (cutoffCoeff V γ₁) (x : Lp (V × V × V) p stripMeasure))
      (jetOperator p stripMeasure (cutoffCoeff V γ₂) (x : Lp (V × V × V) p stripMeasure)),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ₁.of_le one_le_two) hγ₁B hγ₁'B)
      (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ₂.of_le one_le_two) hγ₂B hγ₂'B)
      (x : Lp (V × V × V) p stripMeasure)]
    with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, ← add_apply, cutoffCoeff_add_cutoffCoeff
    (hγ₁.differentiable (by norm_num) _) (hγ₂.differentiable (by norm_num) _), h, cutoffCoeff_one,
    ContinuousLinearMap.id_apply]

/-- Multiplying by a cutoff `β(s)` that is locally constant, equal to `b`, on the first
coordinates of a measurable set `A` is multiplication by `b` on `A`. -/
theorem indicatorMultiplication_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    {B : ℝ} (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) {b : ℝ} (h : ∀ z ∈ A, β =ᶠ[𝓝 z.1] fun _ ↦ b) (x : W1p V p) :
    Lp.indicatorMultiplication ℝ p hA
        (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =
      b • Lp.indicatorMultiplication ℝ p hA (x : Lp (V × V × V) p stripMeasure) := by
  refine Lp.ext ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA
      (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure),
    Lp.coeFn_smul b (Lp.indicatorMultiplication ℝ p hA
      (x : Lp (V × V × V) p stripMeasure)),
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (x : Lp (V × V × V) p stripMeasure)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz, coe_cutoffL, h₄,
      cutoffCoeff_of_eventuallyEq (h z hz), smul_apply,
      ContinuousLinearMap.id_apply]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]

end Cutoff

/-! ### Zeroth-order operators with small or compactly supported coefficients -/

section Operator

/-- A coefficient field acting on values only and vanishing for `|s| > R` gives a compact
operator on `W1p V p`: it is controlled by the value on the compact piece `[-R, R] × S¹`, which is
compact by Rellich's theorem. -/
private theorem isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞)
    {G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ stripMeasure)
    (hval : ∀ᵐ z ∂stripMeasure, ∀ a b : V, G z (0, a, b) = 0) {R : ℝ}
    (hR : ∀ᵐ z ∂stripMeasure, R < |z.1| → G z = 0) :
    IsCompactOperator ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL) := by
  have hout : ∀ᵐ z ∂stripMeasure, z ∉ Icc (-R) R ×ˢ Icc (0 : ℝ) 1 → G z = 0 := by
    filter_upwards [hR, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ hz
    exact h₁ (not_le.1 fun h ↦ hz ⟨abs_le.1 h, h₂.2⟩)
  refine IsCompactOperator.of_norm_le_mul_norm
    (T₀ := ((restrictValue (V := V) p R).comp (W1p V p).subtypeL).toLinearMap)
    (isCompactOperator_restrictValue_comp_subtypeL hp R)
    (T := ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL).toLinearMap)
    (C := lpNorm G ∞ stripMeasure) fun x ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [Lp.norm_def (restrictValue p R _), eLpNorm_congr_ae (coeFn_restrictValue p R _)]
  exact norm_jetOperator_apply_le_mul_eLpNorm_restrict hG hval
    (measurableSet_Icc.prod measurableSet_Icc) hout lpNorm_nonneg (ae_le_lpNorm_exponent_top hG) _

/-- A coefficient field acting on values only with `‖G z‖ ≤ ε` for `|s| > R` gives an operator on
`W1p V p` within `ε` of a compact one: the part of `G` over `[-R, R] × S¹`. -/
private theorem exists_isCompactOperator_norm_jetOperator_comp_subtypeL_sub_le
    [FiniteDimensional ℝ V] [CompleteSpace W] (hp : p ≠ ∞) {G : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ stripMeasure)
    (hval : ∀ᵐ z ∂stripMeasure, ∀ a b : V, G z (0, a, b) = 0) {ε R : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ᵐ z ∂stripMeasure, R < |z.1| → ‖G z‖ ≤ ε) :
    ∃ K : W1p V p →L[ℝ] Lp W p stripMeasure, IsCompactOperator K ∧
      ‖(jetOperator p stripMeasure G).comp (W1p V p).subtypeL - K‖ ≤ ε := by
  set s : Set (ℝ × ℝ) := {z | |z.1| ≤ R}
  have hs : MeasurableSet s := measurableSet_le (continuous_abs.measurable.comp measurable_fst)
    measurable_const
  have hGn : MemLp (s.indicator G) ∞ stripMeasure := hG.indicator hs.nullMeasurableSet
  have hGf : MemLp (sᶜ.indicator G) ∞ stripMeasure := hG.indicator hs.compl.nullMeasurableSet
  have hsplit : jetOperator p stripMeasure G =
      jetOperator p stripMeasure (s.indicator G) + jetOperator p stripMeasure (sᶜ.indicator G) := by
    rw [← jetOperator_add hGn hGf, indicator_self_add_compl]
  refine ⟨(jetOperator p stripMeasure (s.indicator G)).comp (W1p V p).subtypeL,
    isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero hp hGn ?_ (R := R) ?_, ?_⟩
  · filter_upwards [hval] with z hz a b
    by_cases h : z ∈ s
    · rw [indicator_of_mem h, hz]
    · rw [indicator_of_notMem h, zero_apply]
  · exact ae_of_all _ fun z hz ↦ indicator_of_notMem (not_le.2 hz) _
  · have hcancel (A B : W1p V p →L[ℝ] Lp W p stripMeasure) : A + B - A = B :=
      add_sub_cancel_left A B
    rw [hsplit, ContinuousLinearMap.add_comp, hcancel]
    have hbound : ∀ᵐ z ∂stripMeasure, ‖sᶜ.indicator G z‖ ≤ ε := by
      filter_upwards [hR] with z hz
      by_cases h : z ∈ s
      · rw [indicator_of_notMem (notMem_compl_iff.2 h), norm_zero]
        exact hε
      · rw [indicator_of_mem (mem_compl h)]
        exact hz (not_le.1 h)
    exact ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦
      norm_jetOperator_apply_le hGf hbound (x : Lp (V × V × V) p stripMeasure)

/-- **Zeroth-order operators with coefficients vanishing at infinity are compact on `W^{1,p}`.**
Let `1 ≤ p < ∞`. If the coefficient field `G` acts on values only, `G z (0, a, b) = 0`, and tends
to zero as `|s| → ∞`, in the sense that for every `ε > 0` there is `R` with `‖G z‖ ≤ ε` for
`|s| > R`, then the operator `ξ ↦ (z ↦ G z (ξ z))`, that is
`(jetOperator p stripMeasure G).comp (W1p V p).subtypeL`, is compact from `W1p V p` to `Lᵖ`. -/
theorem isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞) {G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ stripMeasure)
    (hval : ∀ᵐ z ∂stripMeasure, ∀ a b : V, G z (0, a, b) = 0)
    (hlim : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| → ‖G z‖ ≤ ε) :
    IsCompactOperator ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨R, hR⟩ := hlim (ε / 2) (half_pos hε)
  obtain ⟨K, hK, hnorm⟩ :=
    exists_isCompactOperator_norm_jetOperator_comp_subtypeL_sub_le hp hG hval (half_pos hε).le hR
  exact ⟨K, hK, by rw [dist_eq_norm]; linarith⟩

/-- **Zeroth-order operators with coefficients supported in a band are compact on `W^{1,p}`.** Let
`1 ≤ p < ∞`. If the coefficient field `G` acts on values only, `G z (0, a, b) = 0`, and vanishes
for `s ≤ T₀` and for `s ≥ T₁`, then the operator `ξ ↦ (z ↦ G z (ξ z))`, that is
`(jetOperator p stripMeasure G).comp (W1p V p).subtypeL`, is compact from `W1p V p` to `Lᵖ`. -/
theorem isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero_of_le_or_le
    [FiniteDimensional ℝ V] [CompleteSpace W] (hp : p ≠ ∞) {G : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ stripMeasure)
    (hval : ∀ᵐ z ∂stripMeasure, ∀ a b : V, G z (0, a, b) = 0) {T₀ T₁ : ℝ}
    (hout : ∀ᵐ z ∂stripMeasure, z.1 ≤ T₀ ∨ T₁ ≤ z.1 → G z = 0) :
    IsCompactOperator ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL) := by
  refine isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero hp hG hval (R := max |T₀| |T₁|) ?_
  filter_upwards [hout] with z hz hR
  refine hz ?_
  rcases lt_abs.1 hR with h | h
  · exact Or.inr ((le_abs_self T₁).trans ((le_max_right _ _).trans h.le))
  · exact Or.inl (by linarith [neg_abs_le T₀, le_max_left |T₀| |T₁|])

end Operator

/-! ### Small perturbations of an invertible operator -/

section Perturbation

/-- **A small perturbation of an invertible first-order operator on the cylinder is invertible,
with a uniform bound on the inverse.** If the operator `D` of an essentially bounded coefficient
field `G₀` is an isomorphism from `W^{1,p}` onto `Lᵖ`, and `P` is essentially bounded with
`‖P z‖ ≤ ε` almost everywhere and `‖D⁻¹‖ ε ≤ 1 / 2`, then the operator of `G₀ + P` is an
isomorphism whose inverse has norm at most `2 ‖D⁻¹‖`. -/
theorem isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le [CompleteSpace V]
    {G₀ P : ℝ × ℝ → V × V × V →L[ℝ] W} (hG₀ : MemLp G₀ ∞ stripMeasure)
    (hP : MemLp P ∞ stripMeasure)
    (hD : ((jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL).IsInvertible) {ε : ℝ}
    (hε : 0 ≤ ε) (hPb : ∀ᵐ z ∂stripMeasure, ‖P z‖ ≤ ε)
    (hsmall : ‖((jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL).inverse‖ * ε ≤ 1 / 2) :
    ((jetOperator p stripMeasure (G₀ + P)).comp (W1p V p).subtypeL).IsInvertible ∧
      ‖((jetOperator p stripMeasure (G₀ + P)).comp (W1p V p).subtypeL).inverse‖ ≤
        2 * ‖((jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL).inverse‖ := by
  -- The difference with the invertible operator is the operator of `P`, of norm at most `ε`.
  have hnorm : ‖(jetOperator p stripMeasure (G₀ + P)).comp (W1p V p).subtypeL -
      (jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL‖ ≤ ε := by
    rw [jetOperator_add hG₀ hP, ContinuousLinearMap.add_comp,
      add_sub_cancel_left ((jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL)]
    refine ContinuousLinearMap.opNorm_le_bound _ hε fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← Submodule.norm_coe x]
    exact norm_jetOperator_apply_le hP hPb _
  set D := (jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL
  set M := ‖D.inverse‖
  have hM : 0 ≤ M := ContinuousLinearMap.opNorm_nonneg _
  have hMB : M * ‖(jetOperator p stripMeasure (G₀ + P)).comp (W1p V p).subtypeL - D‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hnorm hM).trans hsmall
  refine ⟨hD.of_mul_norm_sub_lt le_rfl (by linarith),
    (hD.norm_inverse_le_of_mul_norm_sub_lt le_rfl (by linarith)).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Invertibility of a first-order operator on the cylinder is stable under small perturbations
of its coefficient field.** If the operator of an essentially bounded coefficient field `G₀` is an
isomorphism from `W^{1,p}` onto `Lᵖ`, there is `ε > 0` such that the operator of `G₀ + P` is an
isomorphism for every essentially bounded `P` with `‖P z‖ ≤ ε` almost everywhere. -/
theorem exists_pos_forall_isInvertible_jetOperator_add_comp_subtypeL [CompleteSpace V]
    {G₀ : ℝ × ℝ → V × V × V →L[ℝ] W} (hG₀ : MemLp G₀ ∞ stripMeasure)
    (hD : ((jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL).IsInvertible) :
    ∃ ε > 0, ∀ {P : ℝ × ℝ → V × V × V →L[ℝ] W}, MemLp P ∞ stripMeasure →
      (∀ᵐ z ∂stripMeasure, ‖P z‖ ≤ ε) →
      ((jetOperator p stripMeasure (G₀ + P)).comp (W1p V p).subtypeL).IsInvertible := by
  set C := ‖((jetOperator p stripMeasure G₀).comp (W1p V p).subtypeL).inverse‖
  refine ⟨1 / (2 * (C + 1)), by positivity, fun {P} hPm hPb ↦
    (isInvertible_jetOperator_add_comp_subtypeL_and_norm_inverse_le hG₀ hPm hD (by positivity) hPb
      ?_).1⟩
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

end Perturbation

/-! ### The parametrix of an operator with invertible models at the ends -/

section Parametrix

/-- The projection `(a, b, c) ↦ (a, 0, 0)` onto the value slot of a jet. -/
private def valueProj : V × V × V →L[ℝ] V × V × V :=
  (ContinuousLinearMap.inl ℝ V (V × V)).comp (ContinuousLinearMap.fst ℝ V (V × V))

variable (V) in
/-- The zeroth-order error `v ↦ a (L - L') (v₁, 0, 0) + b L' (0, v₁, 0)` produced by commuting a
cutoff with an operator `L` whose principal part agrees with that of `L'`. -/
private def errCoeff (a b : ℝ) (L L' : V × V × V →L[ℝ] W) : V × V × V →L[ℝ] W :=
  (a • (L - L') + b • L'.comp (sSlot V)).comp valueProj

private theorem errCoeff_apply (a b : ℝ) (L L' : V × V × V →L[ℝ] W) (v : V × V × V) :
    errCoeff V a b L L' v = a • (L (v.1, 0, 0) - L' (v.1, 0, 0)) + b • L' (0, v.1, 0) := by
  simp [errCoeff, valueProj, Prod.mk_zero_zero]

private theorem errCoeff_apply_zero_fst (a b : ℝ) (L L' : V × V × V →L[ℝ] W) (x y : V) :
    errCoeff V a b L L' (0, x, y) = 0 := by
  simp [errCoeff_apply, Prod.mk_zero_zero]

private theorem norm_errCoeff_le (a b : ℝ) (L L' : V × V × V →L[ℝ] W) :
    ‖errCoeff V a b L L'‖ ≤ |a| * ‖L - L'‖ + |b| * ‖L'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h₁ : ‖((v.1, 0, 0) : V × V × V)‖ ≤ ‖v‖ := by simp [Prod.norm_def]
  have h₂ : ‖((0, v.1, 0) : V × V × V)‖ ≤ ‖v‖ := by simp [Prod.norm_def]
  rw [errCoeff_apply, ← sub_apply]
  calc _ ≤ |a| * (‖L - L'‖ * ‖v‖) + |b| * (‖L'‖ * ‖v‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_eq_abs] <;> gcongr
        · exact ((L - L').le_opNorm _).trans (by gcongr)
        · exact (L'.le_opNorm _).trans (by gcongr)
    _ = _ := by ring

private theorem continuous_errCoeff :
    Continuous fun p : ℝ × ℝ × (V × V × V →L[ℝ] W) × (V × V × V →L[ℝ] W) ↦
      errCoeff V p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold errCoeff
  fun_prop

/-- The error coefficient field of a cutoff `χ(s)` with coefficient `b(s)` is essentially bounded
when `χ` and `b` are bounded and continuous. -/
private theorem memLp_errCoeff {χ b : ℝ → ℝ} (hχ : Continuous χ) (hb : Continuous b) {B : ℝ}
    (hχB : ∀ s, |χ s| ≤ B) (hbB : ∀ s, |b s| ≤ B) {M M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) (hM' : MemLp M' ∞ stripMeasure) :
    MemLp (fun z ↦ errCoeff V (χ z.1) (b z.1) (M z) (M' z)) ∞ stripMeasure := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hχB 0)
  refine memLp_top_of_bound (continuous_errCoeff.comp_aestronglyMeasurable
    ((hχ.comp continuous_fst).aestronglyMeasurable.prodMk
      ((hb.comp continuous_fst).aestronglyMeasurable.prodMk
        (hM.aestronglyMeasurable.prodMk hM'.aestronglyMeasurable))))
    (B * (lpNorm M ∞ stripMeasure + lpNorm M' ∞ stripMeasure) + B * lpNorm M' ∞ stripMeasure) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hM, ae_le_lpNorm_exponent_top hM'] with z h h'
  refine (norm_errCoeff_le _ _ _ _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul (hχB _) ((norm_sub_le _ _).trans (add_le_add h h')) (norm_nonneg _) hB
  · exact mul_le_mul (hbB _) h' (norm_nonneg _) hB

/-- If `L` and `L'` agree on `(0, a, b)`, they differ only through the value. -/
private theorem apply_eq_add_sub_apply {L L' : V × V × V →L[ℝ] W}
    (h : ∀ a b : V, L (0, a, b) = L' (0, a, b)) (v : V × V × V) :
    L v = L' v + (L (v.1, 0, 0) - L' (v.1, 0, 0)) := by
  have hv : v = (v.1, 0, 0) + (0, v.2.1, v.2.2) := by ext <;> simp
  have e₁ : L v = L (v.1, 0, 0) + L (0, v.2.1, v.2.2) := by rw [← map_add, ← hv]
  have e₂ : L' v = L' (v.1, 0, 0) + L' (0, v.2.1, v.2.2) := by rw [← map_add, ← hv]
  rw [e₁, e₂, h]
  abel

/-- **Commuting an operator past a cutoff.** If `L` and `L'` agree on `(0, a, b)`, then
`L (β ξ) = β L' ξ + errCoeff`. -/
private theorem apply_cutoffCoeff {L L' : V × V × V →L[ℝ] W}
    (h : ∀ a b : V, L (0, a, b) = L' (0, a, b)) (β : ℝ → ℝ) (z : ℝ × ℝ) (v : V × V × V) :
    L (cutoffCoeff V β z v) = β z.1 • L' v + errCoeff V (β z.1) (deriv β z.1) L L' v := by
  rw [L.apply_cutoffCoeff, apply_eq_add_sub_apply h v, h, errCoeff_apply, smul_add]
  abel

/-- **Commuting a cutoff past an operator.** If `L` and `L'` agree on `(0, a, b)`, then
`γ L ξ = L' (γ ξ) + errCoeff`. -/
private theorem smul_apply_eq {L L' : V × V × V →L[ℝ] W}
    (h : ∀ a b : V, L (0, a, b) = L' (0, a, b)) (γ : ℝ → ℝ) (z : ℝ × ℝ) (v : V × V × V) :
    γ z.1 • L v = L' (cutoffCoeff V γ z v) + errCoeff V (γ z.1) (-deriv γ z.1) L L' v := by
  rw [apply_cutoffCoeff (fun _ _ ↦ rfl), apply_eq_add_sub_apply h v, errCoeff_apply,
    errCoeff_apply, sub_self, smul_zero, zero_add, smul_add, neg_smul]
  abel

/-- Multiplication by a bounded continuous function `γ(s)`, as an operator on `Lᵖ`. -/
private def mulL {γ : ℝ → ℝ} (hγ : Continuous γ) {B : ℝ} (hγB : ∀ s, |γ s| ≤ B) :
    Lp W p stripMeasure →L[ℝ] Lp W p stripMeasure :=
  Lp.multiplicationOperator
    ((memLp_top_comp_fst hγ.aestronglyMeasurable (ae_of_all _ fun s ↦ by simpa using hγB s)).toLp _)

private theorem mulL_ae {γ : ℝ → ℝ} (hγ : Continuous γ) {B : ℝ} (hγB : ∀ s, |γ s| ≤ B)
    (η : Lp W p stripMeasure) :
    (mulL hγ hγB η : ℝ × ℝ → W) =ᵐ[stripMeasure] fun z ↦ γ z.1 • η z := by
  have hm : MemLp (fun z : ℝ × ℝ ↦ γ z.1) ∞ stripMeasure :=
    memLp_top_comp_fst hγ.aestronglyMeasurable (ae_of_all _ fun s ↦ by simpa using hγB s)
  unfold mulL
  filter_upwards [Lp.multiplicationOperator_ae (hm.toLp _) η, hm.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]

variable {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} {β γ : ℝ → ℝ} {B : ℝ}

/-- `D (β ξ) = β D' ξ + errCoeff ξ` on `W1p V p`, for `D` and `D'` with equal principal parts. -/
private theorem jetOperator_cutoffL_ae (hM : MemLp M ∞ stripMeasure)
    (hM' : MemLp M' ∞ stripMeasure)
    (hp : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = M' z (0, a, b))
    (hβ : ContDiff ℝ 2 β) (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) (y : W1p V p) :
    (jetOperator p stripMeasure M (cutoffL p hβ hβB hβ'B y : Lp (V × V × V) p stripMeasure) :
      ℝ × ℝ → W)
      =ᵐ[stripMeasure] fun z ↦
        β z.1 • jetOperator p stripMeasure M' (y : Lp (V × V × V) p stripMeasure) z +
        jetOperator p stripMeasure (fun z ↦ errCoeff V (β z.1) (deriv β z.1) (M z) (M' z))
          (y : Lp (V × V × V) p stripMeasure) z := by
  have hE := memLp_errCoeff hβ.continuous (hβ.continuous_deriv (by norm_num)) hβB hβ'B hM hM'
  filter_upwards [coeFn_jetOperator hM (cutoffL p hβ hβB hβ'B y : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (y : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator hM' (y : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator hE (y : Lp (V × V × V) p stripMeasure), hp] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, coe_cutoffL, h₂, h₃, h₄, apply_cutoffCoeff h₅]

/-- `γ D ξ = D' (γ ξ) + errCoeff ξ` on `W1p V p`, for `D` and `D'` with equal principal parts. -/
private theorem smul_jetOperator_ae (hM : MemLp M ∞ stripMeasure)
    (hM' : MemLp M' ∞ stripMeasure)
    (hp : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = M' z (0, a, b))
    (hγ : ContDiff ℝ 2 γ) (hγB : ∀ s, |γ s| ≤ B) (hγ'B : ∀ s, |deriv γ s| ≤ B) (x : W1p V p) :
    (fun z ↦ γ z.1 • jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure) z)
      =ᵐ[stripMeasure]
      fun z ↦
        jetOperator p stripMeasure M' (cutoffL p hγ hγB hγ'B x : Lp (V × V × V) p stripMeasure) z +
        jetOperator p stripMeasure (fun z ↦ errCoeff V (γ z.1) (-deriv γ z.1) (M z) (M' z))
          (x : Lp (V × V × V) p stripMeasure) z := by
  have hE := memLp_errCoeff (b := fun s ↦ -deriv γ s) hγ.continuous
    (hγ.continuous_deriv (by norm_num)).neg hγB
    (fun s ↦ by simpa using hγ'B s) hM hM'
  filter_upwards [coeFn_jetOperator hM (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator hM' (cutoffL p hγ hγB hγ'B x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ.of_le one_le_two) hγB hγ'B)
      (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator hE (x : Lp (V × V × V) p stripMeasure), hp] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, coe_cutoffL, h₃, h₄, smul_apply_eq h₅]

variable {Mneg Mpos : ℝ × ℝ → V × V × V →L[ℝ] W} {βneg βpos γneg γpos : ℝ → ℝ}

/-- **The right parametrix identity.** With `Q = βneg Qneg γneg + βpos Qpos γpos` built from
right inverses `Qneg`, `Qpos` of the models, `D Q - 1` is the sum of the zeroth-order errors of
commuting `D` past the cutoffs `βneg`, `βpos`. -/
private theorem comp_parametrix_sub_one (hM : MemLp M ∞ stripMeasure)
    (hMneg : MemLp Mneg ∞ stripMeasure) (hMpos : MemLp Mpos ∞ stripMeasure)
    (hpneg : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mneg z (0, a, b))
    (hppos : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mpos z (0, a, b))
    {Qneg Qpos : Lp W p stripMeasure →L[ℝ] W1p V p}
    (hQneg : ∀ η, jetOperator p stripMeasure Mneg (Qneg η : Lp (V × V × V) p stripMeasure) = η)
    (hQpos : ∀ η, jetOperator p stripMeasure Mpos (Qpos η : Lp (V × V × V) p stripMeasure) = η)
    (hβneg : ContDiff ℝ 2 βneg) (hβnegB : ∀ s, |βneg s| ≤ B) (hβneg'B : ∀ s, |deriv βneg s| ≤ B)
    (hβpos : ContDiff ℝ 2 βpos) (hβposB : ∀ s, |βpos s| ≤ B) (hβpos'B : ∀ s, |deriv βpos s| ≤ B)
    (hγneg : Continuous γneg) (hγnegB : ∀ s, |γneg s| ≤ B) (hγpos : Continuous γpos)
    (hγposB : ∀ s, |γpos s| ≤ B) (hneg : βneg * γneg = γneg) (hpos : βpos * γpos = γpos)
    (h : γneg + γpos = 1) :
    (jetOperator p stripMeasure M).comp (W1p V p).subtypeL ∘L
        (cutoffL p hβneg hβnegB hβneg'B ∘L Qneg ∘L mulL hγneg hγnegB +
          cutoffL p hβpos hβposB hβpos'B ∘L Qpos ∘L mulL hγpos hγposB) - 1 =
      (jetOperator p stripMeasure fun z ↦
          errCoeff V (βneg z.1) (deriv βneg z.1) (M z) (Mneg z)).comp
          (W1p V p).subtypeL ∘L Qneg ∘L mulL hγneg hγnegB +
        (jetOperator p stripMeasure fun z ↦
            errCoeff V (βpos z.1) (deriv βpos z.1) (M z) (Mpos z)).comp
          (W1p V p).subtypeL ∘L Qpos ∘L mulL hγpos hγposB := by
  ext1 η
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    Submodule.subtypeL_apply, map_add]
  have eneg :=
    jetOperator_cutoffL_ae hM hMneg hpneg hβneg hβnegB hβneg'B (Qneg (mulL hγneg hγnegB η))
  have epos :=
    jetOperator_cutoffL_ae hM hMpos hppos hβpos hβposB hβpos'B (Qpos (mulL hγpos hγposB η))
  rw [hQneg] at eneg
  rw [hQpos] at epos
  set A := jetOperator p stripMeasure M
    (cutoffL p hβneg hβnegB hβneg'B (Qneg (mulL hγneg hγnegB η)) : Lp (V × V × V) p stripMeasure)
  set A' := jetOperator p stripMeasure M
    (cutoffL p hβpos hβposB hβpos'B (Qpos (mulL hγpos hγposB η)) : Lp (V × V × V) p stripMeasure)
  set E := jetOperator p stripMeasure
    (fun z ↦ errCoeff V (βneg z.1) (deriv βneg z.1) (M z) (Mneg z))
    (Qneg (mulL hγneg hγnegB η) : Lp (V × V × V) p stripMeasure)
  set E' := jetOperator p stripMeasure
    (fun z ↦ errCoeff V (βpos z.1) (deriv βpos z.1) (M z) (Mpos z))
    (Qpos (mulL hγpos hγposB η) : Lp (V × V × V) p stripMeasure)
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (A + A') η, Lp.coeFn_add A A', Lp.coeFn_add E E', eneg, epos,
    mulL_ae hγneg hγnegB η, mulL_ae hγpos hγposB η] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, Pi.add_apply, h₄, h₅, h₆, h₇, smul_smul,
    ← Pi.mul_apply βneg, hneg, smul_smul, ← Pi.mul_apply βpos, hpos]
  have hη : γneg z.1 • η z + γpos z.1 • η z = η z := by
    rw [← add_smul, ← Pi.add_apply γneg, h, Pi.one_apply, one_smul]
  calc _ = (γneg z.1 • η z + γpos z.1 • η z) - η z + (E z + E' z) := by abel
    _ = _ := by rw [hη, sub_self, zero_add]

/-- Composing two cutoff operators on `W1p V p` with `β γ = γ` gives the second one. -/
private theorem cutoffL_cutoffL (hβ : ContDiff ℝ 2 β) (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (hγ : ContDiff ℝ 2 γ) (hγB : ∀ s, |γ s| ≤ B)
    (hγ'B : ∀ s, |deriv γ s| ≤ B) (h : β * γ = γ) (x : W1p V p) :
    cutoffL p hβ hβB hβ'B (cutoffL p hγ hγB hγ'B x) = cutoffL p hγ hγB hγ'B x := by
  refine Subtype.ext (Lp.ext ?_)
  rw [coe_cutoffL, coe_cutoffL]
  filter_upwards [coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (jetOperator p stripMeasure (cutoffCoeff V γ) (x : Lp (V × V × V) p stripMeasure)),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ.of_le one_le_two) hγB hγ'B)
      (x : Lp (V × V × V) p stripMeasure)]
    with z h₁ h₂
  rw [h₁, h₂, ← ContinuousLinearMap.comp_apply, cutoffCoeff_comp_cutoffCoeff
    (hβ.differentiable (by norm_num) _) (hγ.differentiable (by norm_num) _), h]

/-- `γ D x = D' (γ x) + errCoeff x` as elements of `Lᵖ`. -/
private theorem mulL_jetOperator (hM : MemLp M ∞ stripMeasure) (hM' : MemLp M' ∞ stripMeasure)
    (hp : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = M' z (0, a, b))
    (hγ : ContDiff ℝ 2 γ) (hγB : ∀ s, |γ s| ≤ B) (hγ'B : ∀ s, |deriv γ s| ≤ B) (x : W1p V p) :
    mulL hγ.continuous hγB (jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure)) =
      jetOperator p stripMeasure M' (cutoffL p hγ hγB hγ'B x : Lp (V × V × V) p stripMeasure) +
        jetOperator p stripMeasure (fun z ↦ errCoeff V (γ z.1) (-deriv γ z.1) (M z) (M' z))
          (x : Lp (V × V × V) p stripMeasure) := by
  refine Lp.ext ?_
  filter_upwards [mulL_ae hγ.continuous hγB
      (jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure)),
    smul_jetOperator_ae hM hM' hp hγ hγB hγ'B x, Lp.coeFn_add
      (jetOperator p stripMeasure M' (cutoffL p hγ hγB hγ'B x : Lp (V × V × V) p stripMeasure))
      (jetOperator p stripMeasure (fun z ↦ errCoeff V (γ z.1) (-deriv γ z.1) (M z) (M' z))
        (x : Lp (V × V × V) p stripMeasure))] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, Pi.add_apply]

/-- **The left parametrix identity.** With `Q = βneg Qneg γneg + βpos Qpos γpos` built from left
inverses `Qneg`, `Qpos` of the models, `Q D - 1` is the image under `βneg Qneg` and `βpos Qpos` of
the zeroth-order errors of commuting the cutoffs `γneg`, `γpos` past `D`. -/
private theorem parametrix_comp_sub_one (hM : MemLp M ∞ stripMeasure)
    (hMneg : MemLp Mneg ∞ stripMeasure) (hMpos : MemLp Mpos ∞ stripMeasure)
    (hpneg : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mneg z (0, a, b))
    (hppos : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mpos z (0, a, b))
    {Qneg Qpos : Lp W p stripMeasure →L[ℝ] W1p V p}
    (hQneg : ∀ x : W1p V p,
      Qneg (jetOperator p stripMeasure Mneg (x : Lp (V × V × V) p stripMeasure)) = x)
    (hQpos : ∀ x : W1p V p,
      Qpos (jetOperator p stripMeasure Mpos (x : Lp (V × V × V) p stripMeasure)) = x)
    (hβneg : ContDiff ℝ 2 βneg) (hβnegB : ∀ s, |βneg s| ≤ B) (hβneg'B : ∀ s, |deriv βneg s| ≤ B)
    (hβpos : ContDiff ℝ 2 βpos) (hβposB : ∀ s, |βpos s| ≤ B) (hβpos'B : ∀ s, |deriv βpos s| ≤ B)
    (hγneg : ContDiff ℝ 2 γneg) (hγnegB : ∀ s, |γneg s| ≤ B) (hγneg'B : ∀ s, |deriv γneg s| ≤ B)
    (hγpos : ContDiff ℝ 2 γpos) (hγposB : ∀ s, |γpos s| ≤ B) (hγpos'B : ∀ s, |deriv γpos s| ≤ B)
    (hneg : βneg * γneg = γneg) (hpos : βpos * γpos = γpos) (h : γneg + γpos = 1) :
    (cutoffL p hβneg hβnegB hβneg'B ∘L Qneg ∘L mulL hγneg.continuous hγnegB +
          cutoffL p hβpos hβposB hβpos'B ∘L Qpos ∘L mulL hγpos.continuous hγposB) ∘L
        (jetOperator p stripMeasure M).comp (W1p V p).subtypeL - 1 =
      cutoffL p hβneg hβnegB hβneg'B ∘L Qneg ∘L
          (jetOperator p stripMeasure fun z ↦
              errCoeff V (γneg z.1) (-deriv γneg z.1) (M z) (Mneg z)).comp
            (W1p V p).subtypeL +
        cutoffL p hβpos hβposB hβpos'B ∘L Qpos ∘L
          (jetOperator p stripMeasure fun z ↦
              errCoeff V (γpos z.1) (-deriv γpos z.1) (M z) (Mpos z)).comp
            (W1p V p).subtypeL := by
  ext1 x
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    Submodule.subtypeL_apply]
  rw [mulL_jetOperator hM hMneg hpneg hγneg hγnegB hγneg'B x,
    mulL_jetOperator hM hMpos hppos hγpos hγposB hγpos'B x]
  simp only [map_add, hQneg, hQpos]
  rw [cutoffL_cutoffL hβneg hβnegB hβneg'B hγneg hγnegB hγneg'B hneg,
    cutoffL_cutoffL hβpos hβposB hβpos'B hγpos hγposB hγpos'B hpos]
  have hx := cutoffL_add_cutoffL hγneg hγnegB hγneg'B hγpos hγposB hγpos'B h x
  calc _ = (cutoffL p hγneg hγnegB hγneg'B x + cutoffL p hγpos hγposB hγpos'B x) - x +
        (cutoffL p hβneg hβnegB hβneg'B (Qneg (jetOperator p stripMeasure (fun z ↦
            errCoeff V (γneg z.1) (-deriv γneg z.1) (M z) (Mneg z))
              (x : Lp (V × V × V) p stripMeasure))) +
          cutoffL p hβpos hβposB hβpos'B (Qpos (jetOperator p stripMeasure (fun z ↦
            errCoeff V (γpos z.1) (-deriv γpos z.1) (M z) (Mpos z))
              (x : Lp (V × V × V) p stripMeasure)))) := by abel
    _ = _ := by rw [hx, sub_self, zero_add]

/-- An error coefficient field whose cutoff `χ` is bounded by one, whose second coefficient `b`
vanishes for `|s| > 2`, and for which `χ = 0` or `‖M - M'‖ ≤ ε` far out, tends to zero as
`|s| → ∞`. -/
private theorem tendsto_errCoeff {χ b : ℝ → ℝ} (hχ : ∀ s, |χ s| ≤ 1)
    (hb : ∀ s, 2 < |s| → b s = 0)
    (hsmall : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| → χ z.1 = 0 ∨ ‖M z - M' z‖ ≤ ε) :
    ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| →
      ‖errCoeff V (χ z.1) (b z.1) (M z) (M' z)‖ ≤ ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := hsmall ε hε
  refine ⟨max R 2, ?_⟩
  filter_upwards [hR] with z hz hzR
  refine (norm_errCoeff_le _ _ _ _).trans ?_
  rw [hb _ ((le_max_right _ _).trans_lt hzR), abs_zero, zero_mul, add_zero]
  rcases hz ((le_max_left _ _).trans_lt hzR) with h | h
  · rw [h, abs_zero, zero_mul]
    exact hε.le
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans h

/-! #### The cutoffs -/

/-- The rising step `s ↦ ψ (s + c)`, for `ψ` the smooth transition function: `0` for `s ≤ -c`
and `1` for `s ≥ 1 - c`. -/
private def stepUp (c s : ℝ) : ℝ := Real.smoothTransition (s + c)

/-- The falling step `s ↦ 1 - ψ (s + c)`. -/
private def stepDown (c s : ℝ) : ℝ := 1 - stepUp c s

/-- A common bound for the steps and their derivatives. -/
private def stepBound : ℝ := max 1 (⨆ s, deriv Real.smoothTransition s)

private theorem contDiff_stepUp (c : ℝ) : ContDiff ℝ 2 (stepUp c) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

private theorem contDiff_stepDown (c : ℝ) : ContDiff ℝ 2 (stepDown c) :=
  contDiff_const.sub (contDiff_stepUp c)

private theorem deriv_stepUp (c s : ℝ) :
    deriv (stepUp c) s = deriv Real.smoothTransition (s + c) :=
  deriv_comp_add_const _ _ _

private theorem deriv_stepDown (c s : ℝ) :
    deriv (stepDown c) s = -deriv Real.smoothTransition (s + c) := by
  unfold stepDown
  rw [deriv_const_sub, deriv_stepUp]

private theorem abs_deriv_smoothTransition_le (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ stepBound := by
  rw [abs_of_nonneg (Real.smoothTransition.deriv_nonneg x)]
  exact (Real.smoothTransition.deriv_le_iSup x).trans (le_max_right _ _)

private theorem abs_stepUp_le_one (c s : ℝ) : |stepUp c s| ≤ 1 :=
  Real.smoothTransition.abs_le_one _

private theorem abs_stepDown_le_one (c s : ℝ) : |stepDown c s| ≤ 1 := by
  unfold stepDown stepUp
  exact abs_le.2 ⟨by linarith [Real.smoothTransition.le_one (s + c)],
    by linarith [Real.smoothTransition.nonneg (s + c)]⟩

private theorem abs_stepUp_le (c s : ℝ) : |stepUp c s| ≤ stepBound :=
  (abs_stepUp_le_one c s).trans (le_max_left _ _)

private theorem abs_stepDown_le (c s : ℝ) : |stepDown c s| ≤ stepBound :=
  (abs_stepDown_le_one c s).trans (le_max_left _ _)

private theorem abs_deriv_stepUp_le (c s : ℝ) : |deriv (stepUp c) s| ≤ stepBound := by
  rw [deriv_stepUp]
  exact abs_deriv_smoothTransition_le _

private theorem abs_deriv_stepDown_le (c s : ℝ) : |deriv (stepDown c) s| ≤ stepBound := by
  rw [deriv_stepDown, abs_neg]
  exact abs_deriv_smoothTransition_le _

/-- The derivative of a step shifted by at most one vanishes for `|s| > 2`. -/
private theorem deriv_smoothTransition_add_eq_zero {c s : ℝ} (hc : |c| ≤ 1) (hs : 2 < |s|) :
    deriv Real.smoothTransition (s + c) = 0 := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  rcases lt_abs.1 hs with hs | hs
  · exact Real.smoothTransition.deriv_of_one_le (by linarith)
  · exact Real.smoothTransition.deriv_of_nonpos (by linarith)

/-- The falling step `stepDown (-1)` is `1` wherever `stepDown 0` is not `0`. -/
private theorem stepDown_mul_stepDown : stepDown (-1) * stepDown 0 = stepDown 0 := by
  funext s
  simp only [Pi.mul_apply, stepDown, stepUp, add_zero]
  rcases le_total s 1 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (show s + -1 ≤ 0 by linarith)]
    ring
  · rw [Real.smoothTransition.one_of_one_le hs]
    ring

/-- The rising step `stepUp 1` is `1` wherever `stepUp 0` is not `0`. -/
private theorem stepUp_mul_stepUp : stepUp 1 * stepUp 0 = stepUp 0 := by
  funext s
  simp only [Pi.mul_apply, stepUp, add_zero]
  rcases le_total 0 s with hs | hs
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ s + 1 by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos hs]
    ring

private theorem stepDown_add_stepUp : stepDown 0 + stepUp 0 = 1 := by
  funext s
  simp [stepDown, stepUp]

private theorem stepDown_eq_zero {c s : ℝ} (hc : |c| ≤ 1) (hs : 2 < s) : stepDown c s = 0 := by
  rw [stepDown, stepUp, Real.smoothTransition.one_of_one_le (by linarith [(abs_le.1 hc).1]),
    sub_self]

private theorem stepUp_eq_zero {c s : ℝ} (hc : |c| ≤ 1) (hs : s < -2) : stepUp c s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith [(abs_le.1 hc).2])

private theorem deriv_stepDown_eq_zero {c s : ℝ} (hc : |c| ≤ 1) (hs : 2 < |s|) :
    deriv (stepDown c) s = 0 := by
  rw [deriv_stepDown, deriv_smoothTransition_add_eq_zero hc hs, neg_zero]

private theorem deriv_stepUp_eq_zero {c s : ℝ} (hc : |c| ≤ 1) (hs : 2 < |s|) :
    deriv (stepUp c) s = 0 := by
  rw [deriv_stepUp, deriv_smoothTransition_add_eq_zero hc hs]

/-- Near `s = -∞` the model is close to `M`; near `s = +∞` the cutoff vanishes. -/
private theorem small_of_neg {χ : ℝ → ℝ} (hχ : ∀ s, 2 < s → χ s = 0)
    (hlim : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - M' z‖ ≤ ε) :
    ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| → χ z.1 = 0 ∨ ‖M z - M' z‖ ≤ ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := hlim ε hε
  refine ⟨max R 2, ?_⟩
  filter_upwards [hR] with z hz hzR
  rcases lt_abs.1 hzR with h | h
  · exact Or.inl (hχ _ ((le_max_right _ _).trans_lt h))
  · exact Or.inr (hz (by linarith [le_max_left R 2]))

/-- Near `s = +∞` the model is close to `M`; near `s = -∞` the cutoff vanishes. -/
private theorem small_of_pos {χ : ℝ → ℝ} (hχ : ∀ s, s < -2 → χ s = 0)
    (hlim : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - M' z‖ ≤ ε) :
    ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| → χ z.1 = 0 ∨ ‖M z - M' z‖ ≤ ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := hlim ε hε
  refine ⟨max R 2, ?_⟩
  filter_upwards [hR] with z hz hzR
  rcases lt_abs.1 hzR with h | h
  · exact Or.inr (hz ((le_max_left _ _).trans_lt h))
  · exact Or.inl (hχ _ (by linarith [le_max_right R 2]))

/-- The operators of the error coefficient fields of the steps are compact. -/
private theorem isCompactOperator_errCoeff [FiniteDimensional ℝ V] [CompleteSpace W] (hp : p ≠ ∞)
    {χ b : ℝ → ℝ} (hχ : Continuous χ) (hb : Continuous b) (hχ1 : ∀ s, |χ s| ≤ 1)
    (hbB : ∀ s, |b s| ≤ stepBound) (hb0 : ∀ s, 2 < |s| → b s = 0)
    (hM : MemLp M ∞ stripMeasure) (hM' : MemLp M' ∞ stripMeasure)
    (hsmall : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| → χ z.1 = 0 ∨ ‖M z - M' z‖ ≤ ε) :
    IsCompactOperator
      ((jetOperator p stripMeasure fun z ↦ errCoeff V (χ z.1) (b z.1) (M z) (M' z)).comp
      (W1p V p).subtypeL) :=
  isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero hp
    (memLp_errCoeff hχ hb (fun s ↦ (hχ1 s).trans (le_max_left _ _)) hbB hM hM')
    (ae_of_all _ fun _ a b ↦ errCoeff_apply_zero_fst _ _ _ _ a b)
    (tendsto_errCoeff hχ1 hb0 hsmall)

/-- The errors of commuting an operator asymptotic to `M'` at `-∞` with the falling steps, in
either direction, are compact. -/
private theorem isCompactOperator_errCoeff_stepDown [FiniteDimensional ℝ V] [CompleteSpace W]
    (hp : p ≠ ∞) (hM : MemLp M ∞ stripMeasure) (hM' : MemLp M' ∞ stripMeasure)
    (hlim : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - M' z‖ ≤ ε) {c : ℝ}
    (hc : |c| ≤ 1) :
    IsCompactOperator ((jetOperator p stripMeasure fun z ↦
        errCoeff V (stepDown c z.1) (deriv (stepDown c) z.1)
        (M z) (M' z)).comp (W1p V p).subtypeL) ∧
      IsCompactOperator ((jetOperator p stripMeasure fun z ↦ errCoeff V (stepDown c z.1)
        (-deriv (stepDown c) z.1) (M z) (M' z)).comp (W1p V p).subtypeL) := by
  have hsmall := small_of_neg (fun s hs ↦ stepDown_eq_zero hc hs) hlim
  have hd := (contDiff_stepDown c).continuous_deriv (by norm_num)
  exact ⟨isCompactOperator_errCoeff hp (contDiff_stepDown c).continuous hd (abs_stepDown_le_one c)
      (abs_deriv_stepDown_le c) (fun s hs ↦ deriv_stepDown_eq_zero hc hs) hM hM' hsmall,
    isCompactOperator_errCoeff hp (b := fun s ↦ -deriv (stepDown c) s)
      (contDiff_stepDown c).continuous hd.neg (abs_stepDown_le_one c)
      (fun s ↦ by rw [abs_neg]; exact abs_deriv_stepDown_le c s)
      (fun s hs ↦ by rw [deriv_stepDown_eq_zero hc hs, neg_zero]) hM hM' hsmall⟩

/-- The errors of commuting an operator asymptotic to `M'` at `+∞` with the rising steps, in
either direction, are compact. -/
private theorem isCompactOperator_errCoeff_stepUp [FiniteDimensional ℝ V] [CompleteSpace W]
    (hp : p ≠ ∞) (hM : MemLp M ∞ stripMeasure) (hM' : MemLp M' ∞ stripMeasure)
    (hlim : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - M' z‖ ≤ ε) {c : ℝ}
    (hc : |c| ≤ 1) :
    IsCompactOperator ((jetOperator p stripMeasure fun z ↦
        errCoeff V (stepUp c z.1) (deriv (stepUp c) z.1)
        (M z) (M' z)).comp (W1p V p).subtypeL) ∧
      IsCompactOperator ((jetOperator p stripMeasure fun z ↦ errCoeff V (stepUp c z.1)
        (-deriv (stepUp c) z.1) (M z) (M' z)).comp (W1p V p).subtypeL) := by
  have hsmall := small_of_pos (fun s hs ↦ stepUp_eq_zero hc hs) hlim
  have hd := (contDiff_stepUp c).continuous_deriv (by norm_num)
  exact ⟨isCompactOperator_errCoeff hp (contDiff_stepUp c).continuous hd (abs_stepUp_le_one c)
      (abs_deriv_stepUp_le c) (fun s hs ↦ deriv_stepUp_eq_zero hc hs) hM hM' hsmall,
    isCompactOperator_errCoeff hp (b := fun s ↦ -deriv (stepUp c) s)
      (contDiff_stepUp c).continuous hd.neg (abs_stepUp_le_one c)
      (fun s ↦ by rw [abs_neg]; exact abs_deriv_stepUp_le c s)
      (fun s hs ↦ by rw [deriv_stepUp_eq_zero hc hs, neg_zero]) hM hM' hsmall⟩

end Parametrix

variable (V p) in
/-- The parametrix `βneg Dneg⁻¹ γneg + βpos Dpos⁻¹ γpos` spliced from the inverses of the operators
`Dneg`, `Dpos` of two model coefficient fields with the cutoffs `γneg + γpos = 1` in `s` and
cutoffs `βneg`, `βpos` equal to one on their supports. -/
private def modelParametrix (Mneg Mpos : ℝ × ℝ → V × V × V →L[ℝ] W) :
    Lp W p stripMeasure →L[ℝ] W1p V p :=
  cutoffL (V := V) p (contDiff_stepDown (-1)) (abs_stepDown_le (-1))
      (abs_deriv_stepDown_le (-1)) ∘L
      ((jetOperator p stripMeasure Mneg).comp (W1p V p).subtypeL).inverse ∘L
      mulL (W := W) (p := p) (contDiff_stepDown 0).continuous (abs_stepDown_le 0) +
    cutoffL (V := V) p (contDiff_stepUp 1) (abs_stepUp_le 1) (abs_deriv_stepUp_le 1) ∘L
      ((jetOperator p stripMeasure Mpos).comp (W1p V p).subtypeL).inverse ∘L
      mulL (W := W) (p := p) (contDiff_stepUp 0).continuous (abs_stepUp_le 0)

/-- **The parametrix of an operator with invertible models at the ends.** Under the hypotheses of
`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`, the parametrix
spliced from the inverses of the models inverts `D` on both sides modulo compact operators. -/
private theorem isCompactOperator_modelParametrix_comp_sub_one [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞) {M Mneg Mpos : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure)
    (hMneg : MemLp Mneg ∞ stripMeasure) (hMpos : MemLp Mpos ∞ stripMeasure)
    (hDneg : ((jetOperator p stripMeasure Mneg).comp (W1p V p).subtypeL).IsInvertible)
    (hDpos : ((jetOperator p stripMeasure Mpos).comp (W1p V p).subtypeL).IsInvertible)
    (hpneg : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mneg z (0, a, b))
    (hppos : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mpos z (0, a, b))
    (hlimneg : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - Mneg z‖ ≤ ε)
    (hlimpos : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - Mpos z‖ ≤ ε) :
    IsCompactOperator (modelParametrix V p Mneg Mpos ∘L
        (jetOperator p stripMeasure M).comp (W1p V p).subtypeL - 1 : W1p V p →L[ℝ] W1p V p) ∧
      IsCompactOperator ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL ∘L
        modelParametrix V p Mneg Mpos - 1 : Lp W p stripMeasure →L[ℝ] Lp W p stripMeasure) := by
  unfold modelParametrix
  have hc₀ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hc₁ : |(1 : ℝ)| ≤ 1 := by norm_num
  have hc₂ : |(-1 : ℝ)| ≤ 1 := by norm_num
  set D := (jetOperator p stripMeasure M).comp (W1p V p).subtypeL
  set Qneg := ((jetOperator p stripMeasure Mneg).comp (W1p V p).subtypeL).inverse
  set Qpos := ((jetOperator p stripMeasure Mpos).comp (W1p V p).subtypeL).inverse
  -- The cutoffs: `γneg + γpos = 1`, and `βneg`, `βpos` are one on the supports of `γneg`, `γpos`.
  set βneg := cutoffL (V := V) p (contDiff_stepDown (-1)) (abs_stepDown_le (-1))
    (abs_deriv_stepDown_le (-1))
  set βpos := cutoffL (V := V) p (contDiff_stepUp 1) (abs_stepUp_le 1) (abs_deriv_stepUp_le 1)
  set γneg := mulL (W := W) (p := p) (contDiff_stepDown 0).continuous (abs_stepDown_le 0)
  set γpos := mulL (W := W) (p := p) (contDiff_stepUp 0).continuous (abs_stepUp_le 0)
  have hleft : (βneg ∘L Qneg ∘L γneg + βpos ∘L Qpos ∘L γpos) ∘L D - 1 = _ :=
    parametrix_comp_sub_one hM hMneg hMpos hpneg hppos (Qneg := Qneg) (Qpos := Qpos)
      (fun x ↦ hDneg.inverse_apply_self x) (fun x ↦ hDpos.inverse_apply_self x)
      (contDiff_stepDown (-1)) (abs_stepDown_le (-1)) (abs_deriv_stepDown_le (-1))
      (contDiff_stepUp 1) (abs_stepUp_le 1) (abs_deriv_stepUp_le 1)
      (contDiff_stepDown 0) (abs_stepDown_le 0) (abs_deriv_stepDown_le 0)
      (contDiff_stepUp 0) (abs_stepUp_le 0) (abs_deriv_stepUp_le 0)
      stepDown_mul_stepDown stepUp_mul_stepUp stepDown_add_stepUp
  have hright : D ∘L (βneg ∘L Qneg ∘L γneg + βpos ∘L Qpos ∘L γpos) - 1 = _ :=
    comp_parametrix_sub_one hM hMneg hMpos hpneg hppos (Qneg := Qneg) (Qpos := Qpos)
      (fun η ↦ hDneg.self_apply_inverse η) (fun η ↦ hDpos.self_apply_inverse η)
      (contDiff_stepDown (-1)) (abs_stepDown_le (-1)) (abs_deriv_stepDown_le (-1))
      (contDiff_stepUp 1) (abs_stepUp_le 1) (abs_deriv_stepUp_le 1)
      (contDiff_stepDown 0).continuous (abs_stepDown_le 0)
      (contDiff_stepUp 0).continuous (abs_stepUp_le 0)
      stepDown_mul_stepDown stepUp_mul_stepUp stepDown_add_stepUp
  have hKneg := (isCompactOperator_errCoeff_stepDown hp hM hMneg hlimneg hc₀).2
  have hKpos := (isCompactOperator_errCoeff_stepUp hp hM hMpos hlimpos hc₀).2
  have hK'neg := (isCompactOperator_errCoeff_stepDown hp hM hMneg hlimneg hc₂).1
  have hK'pos := (isCompactOperator_errCoeff_stepUp hp hM hMpos hlimpos hc₁).1
  refine ⟨?_, ?_⟩
  · -- `Q D - 1` is the image of the compact errors of commuting `γneg`, `γpos` past `D`.
    rw [hleft, FunLike.coe_add]
    exact ((hKneg.clm_comp Qneg).clm_comp βneg).add ((hKpos.clm_comp Qpos).clm_comp βpos)
  · -- `D Q - 1` is the sum of the compact errors of commuting `D` past `βneg`, `βpos`.
    rw [hright, FunLike.coe_add]
    exact (hK'neg.comp_clm (Qneg ∘L γneg)).add (hK'pos.comp_clm (Qpos ∘L γpos))

/-- **Fredholm property on the cylinder from invertible models at the ends.** Let `1 ≤ p < ∞`,
let `M` be an essentially bounded coefficient field on the cylinder, with first-order operator
`D ξ = M (ξ, ∂s ξ, ∂t ξ)` on `W^{1,p}(ℝ × S¹, V)`, and let `Mneg` and `Mpos` be essentially
bounded coefficient fields whose operators `Dneg` and `Dpos` are invertible from
`W^{1,p}(ℝ × S¹, V)` onto `Lᵖ(ℝ × S¹, W)`. Suppose that `M` has the same principal part as
`Mneg` and `Mpos`, `M z (0, a, b) = Mneg z (0, a, b) = Mpos z (0, a, b)`, and that `M` is
asymptotic to `Mneg` as `s → -∞` and to `Mpos` as `s → +∞`: for every `ε > 0` there is `R` with
`‖M z - Mneg z‖ ≤ ε` for `s < -R` and `‖M z - Mpos z‖ ≤ ε` for `s > R`. Then `D` is Fredholm.

The theorem applies to the linearized Floer operator `∂s + J₀ ∂t + S(s, t)` along a trajectory
once it is written as a `jetOperator` in a unitary frame and the stationary cylinder operators at
the two asymptotic orbits are shown to be invertible on `W^{1,p}`. -/
theorem isFredholm_jetOperator_comp_subtypeL_of_isInvertible [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞) {M Mneg Mpos : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure)
    (hMneg : MemLp Mneg ∞ stripMeasure) (hMpos : MemLp Mpos ∞ stripMeasure)
    (hDneg : ((jetOperator p stripMeasure Mneg).comp (W1p V p).subtypeL).IsInvertible)
    (hDpos : ((jetOperator p stripMeasure Mpos).comp (W1p V p).subtypeL).IsInvertible)
    (hpneg : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mneg z (0, a, b))
    (hppos : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mpos z (0, a, b))
    (hlimneg : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - Mneg z‖ ≤ ε)
    (hlimpos : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - Mpos z‖ ≤ ε) :
    ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).IsFredholm :=
  have h := isCompactOperator_modelParametrix_comp_sub_one hp hM hMneg hMpos hDneg hDpos hpneg
    hppos hlimneg hlimpos
  ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one h.1 h.2

/-- **Fredholm property on the cylinder from invertible models, up to a small first-order
perturbation.** Let `1 ≤ p < ∞` and let `Mneg` and `Mpos` be essentially bounded coefficient
fields whose operators are invertible from `W^{1,p}(ℝ × S¹, V)` onto `Lᵖ(ℝ × S¹, W)`. There is
`ε > 0`, depending only on `Mneg` and `Mpos`, with the following property. Let `M` and `N` be
essentially bounded coefficient fields with `‖N z‖ ≤ ε` almost everywhere, where `N` may act on
the derivatives, such that `M - N` has the principal part of the models and is asymptotic to
`Mneg` as `s → -∞` and to `Mpos` as `s → +∞`, as in
`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`. Then the operator
of `M` is Fredholm on `W^{1,p}`.

The bound does not depend on `M`: the parametrix spliced from the inverses of the models inverts
the operator of `M - N` modulo compact operators, and the operator of `N` adds an error of norm
less than one. So the principal part of `M` may differ from that of the models by a small amount
everywhere, not only far out. -/
theorem exists_pos_forall_isFredholm_jetOperator_comp_subtypeL [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞) {Mneg Mpos : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hMneg : MemLp Mneg ∞ stripMeasure) (hMpos : MemLp Mpos ∞ stripMeasure)
    (hDneg : ((jetOperator p stripMeasure Mneg).comp (W1p V p).subtypeL).IsInvertible)
    (hDpos : ((jetOperator p stripMeasure Mpos).comp (W1p V p).subtypeL).IsInvertible) :
    ∃ ε > 0, ∀ M N : ℝ × ℝ → V × V × V →L[ℝ] W, MemLp M ∞ stripMeasure →
      MemLp N ∞ stripMeasure →
      (∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) - N z (0, a, b) = Mneg z (0, a, b)) →
      (∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) - N z (0, a, b) = Mpos z (0, a, b)) →
      (∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - N z - Mneg z‖ ≤ ε) →
      (∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - N z - Mpos z‖ ≤ ε) →
      (∀ᵐ z ∂stripMeasure, ‖N z‖ ≤ ε) →
      ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).IsFredholm := by
  set Q := modelParametrix V p Mneg Mpos
  have hQ : ‖Q‖ * (1 / (2 * (‖Q‖ + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [norm_nonneg Q]
  refine ⟨1 / (2 * (‖Q‖ + 1)), by positivity,
    fun M N hM hN hpneg hppos hlimneg hlimpos hNε ↦ ?_⟩
  obtain ⟨hK, hK'⟩ := isCompactOperator_modelParametrix_comp_sub_one hp (hM.sub hN) hMneg hMpos
    hDneg hDpos hpneg hppos hlimneg hlimpos
  set D := (jetOperator p stripMeasure (M - N)).comp (W1p V p).subtypeL
  set P := (jetOperator p stripMeasure N).comp (W1p V p).subtypeL
  have hP : ‖P‖ ≤ 1 / (2 * (‖Q‖ + 1)) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
      (norm_jetOperator_apply_le hN hNε (x : Lp (V × V × V) p stripMeasure)).trans_eq
        (by rw [Submodule.norm_coe])
  rw [← sub_add_cancel M N, jetOperator_add (hM.sub hN) hN, ContinuousLinearMap.add_comp]
  refine ContinuousLinearMap.IsFredholm.of_comp_eq_one_add_add (S := Q) (K := Q ∘L D - 1)
    (R := Q ∘L P) (K' := D ∘L Q - 1) (R' := P ∘L Q) (by rw [ContinuousLinearMap.comp_add]; abel)
    hK ((ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_lt hQ))
    (by rw [ContinuousLinearMap.add_comp]; abel) hK'
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans_lt (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_lt hQ))

end TauCeti.CylinderSobolev
