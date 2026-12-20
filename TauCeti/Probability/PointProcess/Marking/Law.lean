/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.PointProcess.Marking.Optional
public import TauCeti.Probability.RandomMeasure.Intensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Markings of a random measure, as a property of laws

Let `N` be a random measure on `X` and `K : Kernel X Y` a Markov kernel. A random measure `M` on
`X × Y` is a *`K`-marking* of `N`, `TauCeti.Probability.IsMarking P N M K`, if

`𝔼[e^{-∫ g dM}; N ∈ C] = 𝔼[exp(-∫ m_g dN); N ∈ C]`, `e^{-m_g(x)} = ∫ e^{-g(x, y)} K(x, dy)`,

for all measurable sets `C` of measures and all measurable `g ≥ 0`. For a point process
`N = ∑ₙ δ_{Xₙ}` the right side is `𝔼[∏ₙ ∫ e^{-g(Xₙ, y)} K(Xₙ, dy); N ∈ C]`, so the condition says
that given `N` the marks are independent with laws `K(x, ·)`. It only involves the joint law of
`N` and `M`: no enumeration of the points and no construction of the marks enters.

Two constructions of marks satisfy it: the independent marking of an optional occurrence
enumeration by `ProbabilityTheory.Kernel.optionalTupleMarking`
(`TauCeti.Probability.isMarking_compProd_optionalTupleMarking`), and marks attached to
an enumerated point process that are conditionally independent given the points
(`TauCeti.Probability.isMarking_of_condDistrib`).

## Main definitions

* `TauCeti.Probability.markExponent K g`: the function `m_g`.
* `TauCeti.Probability.IsMarking P N M K`: `M` is a `K`-marking of `N` under `P`.

## Main statements

* `TauCeti.Probability.isMarking_of_map_eq_compProd`: a random measure whose conditional law, given
  an enumeration of `N`, is that of independent marks is a marking of `N`.
* `TauCeti.Probability.isMarking_compProd_optionalTupleMarking`,
  `TauCeti.Probability.isMarking_of_condDistrib`: the two constructions.
* `TauCeti.Probability.IsMarking.laplaceFunctional_eq`: the Laplace functional of a marking.
* `TauCeti.Probability.IsMarking.intensity_eq`: the intensity of a marking is `𝔼 N ⊗ K`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Definition 5.3, p. 40, and Proposition 5.5, p. 42.
* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Theorem 3.2, p. 75.

The law of independent marks of an enumerated sequence is also computed, for the marking theorem of
an enumerated Poisson process, in `MSSS/PointProcesses/Poisson.lean`
(`MSSS.isPoissonRandomMeasure_marking_of_map_eq_compProd`) of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω} {N : Ω → Measure X} {M : Ω → Measure (X × Y)} {K : Kernel X Y}

/-! ### The exponent of a mark -/

/-- The exponent `m_g(x) = -log ∫ e^{-g(x, y)} K(x, dy)` that a point at `x` contributes to the
conditional Laplace functional of a `K`-marking. It is `∞` when the integral vanishes. -/
def markExponent (K : Kernel X Y) (g : X × Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (-ENNReal.log (∫⁻ y, (ENNReal.expNeg (g (x, y)) : ℝ≥0∞) ∂K x)).toENNReal

/-- The defining formula of `markExponent`. -/
theorem markExponent_def (K : Kernel X Y) (g : X × Y → ℝ≥0∞) (x : X) :
    markExponent K g x =
      (-ENNReal.log (∫⁻ y, (ENNReal.expNeg (g (x, y)) : ℝ≥0∞) ∂K x)).toENNReal := (rfl)

/-- The exponent of a mark is a measurable function of the location. -/
@[fun_prop]
theorem measurable_markExponent [IsSFiniteKernel K] {g : X × Y → ℝ≥0∞} (hg : Measurable g) :
    Measurable (markExponent K g) := by
  simp only [funext (markExponent_def K g)]
  fun_prop

/-- The exponential `e^{-m_g(x)}` is the integral `∫ e^{-g(x, y)} K(x, dy)`. -/
theorem coe_expNeg_markExponent [IsZeroOrMarkovKernel K] (g : X × Y → ℝ≥0∞) (x : X) :
    (ENNReal.expNeg (markExponent K g x) : ℝ≥0∞) =
      ∫⁻ y, (ENNReal.expNeg (g (x, y)) : ℝ≥0∞) ∂K x := by
  rw [markExponent_def]
  exact ENNReal.coe_expNeg_toENNReal_neg_log (lintegral_coe_expNeg_le_one fun y ↦ g (x, y))

/-! ### Markings -/

/-- `M` is a **`K`-marking** of the random measure `N` under `P`: both are measurable, and on every
event `{N ∈ C}` the integral of `e^{-∫ g dM}` is that of `exp(-∫ m_g dN)`, for every measurable
`g ≥ 0`. For a point process this says that given `N` the marks are independent with laws
`K(x, ·)`. -/
def IsMarking (P : Measure Ω) (N : Ω → Measure X) (M : Ω → Measure (X × Y)) (K : Kernel X Y) :
    Prop :=
  Measurable N ∧ Measurable M ∧
    ∀ C : Set (Measure X), MeasurableSet C → ∀ g : X × Y → ℝ≥0∞, Measurable g →
      ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) ∂P

/-- The definition of a marking, unfolded. -/
theorem isMarking_iff : IsMarking P N M K ↔ Measurable N ∧ Measurable M ∧
    ∀ C : Set (Measure X), MeasurableSet C → ∀ g : X × Y → ℝ≥0∞, Measurable g →
      ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ z, g z ∂M ω) : ℝ≥0∞) ∂P =
        ∫⁻ ω in N ⁻¹' C, (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) ∂P :=
  Iff.rfl

/-- The random measure that is marked is measurable. -/
theorem IsMarking.measurable_left (hM : IsMarking P N M K) : Measurable N := hM.1

/-- A marking is measurable. -/
theorem IsMarking.measurable_right (hM : IsMarking P N M K) : Measurable M := hM.2.1

/-- **The Laplace functional of a marking** of `N` at `g` is that of `N` at the exponent `m_g`. -/
theorem IsMarking.laplaceFunctional_eq (hM : IsMarking P N M K) {g : X × Y → ℝ≥0∞}
    (hg : Measurable g) :
    P.laplaceFunctional M g = P.laplaceFunctional N (markExponent K g) := by
  simpa [Measure.laplaceFunctional_def] using hM.2.2 univ .univ g hg

/-- The counting measure of the present entries of an optional tuple is measurable. -/
private theorem measurable_sum_elim_dirac {ι : Type*} [Countable ι] :
    Measurable fun x : ι → Option X ↦ Measure.sum fun i ↦ (x i).elim 0 Measure.dirac :=
  Measure.measurable_sum.comp <| Measurable.of_eval fun i ↦
    (Option.measurable_elim _ Measure.measurable_dirac).comp (measurable_pi_apply i)

/-- **Conditionally independent marks of an enumeration form a marking.** Let `e` enumerate the
points of `N` almost surely. If, given `e`, the random measure `M` has the law of the points of `e`
with independent marks from `K`, then `M` is a `K`-marking of `N`. -/
theorem isMarking_of_map_eq_compProd {ι : Type*} [Countable ι] [IsMarkovKernel K]
    (hN : Measurable N) (hM : Measurable M) {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum fun i ↦ (e ω i).elim 0 Measure.dirac)
    (hlaw : P.map (fun ω ↦ (e ω, M ω)) = P.map e ⊗ₘ K.optionalTupleMarking ι) :
    IsMarking P N M K := by
  refine ⟨hN, hM, fun C hC g hg ↦ ?_⟩
  by_cases hs : SFinite (P.map e)
  swap
  · rw [Measure.compProd_of_not_sfinite _ _ hs,
      Measure.map_eq_zero_iff (he.prodMk hM).aemeasurable] at hlaw
    simp [hlaw]
  set S : (ι → Option X) → Measure X := fun x ↦ Measure.sum fun i ↦ (x i).elim 0 Measure.dirac
  have hS : Measurable S := measurable_sum_elim_dirac
  have hC' : N ⁻¹' C =ᵐ[P] e ⁻¹' (S ⁻¹' C) := by
    filter_upwards [hae] with ω hω
    exact iff_of_eq (congrArg (· ∈ C) hω)
  have hR : ∀ᵐ ω ∂P.restrict (e ⁻¹' (S ⁻¹' C)),
      (ENNReal.expNeg (∫⁻ x, markExponent K g x ∂N ω) : ℝ≥0∞) =
        ENNReal.expNeg (∫⁻ x, markExponent K g x ∂S (e ω)) :=
    ae_restrict_of_ae (hae.mono fun ω hω ↦ by rw [hω])
  have hg' : Measurable fun μ : Measure (X × Y) ↦ (ENNReal.expNeg (∫⁻ z, g z ∂μ) : ℝ≥0∞) := by
    fun_prop
  rw [setLIntegral_congr hC', setLIntegral_congr hC', lintegral_congr_ae hR,
    ← setLIntegral_map (g := e) (f := fun x ↦
      (ENNReal.expNeg (∫⁻ y, markExponent K g y ∂S x) : ℝ≥0∞)) (hS hC) (by fun_prop) he]
  have h := setLIntegral_map (μ := P) (g := fun ω ↦ (e ω, M ω))
    (f := fun z ↦ (ENNReal.expNeg (∫⁻ y, g y ∂z.2) : ℝ≥0∞)) ((hS hC).prod .univ)
    (hg'.comp (f := Prod.snd) measurable_snd) (he.prodMk hM)
  rw [hlaw, Measure.setLIntegral_compProd (f := fun z ↦ (ENNReal.expNeg (∫⁻ y, g y ∂z.2) : ℝ≥0∞))
    (hg'.comp (f := Prod.snd) measurable_snd) (hS hC) .univ] at h
  simp only [mk_preimage_prod, preimage_univ, inter_univ, Measure.restrict_univ,
    K.lintegral_expNeg_optionalTupleMarking_eq_expNeg_lintegral _ hg, ← markExponent_def] at h
  exact h.symm

/-- **Independent marking of an occurrence enumeration is a marking.** If `e` enumerates the points
of `N` almost surely, then the configuration drawn from `K.optionalTupleMarking ι` at `e ω` is a
`K`-marking of `N`. -/
theorem isMarking_compProd_optionalTupleMarking {ι : Type*} [Countable ι]
    [IsMarkovKernel K] (hN : Measurable N) {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum fun i ↦ (e ω i).elim 0 Measure.dirac) :
    IsMarking (P ⊗ₘ (K.optionalTupleMarking ι).comap e he) (fun z ↦ N z.1) Prod.snd K := by
  by_cases hs : SFinite P
  swap
  · rw [Measure.compProd_of_not_sfinite _ _ hs]
    exact ⟨hN.comp measurable_fst, measurable_snd, by simp⟩
  refine isMarking_of_map_eq_compProd (e := fun z ↦ e z.1) (hN.comp measurable_fst)
    measurable_snd (he.comp measurable_fst)
    ((Measure.quasiMeasurePreserving_fst_compProd P _).ae hae) ?_
  have h := Measure.map_prodMap_compProd_comap P (K.optionalTupleMarking ι) he
  rw [← Function.comp_def e Prod.fst, ← Measure.map_map he measurable_fst, ← Measure.fst,
    Measure.fst_compProd]
  exact h

/-- Independent marks `yₙ` with laws `K(xₙ, ·)`, attached to the points `xₙ` with `n < k`, give the
law of the independent marking of these points. -/
private theorem map_infinitePi_eq_optionalTupleMarking (K : Kernel X Y) [IsMarkovKernel K]
    (k : ℕ∞) (x : ℕ → X) :
    (Measure.infinitePi fun n ↦ K (x n)).map (fun y ↦ Measure.sum fun n : ℕ ↦
        if (n : ℕ∞) < k then Measure.dirac (x n, y n) else 0) =
      K.optionalTupleMarking ℕ fun n ↦ if (n : ℕ∞) < k then some (x n) else none := by
  let F (n : ℕ) (y : Y) : Measure (X × Y) := if (n : ℕ∞) < k then Measure.dirac (x n, y) else 0
  have hF (n : ℕ) : Measurable (F n) := by
    by_cases h : (n : ℕ∞) < k <;> simp only [F, h, ↓reduceIte] <;> fun_prop
  have hKF (n : ℕ) :
      K.optionalMark (if (n : ℕ∞) < k then some (x n) else none) = (K (x n)).map (F n) := by
    by_cases h : (n : ℕ∞) < k
    · ext s hs
      rw [← lintegral_indicator_one hs, K.lintegral_optionalMark _ (measurable_one.indicator hs),
        ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) (hF n)]
      simp [F, h]
    · simp [F, h]
  rw [Kernel.optionalTupleMarking_apply, funext hKF,
    ← Measure.infinitePi_map_pi (fun n ↦ K (x n)) hF,
    Measure.map_map Measure.measurable_sum (by fun_prop)]
  rfl

/-- **Independent marks of an enumerated point process form a marking.** Let `N = ∑_{n < κ} δ_{Xₙ}`,
and let the marks `Yₙ` be, given `(κ, X)`, independent with laws `K(Xₙ, ·)`. Then
`∑_{n < κ} δ_{(Xₙ, Yₙ)}` is a `K`-marking of `N`. -/
theorem isMarking_of_condDistrib [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure P]
    (K : Kernel X Y) [IsMarkovKernel K] (κ : Ω → ℕ∞) (Xs : Ω → ℕ → X) (Ys : Ω → ℕ → Y)
    (hm : Measurable fun ω ↦ (κ ω, Xs ω)) (hY : Measurable Ys)
    (hmark : ∀ᵐ ω ∂P, condDistrib Ys (fun ω ↦ (κ ω, Xs ω)) P (κ ω, Xs ω) =
      Measure.infinitePi fun n ↦ K (Xs ω n)) :
    IsMarking P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (Xs ω n) else 0)
      (fun ω ↦ Measure.sum fun n : ℕ ↦
        if (n : ℕ∞) < κ ω then Measure.dirac (Xs ω n, Ys ω n) else 0) K := by
  let e (z : ℕ∞ × (ℕ → X)) (n : ℕ) : Option X := if (n : ℕ∞) < z.1 then some (z.2 n) else none
  let G (p : (ℕ∞ × (ℕ → X)) × (ℕ → Y)) : Measure (X × Y) :=
    Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < p.1.1 then Measure.dirac (p.1.2 n, p.2 n) else 0
  have hlt (n : ℕ) : MeasurableSet {k : ℕ∞ | (n : ℕ∞) < k} := .of_discrete
  have he : Measurable e := Measurable.of_eval fun n ↦ Measurable.ite
    (measurable_fst (hlt n)) (by fun_prop) measurable_const
  have hG : Measurable G := Measure.measurable_sum.comp <| Measurable.of_eval fun n ↦
    Measurable.ite ((measurable_fst.comp measurable_fst) (hlt n))
      (Measure.measurable_dirac.comp (by fun_prop)) measurable_const
  have hN : (fun ω ↦ Measure.sum fun n : ℕ ↦
      if (n : ℕ∞) < κ ω then Measure.dirac (Xs ω n) else 0) =
      fun ω ↦ Measure.sum fun n ↦ (e (κ ω, Xs ω) n).elim 0 Measure.dirac := by
    funext ω
    refine congrArg Measure.sum (funext fun n ↦ ?_)
    by_cases h : (n : ℕ∞) < κ ω <;> simp [e, h]
  refine isMarking_of_map_eq_compProd ?_ (hG.comp (hm.prodMk hY)) (he.comp hm)
    (ae_of_all _ fun ω ↦ congrFun hN ω) ?_
  · rw [hN]
    exact measurable_sum_elim_dirac.comp (he.comp hm)
  · refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have hmeas : Measurable fun p ↦ f (e p.1, G p) :=
      hf.comp ((he.comp measurable_fst).prodMk hG)
    have hker : Measurable fun x ↦ ∫⁻ μ, f (x, μ) ∂K.optionalTupleMarking ℕ x := by fun_prop
    have hjoint : Measurable fun ω ↦ (e (κ ω, Xs ω), G ((κ ω, Xs ω), Ys ω)) :=
      (he.comp hm).prodMk (hG.comp (hm.prodMk hY))
    refine (lintegral_map hf hjoint).trans ?_
    rw [Measure.lintegral_compProd hf, lintegral_map hker (he.comp hm)]
    trans ∫⁻ p, f (e p.1, G p) ∂P.map fun ω ↦ ((κ ω, Xs ω), Ys ω)
    · rw [lintegral_map hmeas (hm.prodMk hY)]
    rw [← compProd_map_condDistrib hm.aemeasurable hY.aemeasurable,
      Measure.lintegral_compProd hmeas, lintegral_map (by fun_prop) hm]
    refine lintegral_congr_ae (hmark.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω, Function.comp_apply, ← map_infinitePi_eq_optionalTupleMarking,
      lintegral_map (by fun_prop) (by fun_prop)]

/-! ### The intensity of a marking -/

/-- The inequality `1 - e^{-x} ≤ x`, also at `x = ∞`. -/
private theorem one_sub_expNeg_le (x : ℝ≥0∞) : 1 - (ENNReal.expNeg x : ℝ≥0∞) ≤ x := by
  rcases eq_or_ne x ∞ with rfl | hx
  · exact le_top
  rw [← ENNReal.ofReal_toReal hx, ENNReal.coe_expNeg_ofReal ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.one_sub_le_exp_neg x.toReal])

/-- The difference quotients `(1 - e^{-s x}) / s` recover `x` as `s → 0`. -/
private theorem le_liminf_inv_mul_one_sub_expNeg {S : ℕ → ℝ≥0∞} (hS₀ : ∀ n, S n ≠ 0)
    (hS₁ : ∀ n, S n ≠ ∞) (hS : Tendsto S atTop (𝓝 0)) (x : ℝ≥0∞) :
    x ≤ liminf (fun n ↦ (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * x) : ℝ≥0∞))) atTop := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp only [ENNReal.mul_top (hS₀ _), ENNReal.expNeg_top, ENNReal.coe_zero, tsub_zero, mul_one]
    exact (tendsto_inv_iff.2 hS).liminf_eq.ge.trans' (by simp)
  have h₁ : Tendsto (fun n ↦ x * (ENNReal.expNeg (S n * x) : ℝ≥0∞)) atTop (𝓝 x) := by
    have h₂ : Tendsto (fun n ↦ S n * x) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hS (Or.inr hx)
    have h₃ := (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp h₂
    simpa using ENNReal.Tendsto.const_mul h₃ (Or.inr hx)
  refine h₁.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
  calc x * (ENNReal.expNeg (S n * x) : ℝ≥0∞)
      = (S n)⁻¹ * (S n * x * (ENNReal.expNeg (S n * x) : ℝ≥0∞)) := by
        rw [mul_assoc, ENNReal.inv_mul_cancel_left (hS₀ n) (hS₁ n)]
    _ ≤ _ := by gcongr; exact ENNReal.mul_expNeg_le_one_sub_expNeg _

/-- Comparison of means through exponential transforms near `0`: if
`𝔼 e^{-T a} ≤ 𝔼 e^{-S b}` along `S → 0` with `T ≤ r S` and `r → 1`, then `𝔼 b ≤ 𝔼 a`. -/
private theorem lintegral_le_of_lintegral_expNeg_le [IsFiniteMeasure P] {a b : Ω → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) {S T r : ℕ → ℝ≥0∞} (hS₀ : ∀ n, S n ≠ 0)
    (hS₁ : ∀ n, S n ≠ ∞) (hS : Tendsto S atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 1))
    (hT : ∀ n, T n ≤ r n * S n)
    (h : ∀ n, ∫⁻ ω, (ENNReal.expNeg (T n * a ω) : ℝ≥0∞) ∂P ≤
      ∫⁻ ω, (ENNReal.expNeg (S n * b ω) : ℝ≥0∞) ∂P) :
    ∫⁻ ω, b ω ∂P ≤ ∫⁻ ω, a ω ∂P := by
  have hsub {u : Ω → ℝ≥0∞} (hu : Measurable u) :
      ∫⁻ ω, (1 - (ENNReal.expNeg (u ω) : ℝ≥0∞)) ∂P =
        P univ - ∫⁻ ω, (ENNReal.expNeg (u ω) : ℝ≥0∞) ∂P := by
    rw [lintegral_sub (by fun_prop) ((lintegral_coe_expNeg_le u).trans_lt (measure_lt_top P _)).ne
      (ae_of_all _ fun ω ↦ ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)), lintegral_one]
  have hlim : Tendsto (fun n ↦ r n * ∫⁻ ω, a ω ∂P) atTop (𝓝 (∫⁻ ω, a ω ∂P)) := by
    simpa using ENNReal.Tendsto.mul_const hr (Or.inl one_ne_zero)
  calc ∫⁻ ω, b ω ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * b ω) : ℝ≥0∞))) atTop ∂P :=
        lintegral_mono fun ω ↦ le_liminf_inv_mul_one_sub_expNeg hS₀ hS₁ hS (b ω)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * b ω) : ℝ≥0∞)) ∂P) atTop :=
        lintegral_liminf_le fun n ↦ by fun_prop
    _ ≤ liminf (fun n ↦ r n * ∫⁻ ω, a ω ∂P) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        rw [lintegral_const_mul _ (by fun_prop), hsub (hb.const_mul _)]
        calc (S n)⁻¹ * (P univ - ∫⁻ ω, (ENNReal.expNeg (S n * b ω) : ℝ≥0∞) ∂P)
            ≤ (S n)⁻¹ * (P univ - ∫⁻ ω, (ENNReal.expNeg (T n * a ω) : ℝ≥0∞) ∂P) := by
              exact mul_le_mul_right (tsub_le_tsub_left (h n) _) _
          _ ≤ (S n)⁻¹ * (r n * S n * ∫⁻ ω, a ω ∂P) := by
              rw [← hsub (ha.const_mul _), ← lintegral_const_mul _ ha]
              gcongr with ω
              exact (one_sub_expNeg_le _).trans (by gcongr; exact hT n)
          _ = r n * ∫⁻ ω, a ω ∂P := by
              rw [mul_comm (r n), mul_assoc, ENNReal.inv_mul_cancel_left (hS₀ n) (hS₁ n)]
    _ = ∫⁻ ω, a ω ∂P := hlim.liminf_eq

/-- The exponent of a mark for the test `t 1_D`, between multiples of `k(x) = K(x, D_x)`: with
`s = 1 - e^{-t}`, `s k ≤ m ≤ e^t s k`. -/
private theorem markExponent_indicator_bounds [IsMarkovKernel K] {D : Set (X × Y)}
    (hD : MeasurableSet D) {t : ℝ≥0∞} (ht : t ≠ ∞) (x : X) :
    (1 - (ENNReal.expNeg t : ℝ≥0∞)) * K x (Prod.mk x ⁻¹' D) ≤
        markExponent K (D.indicator fun _ ↦ t) x ∧
      markExponent K (D.indicator fun _ ↦ t) x ≤
        (ENNReal.expNeg t : ℝ≥0∞)⁻¹ * (1 - (ENNReal.expNeg t : ℝ≥0∞)) *
          K x (Prod.mk x ⁻¹' D) := by
  set m := markExponent K (D.indicator fun _ ↦ t) x
  have hDx : MeasurableSet (Prod.mk x ⁻¹' D) := measurable_prodMk_left hD
  have hle (u : ℝ≥0∞) : (ENNReal.expNeg u : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one u)
  have hm : (ENNReal.expNeg m : ℝ≥0∞) =
      ∫⁻ y, (ENNReal.expNeg (D.indicator (fun _ ↦ t) (x, y)) : ℝ≥0∞) ∂K x :=
    coe_expNeg_markExponent _ x
  have hsum : (1 - (ENNReal.expNeg t : ℝ≥0∞)) * K x (Prod.mk x ⁻¹' D) +
      ENNReal.expNeg m = 1 := by
    rw [hm, ← lintegral_indicator_const hDx, ← lintegral_add_left (measurable_const.indicator hDx)]
    trans ∫⁻ _, 1 ∂K x
    · refine lintegral_congr fun y ↦ ?_
      by_cases hy : (x, y) ∈ D <;> simp [hy, tsub_add_cancel_of_le (hle t)]
    · simp
  have hone : 1 - (ENNReal.expNeg m : ℝ≥0∞) =
      (1 - (ENNReal.expNeg t : ℝ≥0∞)) * K x (Prod.mk x ⁻¹' D) := by
    exact ENNReal.sub_eq_of_eq_add ENNReal.coe_ne_top hsum.symm
  refine ⟨hone ▸ one_sub_expNeg_le m, ?_⟩
  have hlow : (ENNReal.expNeg t : ℝ≥0∞) ≤ ENNReal.expNeg m := by
    rw [hm]
    calc (ENNReal.expNeg t : ℝ≥0∞) = ∫⁻ _, (ENNReal.expNeg t : ℝ≥0∞) ∂K x := by simp
      _ ≤ _ := lintegral_mono fun y ↦ ENNReal.coe_le_coe.2
        (ENNReal.antitone_expNeg (indicator_le_self' (fun _ _ ↦ zero_le) _))
  have he₀ : (ENNReal.expNeg t : ℝ≥0∞) ≠ 0 := by simpa using ht
  rw [mul_assoc, ← hone, ← ENNReal.mul_le_iff_le_inv he₀ ENNReal.coe_ne_top, mul_comm]
  exact (mul_le_mul_right hlow m).trans (ENNReal.mul_expNeg_le_one_sub_expNeg m)

/-- **The intensity of a marking** (Last–Penrose, Proposition 5.5) of a random measure `N` with
s-finite intensity is the composition product `𝔼 N ⊗ K`. No point structure of `N` is assumed. -/
theorem IsMarking.intensity_eq [IsFiniteMeasure P] [SFinite (P.intensity N)]
    [IsMarkovKernel K] (hM : IsMarking P N M K) : P.intensity M = P.intensity N ⊗ₘ K := by
  ext D hD
  have hk : Measurable fun x ↦ K x (Prod.mk x ⁻¹' D) := Kernel.measurable_kernel_prodMk_left hD
  have hb : Measurable fun ω ↦ M ω D := (Measure.measurable_coe hD).comp hM.2.1
  have ha : Measurable fun ω ↦ ∫⁻ x, K x (Prod.mk x ⁻¹' D) ∂N ω :=
    (Measure.measurable_lintegral hk).comp hM.1
  rw [Measure.intensity_apply hM.2.1.aemeasurable hD, Measure.compProd_apply hD,
    Measure.lintegral_intensity hM.1.aemeasurable hk.aemeasurable]
  let t (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  let s (n : ℕ) : ℝ≥0∞ := 1 - (ENNReal.expNeg (t n) : ℝ≥0∞)
  let r (n : ℕ) : ℝ≥0∞ := (ENNReal.expNeg (t n) : ℝ≥0∞)⁻¹
  have ht₀ (n : ℕ) : t n ≠ 0 := by simp [t]
  have ht₁ (n : ℕ) : t n ≠ ∞ := by simp [t]
  have ht : Tendsto t atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hs₀ (n : ℕ) : s n ≠ 0 := (tsub_pos_of_lt (ENNReal.expNeg_lt_one (ht₀ n))).ne'
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      fun n ↦ one_sub_expNeg_le (t n)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa using (ENNReal.tendsto_coe.2
      (ENNReal.continuous_expNeg.continuousAt.tendsto.comp ht)).inv
  have hL (n : ℕ) : ∫⁻ ω, (ENNReal.expNeg (t n * M ω D) : ℝ≥0∞) ∂P =
      ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, markExponent K (D.indicator fun _ ↦ t n) x ∂N ω) : ℝ≥0∞) ∂P := by
    rw [← Measure.laplaceFunctional_indicator_const P M hD,
      hM.laplaceFunctional_eq (measurable_const.indicator hD), Measure.laplaceFunctional_def]
  apply le_antisymm
  · refine lintegral_le_of_lintegral_expNeg_le (T := fun n ↦ r n * s n) ha hb ht₀ ht₁ ht hr
      (fun n ↦ by gcongr; exact one_sub_expNeg_le (t n)) fun n ↦ ?_
    rw [hL]
    refine lintegral_mono fun ω ↦ ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
    rw [← lintegral_const_mul _ hk]
    exact lintegral_mono fun x ↦ (markExponent_indicator_bounds hD (ht₁ n) x).2
  · refine lintegral_le_of_lintegral_expNeg_le (T := t) hb ha hs₀
      (fun n ↦ ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hs hr (fun n ↦ ?_) fun n ↦ ?_
    · rw [← ENNReal.mul_le_iff_le_inv (by simpa using ht₁ n) ENNReal.coe_ne_top, mul_comm]
      exact ENNReal.mul_expNeg_le_one_sub_expNeg (t n)
    · rw [hL]
      refine lintegral_mono fun ω ↦ ENNReal.coe_le_coe.2 (ENNReal.antitone_expNeg ?_)
      rw [← lintegral_const_mul _ hk]
      exact lintegral_mono fun x ↦ (markExponent_indicator_bounds hD (ht₁ n) x).1

end TauCeti.Probability
