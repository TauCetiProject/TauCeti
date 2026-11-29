/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.Probability.HasLaw
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Integrals over finite product measures

This file collects integration results for finite product measures. In addition to the lower
integral product formula, it gives a Fubini identity obtained by refreshing two coordinates with
independent samples.

The `ℝ≥0∞`-valued companion of Mathlib's `MeasureTheory.integral_fintype_prod_eq_prod`: over
`MeasureTheory.Measure.pi`, the lower integral of a product `∏ i, f i (x i)` of functions each
depending on a single coordinate is the product of the one-dimensional lower integrals.

Mathlib proves the Bochner version (and the matching integrability statements) but not this one,
even though the `ℝ≥0∞` version needs no integrability hypothesis at all, since every factor is
automatically "integrable" in the lower-integral sense. The proof is the same induction as
Mathlib's: reduce a `Fin (n + 1)`-indexed product to a binary product measure along
`MeasureTheory.measurePreserving_piFinSuccAbove`, split it with
`MeasureTheory.lintegral_prod_mul`, and transfer an arbitrary `Fintype` index to `Fin` along
`MeasureTheory.measurePreserving_piCongrLeft`.

The coordinate replacement bounds use `TauCeti.measurePreserving_piSplitAt` to isolate one
coordinate at a time before applying Fubini. For finite products of probability measures,
summing these bounds controls the difference of the product integrals.

## Main statements

* `TauCeti.lintegral_fintype_prod_eq_prod`: the product formula, for measurable factors.
* `TauCeti.lintegral_fintype_prod_eq_prod₀`: the same for almost everywhere measurable factors.
* `TauCeti.lintegral_pi_update`: refreshing a coordinate preserves lower integrals.
* `TauCeti.ae_memLp_pi_update`: almost every refreshed coordinate slice is in `Lᵖ`.
* `TauCeti.integral_pi_eq_integral_integral_update`: the two-coordinate Fubini
  identity.
* `TauCeti.integral_pi_succ`: splitting off the zeroth coordinate of a finite product measure.
* `MeasureTheory.Measure.integral_pi_fin_succ_eq_integral_integral_finCons`: the iterated form
  of `TauCeti.integral_pi_succ` for a constant family, with `Fin.cons` in place of the equivalence.
* `MeasureTheory.Measure.integrable_comp_finCons_of_abs_le`: a bounded measurable function
  composed with `Fin.cons` is integrable on the head-tail product.
* `TauCeti.integrable_pi_succ`: the integrability counterpart of `TauCeti.integral_pi_succ`.
* `TauCeti.integral_integral_update_pi`: the one-coordinate Fubini identity.
* `TauCeti.integral_pi_sum_mul`: Fubini over a sum of index types, for a product of a function of
  each block of coordinates.
* `TauCeti.setIntegral_prod_le_exp_mul_pow`: the exponential-moment (Chernoff) bound for the
  integral of `∏ i, g (x i)` over the half-space `∑ i, x i ≤ s`, by the `card ι`-th power of the
  one-dimensional integral of `exp (-(l * x)) * g x`.
* `TauCeti.norm_integral_pi_sub_integral_pi_le_of_eq_off` and
  `TauCeti.norm_integral_pi_sub_integral_pi_le_of_ae_slice_le`: bounds for replacing one coordinate
  or all coordinates of a product measure.
* `TauCeti.integral_pi_comp_perm`: a function invariant under a permutation of the coordinates
  has the same integral under the product measure and under the product of the permuted factors.
* `TauCeti.integral_norm_prod_mul_pow_le`: an integral weighted by the finite supremum of
  coordinate weights is bounded by the product of the corresponding coordinate estimates.
* `TauCeti.ae_slice_pi_eq_zero`: for a binary kernel whose second-variable slices are a.e.
  integrable with integral zero, fixing one coordinate and integrating another against
  `Measure.pi μ` yields an a.e. integrable function with integral zero.
-/

public section

open Function MeasureTheory MeasureTheory.Measure

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- Refreshing one coordinate with an independent sample preserves the lower integral over a
finite product of probability measures. -/
theorem lintegral_pi_update (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ≥0∞} (hg : Measurable g) (i : ι) :
    (∫⁻ x, ∫⁻ y, g (Function.update x i y) ∂μ i ∂Measure.pi μ) =
      ∫⁻ x, g x ∂Measure.pi μ := by
  have hm : Measurable (fun q : (∀ j, α j) × α i ↦ g (Function.update q.1 i q.2)) :=
    hg.comp measurable_update'
  apply lintegral_eq_of_lmarginal_eq (μ := μ) {i} hm.lintegral_prod_right hg
  simp only [lmarginal_singleton]
  funext x
  simp only [Function.update_idem]
  simp

/-- For an `Lᵖ` function on a finite product of sigma-finite measures, almost every one-coordinate
slice obtained by an independent refresh at a probability coordinate is again in `Lᵖ`. -/
theorem ae_memLp_pi_update {E : Type*} [NormedAddCommGroup E] (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] (i : ι) [IsProbabilityMeasure (μ i)] {p : ℝ≥0∞}
    {g : (∀ i, α i) → E} (hL : MemLp g p (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ, MemLp (fun y ↦ g (Function.update x i y)) p (μ i) :=
  (hL.comp_measurePreserving (measurePreserving_update_prod_pi μ i)).ae_memLp_prod_right

/-- **Fubini after a two-coordinate refresh.** An integral against a finite product of sigma-finite
measures is an outer integral over the assignment and an inner integral over a fresh independent
pair placed at the two distinct probability coordinates `a` and `b`. -/
theorem integral_pi_eq_integral_integral_update {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {a b : ι}
    [IsProbabilityMeasure (μ a)] [IsProbabilityMeasure (μ b)] (hab : a ≠ b)
    {f : (∀ i, α i) → E} (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂(Measure.pi μ) =
      ∫ z, (∫ p : α a × α b, f (update (update z a p.1) b p.2) ∂(μ a).prod (μ b))
        ∂(Measure.pi μ) := by
  set g : ((∀ i, α i) × α a × α b) → (∀ i, α i) :=
    fun w => update (update w.1 a w.2.1) b w.2.2
  have hmp := measurePreserving_update_update μ hab
  have hcomp : Integrable (fun w => f (g w)) ((Measure.pi μ).prod ((μ a).prod (μ b))) :=
    hmp.integrable_comp_of_integrable hf
  have hae : AEStronglyMeasurable f
      (Measure.map g ((Measure.pi μ).prod ((μ a).prod (μ b)))) := by
    rw [hmp.map_eq]
    exact hf.aestronglyMeasurable
  calc ∫ x, f x ∂(Measure.pi μ)
      = ∫ x, f x ∂(Measure.map g ((Measure.pi μ).prod ((μ a).prod (μ b)))) := by
        rw [hmp.map_eq]
    _ = ∫ w, f (g w) ∂((Measure.pi μ).prod ((μ a).prod (μ b))) :=
        integral_map hmp.measurable.aemeasurable hae
    _ = ∫ z, (∫ p : α a × α b, f (update (update z a p.1) b p.2) ∂(μ a).prod (μ b))
          ∂(Measure.pi μ) := integral_prod _ hcomp

/-- Averaging an integrable function over a freshly resampled probability coordinate preserves its
expectation under `Measure.pi`. -/
theorem integral_integral_update_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) [IsProbabilityMeasure (μ i)]
    {h : (∀ j, α j) → E} (hh : Integrable h (Measure.pi μ)) :
    ∫ x, ∫ y, h (Function.update x i y) ∂μ i ∂Measure.pi μ = ∫ x, h x ∂Measure.pi μ := by
  have hmp := measurePreserving_update_prod_pi μ i
  have hint := hmp.integrable_comp_of_integrable hh
  refine (integral_prod _ hint).symm.trans ?_
  exact hmp.hasLaw.integral_comp hh.aestronglyMeasurable

/-- The product formula for a `Fin n`-indexed product measure, by induction on `n`. -/
private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Fin n → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      -- Peel off the zeroth coordinate: `Measure.pi μ` becomes a binary product measure.
      have hprodm : Measurable fun z : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
          ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j) :=
        Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
      calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
          = ∫⁻ x : ∀ i, α i, f 0 ((MeasurableEquiv.piFinSuccAbove α 0 x).1)
              * ∏ j, f ((0 : Fin (n + 1)).succAbove j)
                  ((MeasurableEquiv.piFinSuccAbove α 0 x).2 j) ∂Measure.pi μ :=
            lintegral_congr fun x => Fin.prod_univ_succAbove (fun i => f i (x i)) 0
        _ = ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
              ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
            ((measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv
              (fun z : α 0 × ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
                f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j))
              (MeasurableEquiv.piFinSuccAbove α 0)).symm
        _ = (∫⁻ y, f 0 y ∂μ 0)
              * ∫⁻ z, ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j)
                  ∂Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j) :=
            lintegral_prod_mul (hf 0).aemeasurable hprodm.aemeasurable
        _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ j, ∫⁻ y, f ((0 : Fin (n + 1)).succAbove j) y
              ∂μ ((0 : Fin (n + 1)).succAbove j) := by rw [ih fun j => hf _]
        _ = ∏ i, ∫⁻ y, f i y ∂μ i :=
            (Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂μ i) 0).symm

/-- **The product formula for lower integrals over a finite product measure.** The lower integral
of `∏ i, f i (x i)` against `MeasureTheory.Measure.pi μ` is `∏ i, ∫⁻ y, f i y ∂μ i`.

This is the `ℝ≥0∞` analogue of `MeasureTheory.integral_fintype_prod_eq_prod`; unlike the Bochner
statement it needs no integrability of the factors. See
`TauCeti.lintegral_fintype_prod_eq_prod₀` for the almost everywhere measurable version, which is
obtained from this one by passing to measurable representatives. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι]
    {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  -- Transfer the index type to `Fin (card ι)` and apply the `Fin`-indexed statement.
  let e := (Fintype.equivFin ι).symm
  calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
      = ∫⁻ y : ∀ j, α (e j), ∏ i, f i (MeasurableEquiv.piCongrLeft α e y i)
          ∂Measure.pi fun j => μ (e j) :=
        (measurePreserving_piCongrLeft μ e).lintegral_map_equiv _
          (MeasurableEquiv.piCongrLeft α e)
    _ = ∫⁻ y : ∀ j, α (e j), ∏ j, f (e j) (y j) ∂Measure.pi fun j => μ (e j) := by
        refine lintegral_congr fun y => ?_
        rw [← e.prod_comp fun i => f i (MeasurableEquiv.piCongrLeft α e y i)]
        exact Finset.prod_congr rfl fun j _ => by
          simp [MeasurableEquiv.piCongrLeft_apply_apply]
    _ = ∏ j, ∫⁻ z, f (e j) z ∂μ (e j) := lintegral_fin_nat_prod_eq_prod fun j => hf _
    _ = ∏ i, ∫⁻ y, f i y ∂μ i := e.prod_comp fun i => ∫⁻ y, f i y ∂μ i

/-- **The product formula for lower integrals over a finite product measure**, for almost
everywhere measurable factors; see `TauCeti.lintegral_fintype_prod_eq_prod` for the measurable
version. -/
theorem lintegral_fintype_prod_eq_prod₀ {ι : Type*} [Fintype ι] {α : ι → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  -- Each factor may be replaced by a measurable representative: a `μ i`-null exceptional set
  -- pulls back to a `Measure.pi μ`-null one along the `i`-th coordinate.
  have hae : ∀ᵐ x : ∀ i, α i ∂Measure.pi μ, ∀ i, f i (x i) = (hf i).mk (f i) (x i) :=
    Filter.eventually_all.2 fun i => tendsto_eval_ae_ae.eventually (hf i).ae_eq_mk
  rw [lintegral_congr_ae (hae.mono fun x hx => Finset.prod_congr rfl fun i _ => hx i),
    lintegral_fintype_prod_eq_prod μ fun i => (hf i).measurable_mk]
  exact Finset.prod_congr rfl fun i _ => (lintegral_congr_ae (hf i).ae_eq_mk).symm

/-- **Fubini over a sum of index types.** Over a finite product measure indexed by `ι ⊕ ι'`, the
integral of a function of the `ι` coordinates times a function of the `ι'` coordinates is the
product of the two integrals. -/
theorem integral_pi_sum_mul {ι ι' : Type*} [Fintype ι] [Fintype ι'] {α : ι ⊕ ι' → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {L : Type*} [RCLike L] (f : (∀ i, α (.inl i)) → L) (g : (∀ i, α (.inr i)) → L) :
    ∫ x, f (fun i => x (.inl i)) * g (fun i => x (.inr i)) ∂Measure.pi μ =
      (∫ y, f y ∂Measure.pi fun i => μ (.inl i)) * ∫ y, g y ∂Measure.pi fun i => μ (.inr i) := by
  rw [← (measurePreserving_sumPiEquivProdPi_symm μ).integral_comp']
  exact integral_prod_mul f g

/-- **Exponential-moment bound over a half-space.** For a nonnegative weight `g` on `ℝ` and
`0 ≤ l` such that `exp (-(l * x)) * g x` is integrable, the integral of `∏ i, g (x i)` over the
half-space `∑ i, x i ≤ s` of `ι → ℝ` is at most
`exp (l * s) * (∫ x, exp (-(l * x)) * g x) ^ card ι`. No integrability of `g` itself is
assumed. -/
theorem setIntegral_prod_le_exp_mul_pow {ι : Type*} [Fintype ι] {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) {l : ℝ} (hl : 0 ≤ l)
    (hint : Integrable fun x ↦ Real.exp (-(l * x)) * g x) (s : ℝ) :
    ∫ x in {x : ι → ℝ | ∑ i, x i ≤ s}, ∏ i, g (x i) ≤
      Real.exp (l * s) * (∫ x, Real.exp (-(l * x)) * g x) ^ Fintype.card ι := by
  -- On the half-space `1 ≤ exp (l * (s - ∑ i, x i))`. After multiplying by this factor the
  -- integrand `F` splits into a product over the coordinates, whose integral over all of
  -- `ι → ℝ` is the `card ι`-th power of a one-dimensional integral.
  set F : (ι → ℝ) → ℝ := fun x ↦ Real.exp (l * s) * ∏ i, (Real.exp (-(l * x i)) * g (x i))
  have hF : Integrable F := (Integrable.fintype_prod fun _ ↦ hint).const_mul _
  have hF₀ : ∀ x, 0 ≤ F x := fun x ↦
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le
      (hg _))
  have hS : MeasurableSet {x : ι → ℝ | ∑ i, x i ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  calc ∫ x in {x : ι → ℝ | ∑ i, x i ≤ s}, ∏ i, g (x i)
      ≤ ∫ x in {x : ι → ℝ | ∑ i, x i ≤ s}, F x := by
        refine integral_mono_of_nonneg (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hg _)
          hF.integrableOn (ae_restrict_of_forall_mem hS fun x (hx : ∑ i, x i ≤ s) ↦ ?_)
        -- `F x = exp (l * (s - ∑ i, x i)) * ∏ i, g (x i)`, and the exponent is nonnegative.
        simp only [F, Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_left (Finset.prod_nonneg fun i _ ↦ hg _) (Real.one_le_exp ?_)
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        nlinarith
    _ ≤ ∫ x, F x := setIntegral_le_integral hF (.of_forall hF₀)
    _ = _ := by
      rw [integral_const_mul,
        integral_fintype_prod_volume_eq_pow fun x ↦ Real.exp (-(l * x)) * g x]

/-- Integrating over a finite product measure on `Fin (n + 1)` splits off the zeroth coordinate.
The remaining coordinates retain their dependent types, and the codomain of `f` can be any real
normed space. -/
theorem integral_pi_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (∀ i, α i) → E) :
    ∫ x, f x ∂Measure.pi μ =
      ∫ p : α 0 × (∀ i : Fin n, α (Fin.succAbove (0 : Fin (n + 1)) i)),
        f ((MeasurableEquiv.piFinSuccAbove α 0).symm p)
          ∂((μ 0).prod (Measure.pi fun i ↦ μ (Fin.succAbove (0 : Fin (n + 1)) i))) := by
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']

/-- Integration over the product of `n + 1` copies of a measure splits into the integral over the
first coordinate inside the integral over the remaining ones. -/
theorem _root_.MeasureTheory.Measure.integral_pi_fin_succ_eq_integral_integral_finCons
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [SigmaFinite ν] {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (Fin (n + 1) → β) → E)
    (hF : Integrable (fun p : β × (Fin n → β) => F (Fin.cons p.1 p.2))
      (ν.prod (Measure.pi fun _ : Fin n => ν))) :
    ∫ x, F x ∂Measure.pi (fun _ : Fin (n + 1) => ν) =
      ∫ w, ∫ a, F (Fin.cons a w) ∂ν ∂Measure.pi (fun _ : Fin n => ν) := by
  have hF' : Integrable (fun p : β × (Fin n → β) =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => β) 0).symm p))
      (ν.prod (Measure.pi fun _ : Fin n => ν)) := by
    simpa only [fun p : β × (Fin n → β) =>
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2] using hF
  rw [integral_pi_succ (fun _ : Fin (n + 1) => ν), integral_prod_symm _ hF']
  simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

/-- A bounded measurable function on `Fin (n + 1) → β`, composed with `Fin.cons`, is integrable
on the product of the first coordinate and the remaining ones. -/
theorem _root_.MeasureTheory.Measure.integrable_comp_finCons_of_abs_le
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsFiniteMeasure ν] {n : ℕ}
    {F : (Fin (n + 1) → β) → ℝ} {K : ℝ}
    (hF : Measurable F) (hFb : ∀ x, |F x| ≤ K) :
    Integrable (fun p : β × (Fin n → β) => F (Fin.cons p.1 p.2))
      (ν.prod (Measure.pi fun _ : Fin n => ν)) := by
  refine (integrable_const K).mono' hF.comp_finCons.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  simpa using hFb (Fin.cons p.1 p.2)

/-- Integrability under a finite product measure on `Fin (n + 1)` transfers to the product of the
zeroth marginal with the product measure of the remaining coordinates, the integrability
counterpart of `integral_pi_succ`. -/
theorem integrable_pi_succ {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {E : Type*} [NormedAddCommGroup E]
    {f : (∀ i, α i) → E} (hf : Integrable f (Measure.pi μ)) :
    Integrable (fun p : α 0 × (∀ i : Fin n, α (Fin.succAbove (0 : Fin (n + 1)) i)) ↦
        f ((MeasurableEquiv.piFinSuccAbove α 0).symm p))
      ((μ 0).prod (Measure.pi fun i ↦ μ (Fin.succAbove (0 : Fin (n + 1)) i))) :=
  (measurePreserving_piFinSuccAbove μ 0).symm.integrable_comp_of_integrable hf

/-- Given a binary kernel `g : α a → α b → F` whose slices `g x` are integrable with integral zero
for `μ a`-a.e. `x`, for `Measure.pi μ`-a.e. `z` the map `w ↦ g (z a) (w b)` is
`Measure.pi μ`-integrable with integral zero. -/
theorem ae_slice_pi_eq_zero {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ι} {g : α a → α b → F}
    (hae_int : ∀ᵐ x ∂μ a, Integrable (g x) (μ b)) (hae_zero : ∀ᵐ x ∂μ a, ∫ y, g x y ∂μ b = 0) :
    ∀ᵐ z ∂Measure.pi μ, Integrable (fun w : ∀ i, α i ↦ g (z a) (w b)) (Measure.pi μ) ∧
      ∫ w : ∀ i, α i, g (z a) (w b) ∂Measure.pi μ = 0 := by
  filter_upwards [(measurePreserving_eval μ a).quasiMeasurePreserving.ae hae_int,
    (measurePreserving_eval μ a).quasiMeasurePreserving.ae hae_zero] with z hz_int hz_zero
  have heval := (measurePreserving_eval μ b).map_eq
  have ha : AEMeasurable (Function.eval b) (Measure.pi μ) := (measurable_pi_apply b).aemeasurable
  exact ⟨(integrable_map_measure (heval ▸ hz_int.aestronglyMeasurable) ha).mp (heval.symm ▸ hz_int),
    (heval ▸ integral_map ha (heval ▸ hz_int.aestronglyMeasurable)).symm.trans hz_zero⟩

/-- **Symmetric integrands do not see the order of the factors.** A function on `ι → β` that is
invariant under precomposition with a permutation `σ` has the same integral under the product
measure `Measure.pi μ` and under the product `Measure.pi (μ ∘ σ)` of the permuted factors. -/
theorem integral_pi_comp_perm {ι β E : Type*} [Fintype ι] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ι → Measure β) [∀ i, SigmaFinite (μ i)]
    (σ : Equiv.Perm ι) {g : (ι → β) → E} (hg : ∀ x, g (x ∘ σ) = g x) :
    ∫ x, g x ∂Measure.pi (fun i ↦ μ (σ i)) = ∫ x, g x ∂Measure.pi μ := by
  rw [← (measurePreserving_piCongrLeft μ σ).integral_comp']
  congr 1
  funext x
  rw [MeasurableEquiv.coe_piCongrLeft, ← hg (Equiv.piCongrLeft _ σ x)]
  congr 1
  funext i
  exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ β) σ x i).symm

section Replacement

open Finset

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (∀ i, α i) → E}

/-- When two finite product laws differ only in one coordinate and their common background
has finite mass, an almost-everywhere bound on the difference of the two slice integrals,
multiplied by the background mass, bounds the difference of the product integrals. -/
theorem norm_integral_pi_sub_integral_pi_le_of_eq_off
    (μ ν : ∀ j, Measure (α j)) [∀ j, SigmaFinite (μ j)] [∀ j, SigmaFinite (ν j)]
    (i : ι) [IsFiniteMeasure (Measure.pi fun j : {j // j ≠ i} ↦ μ j)]
    (heq : ∀ j ≠ i, μ j = ν j)
    (hμ : Integrable f (Measure.pi μ)) (hν : Integrable f (Measure.pi ν)) {C : ℝ}
    (hC : ∀ᵐ x ∂Measure.pi (fun j : {j // j ≠ i} ↦ μ j),
      ‖(∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂μ i) -
      ∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂ν i‖ ≤ C) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      C * (Measure.pi fun j : {j // j ≠ i} ↦ μ j).real Set.univ := by
  let e := MeasurableEquiv.piSplitAt i α
  have hr : (fun j : {j // j ≠ i} ↦ ν j) = (fun j : {j // j ≠ i} ↦ μ j) :=
    funext fun j ↦ (heq j j.property).symm
  have hprod (ρ : ∀ j, Measure (α j)) [∀ j, SigmaFinite (ρ j)]
      (hint : Integrable f (Measure.pi ρ)) :
      Integrable (fun p ↦ f (e.symm p)) ((ρ i).prod (Measure.pi fun j : {j // j ≠ i} ↦ ρ j)) ∧
        (∫ x, f x ∂Measure.pi ρ) = ∫ p, f (e.symm p)
          ∂((ρ i).prod (Measure.pi fun j : {j // j ≠ i} ↦ ρ j)) := by
    have he := MeasurePreserving.symm e (measurePreserving_piSplitAt ρ i)
    exact ⟨he.integrable_comp_of_integrable hint, (he.integral_comp' f).symm⟩
  obtain ⟨hμ', hμeq⟩ := hprod μ hμ
  obtain ⟨hν', hνeq⟩ := hprod ν hν
  rw [hμeq, hνeq, hr]
  rw [hr] at hν'
  rw [← integral_prod_swap (μ := μ i) (fun p ↦ f (e.symm p)),
    ← integral_prod_swap (μ := ν i) (fun p ↦ f (e.symm p))]
  exact norm_integral_prod_sub_integral_prod_le_of_ae hμ'.swap hν'.swap hC

/-- For finite products of probability measures, the sum of bounds on the changes in the
one-coordinate integrals bounds the change of the product integral. Each bound need only hold
almost everywhere under the corresponding product of the other coordinates. The integrand must
be integrable under all intermediate product laws. -/
theorem norm_integral_pi_sub_integral_pi_le_of_ae_slice_le
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)]
    (hf : ∀ s : Finset ι, Integrable f (Measure.pi fun i ↦ if i ∈ s then ν i else μ i))
    (C : ι → ℝ)
    (hC : ∀ (s : Finset ι) (i : ι), i ∉ s →
      ∀ᵐ x ∂Measure.pi (fun j : {j // j ≠ i} ↦ if j.val ∈ s then ν j else μ j),
      ‖(∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂μ i) -
      ∫ t, f ((MeasurableEquiv.piSplitAt i α).symm (t, x)) ∂ν i‖ ≤ C i) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤ ∑ i, C i := by
  let ρ (s : Finset ι) (i : ι) := if i ∈ s then ν i else μ i
  have (s : Finset ι) (i : ι) : IsProbabilityMeasure (ρ s i) := by
    dsimp [ρ]
    split <;> infer_instance
  let F (s : Finset ι) := ∫ x, f x ∂Measure.pi (ρ s)
  have hstep (s : Finset ι) (i : ι) (hi : i ∉ s) : ‖F s - F (insert i s)‖ ≤ C i := by
    have hstep := norm_integral_pi_sub_integral_pi_le_of_eq_off (ρ s) (ρ (insert i s)) i
      (fun j hj ↦ by simp [ρ, hj]) (hf s) (hf (insert i s)) (C := C i) (by
        simpa only [ρ, hi, mem_insert_self, ite_true, ite_false] using hC s i hi)
    simpa only [probReal_univ, mul_one, F] using hstep
  have h (s : Finset ι) : ‖F ∅ - F s‖ ≤ ∑ i ∈ s, C i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi]
      exact (norm_sub_le_norm_sub_add_norm_sub (F ∅) (F s) (F (insert i s))).trans
        (by linarith [hstep s i hi])
  simpa [F, ρ] using h univ

end Replacement

/-- The weighted product is dominated by its placewise weighted majorant. -/
theorem prod_norm_mul_iSup_pow_le {ι : Type*} [Fintype ι]
    {G E : ι → Type*} [∀ τ, SeminormedAddCommGroup (E τ)]
    (m' : (τ : ι) → G τ → E τ) (nrm : (τ : ι) → G τ → ℝ)
    (hnrm : ∀ τ x, 0 ≤ nrm τ x) (A : ℕ) (h : (τ : ι) → G τ) :
    (∏ τ, ‖m' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A ≤
      ∏ τ, (‖m' τ (h τ)‖ * (max 1 (nrm τ (h τ))) ^ A) := by
  rw [Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  exact iSup_pow_le_prod_max_one_pow _ (fun τ ↦ hnrm τ (h τ)) A

/-- Placewise integrability supplies the global weighted-product measurability. -/
theorem aestronglyMeasurable_prod_norm_mul_iSup_pow {ι : Type*} [Fintype ι]
    {G E : ι → Type*} [∀ τ, MeasurableSpace (G τ)] [∀ τ, SeminormedAddCommGroup (E τ)]
    {μ : (τ : ι) → Measure (G τ)} [∀ τ, SigmaFinite (μ τ)]
    (m' : (τ : ι) → G τ → E τ) (nrm : (τ : ι) → G τ → ℝ)
    (hnrm_meas : ∀ τ, Measurable (nrm τ)) (A : ℕ)
    (hint : ∀ τ, Integrable (fun x ↦ ‖m' τ x‖ * (max 1 (nrm τ x)) ^ A) (μ τ)) :
    AEStronglyMeasurable (fun h : (τ : ι) → G τ ↦
      (∏ τ, ‖m' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A) (Measure.pi μ) := by
  let V (h : (τ : ι) → G τ) := ∏ τ, (max 1 (nrm τ (h τ))) ^ A
  let Q (h : (τ : ι) → G τ) := ∏ τ, (‖m' τ (h τ)‖ * (max 1 (nrm τ (h τ))) ^ A)
  have hQ : Integrable Q (Measure.pi μ) := Integrable.fintype_prod_dep hint
  have hn (τ : ι) : Measurable (fun h : (σ : ι) → G σ ↦ nrm τ (h τ)) :=
    (hnrm_meas τ).comp (measurable_pi_apply τ)
  have hV : Measurable V := Finset.measurable_fun_prod Finset.univ fun τ _ ↦
    (measurable_const.max (hn τ)).pow_const A
  have hV_pos (h : (τ : ι) → G τ) : 0 < V h := Finset.prod_pos fun τ _ ↦
    pow_pos (zero_lt_one.trans_le (le_max_left _ _)) A
  have heq (h : (τ : ι) → G τ) :
      (∏ τ, ‖m' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A =
        Q h * (⨆ τ, nrm τ (h τ)) ^ A / V h := by
    dsimp only [Q, V]
    rw [Finset.prod_mul_distrib]
    symm
    rw [div_eq_mul_inv]
    calc
      _ = ((∏ τ, ‖m' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A) *
          ((∏ τ, (max 1 (nrm τ (h τ))) ^ A) *
            (∏ τ, (max 1 (nrm τ (h τ))) ^ A)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hV_pos h).ne', mul_one]
  have hfun : (fun h : (τ : ι) → G τ ↦
      (∏ τ, ‖m' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A) =
      (fun h ↦ Q h * (⨆ τ, nrm τ (h τ)) ^ A / V h) := funext heq
  rw [hfun]
  exact (hQ.aestronglyMeasurable.mul
    ((Measurable.iSup hn).pow_const A).aestronglyMeasurable).div₀ hV.aestronglyMeasurable

/-- The common-weight form of the product estimate has no cardinality loss. -/
theorem integral_norm_prod_mul_pow_le {ι : Type*} [Fintype ι]
    {G E E' : ι → Type*} [∀ τ, MeasurableSpace (G τ)]
    [∀ τ, SeminormedAddCommGroup (E τ)] [∀ τ, SeminormedAddCommGroup (E' τ)]
    {μ : (τ : ι) → Measure (G τ)} [∀ τ, SigmaFinite (μ τ)]
    (m_u : (τ : ι) → G τ → E τ) (m_u' : (τ : ι) → G τ → E' τ)
    (nrm : (τ : ι) → G τ → ℝ) (c : ι → ℝ) (A : ℕ)
    (hnrm_meas : ∀ τ, Measurable (nrm τ)) (hnrm : ∀ τ x, 0 ≤ nrm τ x)
    (hint : ∀ τ, Integrable (fun x ↦ ‖m_u' τ x‖ * (max 1 (nrm τ x)) ^ A) (μ τ))
    (hle : ∀ τ, ∫ x, ‖m_u' τ x‖ * (max 1 (nrm τ x)) ^ A ∂μ τ ≤
      c τ * ∫ x, ‖m_u τ x‖ ^ 2 ∂μ τ) :
    Integrable (fun h : (τ : ι) → G τ ↦
        (∏ τ, ‖m_u' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A) (Measure.pi μ) ∧
      ∫ h, (∏ τ, ‖m_u' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A ∂Measure.pi μ ≤
        (∏ τ, c τ) * ∫ h, (∏ τ, ‖m_u τ (h τ)‖) ^ 2 ∂Measure.pi μ := by
  have hprod_int : Integrable (fun h : (τ : ι) → G τ ↦
      ∏ τ, (‖m_u' τ (h τ)‖ * (max 1 (nrm τ (h τ))) ^ A)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep hint
  have hbound (h : (τ : ι) → G τ) :
      (∏ τ, ‖m_u' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A ≤
        ∏ τ, (‖m_u' τ (h τ)‖ * (max 1 (nrm τ (h τ))) ^ A) :=
    prod_norm_mul_iSup_pow_le m_u' nrm hnrm A h
  have htarget_int : Integrable (fun h : (τ : ι) → G τ ↦
      (∏ τ, ‖m_u' τ (h τ)‖) * (⨆ τ, nrm τ (h τ)) ^ A) (Measure.pi μ) := by
    apply hprod_int.mono'
      (aestronglyMeasurable_prod_norm_mul_iSup_pow m_u' nrm hnrm_meas A hint)
    apply Filter.Eventually.of_forall
    intro h
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (pow_nonneg (Real.iSup_nonneg fun τ ↦ hnrm τ (h τ)) A))]
    exact hbound h
  have hsq : ∫ h, (∏ τ, ‖m_u τ (h τ)‖) ^ 2 ∂Measure.pi μ =
      ∏ τ, ∫ x, ‖m_u τ x‖ ^ 2 ∂μ τ := by
    calc
      _ = ∫ h, ∏ τ, ‖m_u τ (h τ)‖ ^ 2 ∂Measure.pi μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun h ↦
          (Finset.prod_pow Finset.univ 2 fun τ ↦ ‖m_u τ (h τ)‖).symm
      _ = _ := by
        rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := μ)
          (fun τ x ↦ ‖m_u τ x‖ ^ 2)]
  refine ⟨htarget_int, ?_⟩
  calc
    _ ≤ ∫ h, ∏ τ, (‖m_u' τ (h τ)‖ * (max 1 (nrm τ (h τ))) ^ A)
        ∂Measure.pi μ := integral_mono htarget_int hprod_int hbound
    _ = ∏ τ, ∫ x, ‖m_u' τ x‖ * (max 1 (nrm τ x)) ^ A ∂μ τ := by
      rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := μ)
        (fun τ x ↦ ‖m_u' τ x‖ * (max 1 (nrm τ x)) ^ A)]
    _ ≤ ∏ τ, (c τ * ∫ x, ‖m_u τ x‖ ^ 2 ∂μ τ) := by
      apply Finset.prod_le_prod₀
      · intro τ _
        exact integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _)
          (pow_nonneg (zero_le_one.trans (le_max_left _ _)) A)
      · intro τ _
        exact hle τ
    _ = _ := by rw [Finset.prod_mul_distrib, hsq]

end TauCeti
