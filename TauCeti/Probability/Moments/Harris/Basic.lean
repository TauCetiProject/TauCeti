/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Variance
import Mathlib.Order.Fin.Tuple
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Bochner.Chebyshev
import TauCeti.MeasureTheory.Integral.Prod.L2

/-!
# Positive correlation under independent coordinates

Harris's correlation inequality states that two coordinatewise nondecreasing real observables of
independent ordered variables have nonnegative covariance when both are square integrable.
Chebyshev's integral inequality gives the one-coordinate bound. A measure-preserving antitone
transformation pairs each observable value with one of nonpositive covariance, so their average
has at most half the original variance.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Math. Proc. Cambridge Philos. Soc. **56** (1960), 13–20.
* J. D. Esary, F. Proschan and D. W. Walkup, *Association of random variables, with applications*,
  Ann. Math. Statist. **38** (1967), 1466–1474, Theorem 2.1.
* J. M. Hammersley and K. W. Morton, *A new Monte Carlo technique: antithetic variates*,
  Proc. Cambridge Philos. Soc. **52** (1956), 449–475.
* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 8, §8.2.
-/

public section

open MeasureTheory Measure Filter

open ProbabilityTheory

namespace TauCeti.Probability

private def IntegralCorrelated {α : Type*} [MeasurableSpace α] [Preorder α] (μ : Measure α) :=
  ∀ (f g : α → ℝ), Monotone f → Monotone g → MemLp f 2 μ → MemLp g 2 μ →
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ

private theorem integralCorrelated_prod {α β : Type*} [LinearOrder α] [Preorder β]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : IntegralCorrelated ν) :
    IntegralCorrelated (μ.prod ν) := by
  intro f g hfm hgm hf hg
  let F := fun x ↦ ∫ y, f (x, y) ∂ν
  let G := fun x ↦ ∫ y, g (x, y) ∂ν
  have hF : MemLp F 2 μ := hf.integral_prod_right_two
  have hG : MemLp G 2 μ := hg.integral_prod_right_two
  have hinner : ∀ᵐ x ∂μ, F x * G x ≤ ∫ y, f (x, y) * g (x, y) ∂ν := by
    filter_upwards [hf.ae_memLp_prod_right, hg.ae_memLp_prod_right] with x hfx hgx
    exact hν _ _ (fun _ _ h ↦ hfm (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩))
      (fun _ _ h ↦ hgm (Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)) hfx hgx
  have hmon {u : α × β → ℝ} (hu : Monotone u) {a b : α} (ha : MemLp (fun y ↦ u (a, y)) 2 ν)
      (hb : MemLp (fun y ↦ u (b, y)) 2 ν) (hab : a ≤ b) :
      ∫ y, u (a, y) ∂ν ≤ ∫ y, u (b, y) ∂ν :=
    integral_mono (ha.integrable (by norm_num)) (hb.integrable (by norm_num))
      (fun _ ↦ hu (Prod.mk_le_mk.mpr ⟨hab, le_rfl⟩))
  have hc : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ (F x - F y) * (G x - G y) := by
    filter_upwards [hf.ae_memLp_prod_right, hg.ae_memLp_prod_right] with x hfx hgx
    filter_upwards [hf.ae_memLp_prod_right, hg.ae_memLp_prod_right] with y hfy hgy
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmon hfm hfx hfy h))
        (sub_nonpos.mpr (hmon hgm hgx hgy h))
    · exact mul_nonneg (sub_nonneg.mpr (hmon hfm hfy hfx h)) (sub_nonneg.mpr (hmon hgm hgy hgx h))
  rw [integral_prod f (hf.integrable (by norm_num)), integral_prod g (hg.integrable (by norm_num)),
    integral_prod (fun z ↦ f z * g z) (hf.integrable_mul hg)]
  exact (integral_mul_integral_le_integral_mul_of_ae_ae (hF.integrable (by norm_num))
    (hG.integrable (by norm_num)) (hF.integrable_mul hG) hc).trans
    (integral_mono_ae (hF.integrable_mul hG) (hf.integrable_mul hg).integral_prod_left hinner)

private theorem IntegralCorrelated.of_equiv {α β : Type*} [Preorder α] [Preorder β]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (hμ : IntegralCorrelated μ) {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (hm : Monotone e) :
    IntegralCorrelated ν := by
  intro f g hfm hgm hf hg
  rw [← he.integral_comp' f, ← he.integral_comp' g, ← he.integral_comp' (fun x ↦ f x * g x)]
  exact hμ (f ∘ e) (g ∘ e) (hfm.comp hm) (hgm.comp hm) (hf.comp_measurePreserving he)
    (hg.comp_measurePreserving he)

private theorem integralCorrelated_fin {n : ℕ} {α : Fin n → Type*}
    [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] :
    IntegralCorrelated (Measure.pi ν) := by
  induction n with
  | zero =>
    intro f g _ _ _ _
    let x : ∀ i : Fin 0, α i := fun i ↦ i.elim0
    rw [eq_const_of_subsingleton f x, eq_const_of_subsingleton g x]
    simp
  | succ n ih =>
    have he := (measurePreserving_piFinSuccAbove ν 0).symm
    have hp := integralCorrelated_prod (μ := ν 0) (ih (fun i ↦ ν ((0 : Fin (n + 1)).succAbove i)))
    exact hp.of_equiv he (Fin.insertNthOrderIso α 0).monotone

/-- Harris's inequality for coordinatewise nondecreasing square-integrable observables on a
finite product of independent linearly ordered coordinates. -/
theorem covariance_nonneg_of_monotone {ι : Type*} {α : ι → Type*}
    [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)]
    [Fintype ι] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    {f g : (∀ i, α i) → ℝ} (hfm : Monotone f) (hgm : Monotone g)
    (hf : MemLp f 2 (Measure.pi ν)) (hg : MemLp g 2 (Measure.pi ν)) :
    0 ≤ covariance f g (Measure.pi ν) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have he := measurePreserving_piCongrLeft (α := α) ν e
  have hm : Monotone (MeasurableEquiv.piCongrLeft α e) := by
    intro x y h i
    obtain ⟨j, rfl⟩ := e.surjective i
    simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using h j
  rw [covariance_eq_sub hf hg, sub_nonneg]
  exact ((integralCorrelated_fin (fun i ↦ ν (e i))).of_equiv he hm) f g hfm hgm hf hg

/-- Pairing a monotone observable with a measure-preserving antitone transformation gives
nonpositive covariance. -/
theorem covariance_comp_antitone_nonpos {ι : Type*} {α : ι → Type*}
    [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)] [Fintype ι]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] {f : (∀ i, α i) → ℝ}
    (hfm : Monotone f) (hf : MemLp f 2 (Measure.pi ν)) {T : (∀ i, α i) → (∀ i, α i)}
    (hTm : Antitone T) (hT : MeasurePreserving T (Measure.pi ν) (Measure.pi ν)) :
    covariance f (f ∘ T) (Measure.pi ν) ≤ 0 := by
  have hc := covariance_nonneg_of_monotone ν (g := -(f ∘ T)) hfm (hfm.comp_antitone hTm).neg
    hf (hf.comp_measurePreserving hT).neg
  rwa [covariance_neg_right, neg_nonneg] at hc

/-- The antithetic pair of Hammersley and Morton (1956) has at most half the original variance
for a monotone observable on a product law and a measure-preserving antitone transformation. -/
theorem variance_add_comp_antitone_div_two_le {ι : Type*} {α : ι → Type*}
    [∀ i, LinearOrder (α i)] [∀ i, MeasurableSpace (α i)] [Fintype ι]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)] {f : (∀ i, α i) → ℝ}
    (hfm : Monotone f) (hf : MemLp f 2 (Measure.pi ν)) {T : (∀ i, α i) → (∀ i, α i)}
    (hTm : Antitone T) (hT : MeasurePreserving T (Measure.pi ν) (Measure.pi ν)) :
    variance (fun x ↦ (f x + f (T x)) / 2) (Measure.pi ν) ≤ variance f (Measure.pi ν) / 2 := by
  have hcov := covariance_comp_antitone_nonpos ν hfm hf hTm hT
  have hvar : variance (f ∘ T) (Measure.pi ν) = variance f (Measure.pi ν) :=
    hT.variance_fun_comp hf.aemeasurable
  have he (x) : (f x + f (T x)) / 2 = (1 / 2 : ℝ) * (f + f ∘ T) x := by
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  simp_rw [he]
  rw [variance_const_mul, variance_add hf (hf.comp_measurePreserving hT), hvar]
  linarith

end TauCeti.Probability
