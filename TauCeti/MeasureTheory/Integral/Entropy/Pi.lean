/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.MeasureTheory.Integral.Entropy.Product
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Functional entropy on finite product spaces

On a finite product of probability spaces, an a.e. nonnegative, a.e. strongly measurable
function with integrable `x log x` transform has entropy at most the sum of the mean entropies
of its coordinate sections. Each section fixes the other coordinates using `Function.update`.
In the entropy method for product concentration, this reduces a bound on the entropy of an
exponential moment's integrand `exp (t * f)` to bounds on its one-coordinate sections.

## Main results

* `TauCeti.entropyAlong`: entropy of the section in one coordinate.
* `TauCeti.integrable_entropyAlong`: integrability of the section entropies.
* `TauCeti.ae_entropyAlong_nonneg`: almost-everywhere nonnegativity of the section entropies
  under the product measure.
* `TauCeti.integrable_marginal_mul_log_pi`: integrability of the coordinate marginal's
  `x log x` transform.
* `TauCeti.integral_entropyAlong`: the mean section entropy as a difference of joint and
  marginal `x log x` integrals, as used in Han's inequality.
* `TauCeti.entropy_pi_le_sum_integral` and `TauCeti.entropy_pi_le`:
  finite-product subadditivity, in real and extended nonnegative form.

The finite uniform binary decomposition used in logarithmic Sobolev tensorization appears in
Colin Defant, [CycleCutoff `InvFamily.ent_sq_le_prod`][cyclecutoff] (Apache-2.0). It is a proof
reference for the binary step. Here we use Tau Ceti's entropy inequality for two arbitrary
probability spaces. The splitting and reindexing follow
`TauCeti.Probability.Concentration.EfronStein`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 4.22.

[cyclecutoff]: https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiTensorization.lean#L126-L186
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti

universe u

variable {ι : Type*} [DecidableEq ι] {α : ι → Type u} [∀ i, MeasurableSpace (α i)]

/-- The entropy of `f` as a function of its `i`-th coordinate at the assignment `x`. -/
def entropyAlong (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ i, α i) : ℝ :=
  entropy (μ i) (fun y ↦ f (Function.update x i y))

/-- The defining equation of the coordinate section entropy. -/
theorem entropyAlong_def (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (i : ι) (x : ∀ i, α i) :
    entropyAlong μ f i x = entropy (μ i) (fun y ↦ f (Function.update x i y)) := by
  unfold entropyAlong
  rfl

/-- Replacing the coordinate that is integrated out leaves its section entropy unchanged. -/
@[simp] theorem entropyAlong_update (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ)
    (i : ι) (x : ∀ i, α i) (y : α i) :
    entropyAlong μ f i (Function.update x i y) = entropyAlong μ f i x := by
  simp only [entropyAlong_def, Function.update_idem]

/-- A constant function has zero section entropy along a probability factor. -/
@[simp] theorem entropyAlong_const (μ : ∀ i, Measure (α i)) (i : ι) [IsProbabilityMeasure (μ i)]
    (c : ℝ) (x : ∀ i, α i) : entropyAlong μ (fun _ ↦ c) i x = 0 := by
  rw [entropyAlong_def, entropy_const_of_isProbabilityMeasure]

variable [Fintype ι]

/-- When every factor measure is σ-finite, functions equal almost everywhere under the product
measure have equal coordinate section entropies almost everywhere under that measure. -/
theorem entropyAlong_congr_ae (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {f g : (∀ i, α i) → ℝ} (h : f =ᵐ[Measure.pi μ] g) :
    entropyAlong μ f i =ᵐ[Measure.pi μ] entropyAlong μ g i := by
  filter_upwards [ae_ae_pi_update μ i h] with x hx
  simp only [entropyAlong_def, entropy_congr_ae (μ i) hx]

/-- If every factor measure is finite and `f` is a.e. strongly measurable with integrable
`x log x` transform under the product measure, integrating out coordinate `i` gives a marginal
whose `x log x` transform is integrable under the same product measure. -/
theorem integrable_marginal_mul_log_pi (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ (∫ y, f (Function.update x i y) ∂μ i) *
      Real.log (∫ y, f (Function.update x i y) ∂μ i)) (Measure.pi μ) :=
  integrable_marginal_mul_log_left _ _
    (integrable_comp_update_prod μ i (hf.integrable_of_integrable_mul_log hlog))
    (integrable_comp_update_prod μ i hlog)

/-- If every factor measure is finite and a possibly signed function is a.e. strongly measurable
with integrable `x log x` transform under the product measure, its coordinate section entropy
is integrable under that measure. -/
theorem integrable_entropyAlong (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μ))
    (i : ι) : Integrable (entropyAlong μ f i) (Measure.pi μ) := by
  unfold entropyAlong
  exact integrable_entropy_prod_left _ _ _ (integrable_comp_update_prod μ i hlog)
    (integrable_marginal_mul_log_pi μ hf hlog i)

/-- The mean entropy of sections along a probability factor equals the integral of `f log f`
minus the integral of the same transform of the marginal obtained by averaging over that factor.
Each factor measure is finite, and `f` is a.e. strongly measurable with integrable `x log x`
transform under the product measure. Both integrals are under the product measure. -/
theorem integral_entropyAlong (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (i : ι) [IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μ)) :
    (∫ x, entropyAlong μ f i x ∂Measure.pi μ) =
      (∫ x, f x * Real.log (f x) ∂Measure.pi μ) -
        ∫ x, (∫ y, f (Function.update x i y) ∂μ i) *
          Real.log (∫ y, f (Function.update x i y) ∂μ i) ∂Measure.pi μ := by
  have hgl := integrable_comp_update_prod μ i hlog
  simp only [entropyAlong_def]
  rw [integral_entropy_prod_left _ _ _ hgl (integrable_marginal_mul_log_pi μ hf hlog i),
    integral_prod _ hgl, integral_integral_update_pi μ i hlog]

/-- When every factor measure is σ-finite, the section entropy along a probability factor is
nonnegative almost everywhere under the product measure if `f` is nonnegative and strongly
measurable almost everywhere and its `x log x` transform is integrable under that measure. -/
theorem ae_entropyAlong_nonneg (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) [IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    (hnonneg : 0 ≤ᵐ[Measure.pi μ] f) (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μ)) :
    0 ≤ᵐ[Measure.pi μ] entropyAlong μ f i := by
  have hupdate := (measurePreserving_update_prod_pi μ i).quasiMeasurePreserving
  filter_upwards [ae_ae_pi_update μ i hnonneg, (hf.comp_quasiMeasurePreserving hupdate).prodMk_left,
    ae_integrable_pi_update μ i hlog] with x hx hxi hli
  rw [entropyAlong_def]
  exact entropy_nonneg (μ i) hx (hxi.integrable_of_integrable_mul_log hli) hli

/-- After splitting off coordinate zero, its mean section entropy is an integral over the tail. -/
private theorem integral_entropyAlong_piFinSuccAbove_zero {n : ℕ} {β : Fin (n + 1) → Type u}
    [∀ j, MeasurableSpace (β j)] (ν : ∀ j, Measure (β j)) [∀ j, SigmaFinite (ν j)]
    [IsProbabilityMeasure (ν 0)] (f : (∀ j, β j) → ℝ) :
    (∫ w, entropy (ν 0) (fun a ↦ f ((MeasurableEquiv.piFinSuccAbove β 0).symm (a, w)))
        ∂Measure.pi (fun j ↦ ν (Fin.succAbove 0 j))) =
      ∫ x, entropyAlong ν f 0 x ∂Measure.pi ν := by
  let e := MeasurableEquiv.piFinSuccAbove β 0
  have hmp := (measurePreserving_piFinSuccAbove ν 0).symm e
  have hsection (p : β 0 × (∀ j, β (Fin.succAbove 0 j))) :
      entropyAlong ν f 0 (e.symm p) = entropy (ν 0) (fun a ↦ f (e.symm (a, p.2))) := by
    simp only [e, entropyAlong_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.update_insertNth]
  rw [← hmp.integral_comp' (entropyAlong ν f 0)]
  simp_rw [hsection]
  rw [integral_fun_snd (fun w ↦ entropy (ν 0) (fun a ↦ f (e.symm (a, w)))), probReal_univ, one_smul]

/-- Iteration of binary entropy subadditivity over dependent `Fin`-indexed products. -/
private theorem entropy_pi_fin_le : ∀ {n : ℕ} {β : Fin n → Type u} [∀ j, MeasurableSpace (β j)]
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)] {f : (∀ j, β j) → ℝ},
    0 ≤ᵐ[Measure.pi ν] f → AEStronglyMeasurable f (Measure.pi ν) →
    Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi ν) →
    entropy (Measure.pi ν) f ≤ ∑ j, ∫ x, entropyAlong ν f j x ∂Measure.pi ν
  | 0, _, _, ν, _, f, _, _, _ => by
    rw [entropy_eq_zero_of_subsingleton (Measure.pi ν) f, Fin.sum_univ_zero]
  | n + 1, β, _, ν, _, f, hpos, hf, hlog => by
    -- Split off coordinate zero to apply the two-factor entropy inequality.
    let e := MeasurableEquiv.piFinSuccAbove β 0
    let νtail := Measure.pi (fun j ↦ ν (Fin.succAbove 0 j))
    have hmp := (measurePreserving_piFinSuccAbove ν 0).symm e
    let F : β 0 × (∀ j, β (Fin.succAbove 0 j)) → ℝ := fun p ↦ f (e.symm p)
    have hfint := hf.integrable_of_integrable_mul_log hlog
    have hF : Integrable F ((ν 0).prod νtail) := hmp.integrable_comp_of_integrable hfint
    have hFlog : Integrable (fun p ↦ F p * Real.log (F p)) ((ν 0).prod νtail) :=
      hmp.integrable_comp_of_integrable hlog
    have hFpos : 0 ≤ᵐ[(ν 0).prod νtail] F := hmp.quasiMeasurePreserving.ae hpos
    have hsection (j : Fin n) (a : β 0) (w : ∀ j, β (Fin.succAbove 0 j)) :
        entropyAlong (fun j ↦ ν (Fin.succAbove 0 j)) (fun v ↦ F (a, v)) j w =
          entropyAlong ν f (Fin.succAbove 0 j) (e.symm (a, w)) := by
      simp only [F, e, entropyAlong_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_update]
    have hG (j : Fin n) :
        Integrable (fun p ↦ entropyAlong ν f (Fin.succAbove 0 j) (e.symm p))
          ((ν 0).prod νtail) :=
      hmp.integrable_comp_of_integrable (integrable_entropyAlong ν hf hlog (Fin.succAbove 0 j))
    -- Apply the induction hypothesis to almost every section with coordinate zero fixed.
    have htail : (∫ a, entropy νtail (fun w ↦ F (a, w)) ∂ν 0) ≤
        ∑ j : Fin n, ∫ x, entropyAlong ν f (Fin.succAbove 0 j) x ∂Measure.pi ν := by
      calc
        _ ≤ ∫ a, ∑ j : Fin n, ∫ w,
            entropyAlong ν f (Fin.succAbove 0 j) (e.symm (a, w)) ∂νtail ∂ν 0 := by
          refine integral_mono_ae
            (integrable_entropy_prod_left _ _ _ hFlog
              (integrable_marginal_mul_log_left _ _ hF hFlog))
            (integrable_finsetSum _ fun j _ ↦ (hG j).integral_prod_left) ?_
          filter_upwards [ae_ae_of_ae_prod hFpos, hF.prod_right_ae, hFlog.prod_right_ae]
            with a ha hai hal
          simpa only [hsection] using
            entropy_pi_fin_le (fun j ↦ ν (Fin.succAbove 0 j)) ha hai.aestronglyMeasurable hal
        _ = _ := by
          rw [integral_finsetSum _ fun j _ ↦ (hG j).integral_prod_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_prod _ (hG j), hmp.integral_comp']
    calc
      entropy (Measure.pi ν) f = entropy ((ν 0).prod νtail) F := by
        rw [← hmp.map_eq, entropy_map e.symm.measurableEmbedding, Function.comp_def]
      _ ≤ _ := entropy_prod_le _ _ _ hFpos hF hFlog
      _ ≤ _ := add_le_add htail (integral_entropyAlong_piFinSuccAbove_zero ν f).le
      _ = _ := by rw [Fin.sum_univ_succAbove _ 0, add_comm]

/-- **Subadditivity of functional entropy.** On a finite product of probability spaces, an
a.e. nonnegative, a.e. strongly measurable function with integrable `x log x` transform has
entropy at most the sum of the mean entropies of its coordinate sections. -/
theorem entropy_pi_le_sum_integral (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hnonneg : 0 ≤ᵐ[Measure.pi μ] f)
    (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μ)) :
    entropy (Measure.pi μ) f ≤ ∑ i, ∫ x, entropyAlong μ f i x ∂Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft α e
  have hmp := measurePreserving_piCongrLeft μ e
  have hupd (k : Fin (Fintype.card ι)) (x : ∀ k, α (e k)) (y : α (e k)) :
      E (Function.update x k y) = Function.update (E x) (e k) y := by
    simp only [E, MeasurableEquiv.coe_piCongrLeft]
    exact Function.piCongrLeft'_symm_update α e.symm x k y
  have htransport : entropy (Measure.pi μ) f =
      entropy (Measure.pi fun k ↦ μ (e k)) (fun x ↦ f (E x)) := by
    rw [← hmp.map_eq, entropy_map E.measurableEmbedding, Function.comp_def]
  have hterm (k : Fin (Fintype.card ι)) :
      (∫ x, entropyAlong (fun k ↦ μ (e k)) (fun x ↦ f (E x)) k x ∂Measure.pi (fun k ↦ μ (e k))) =
        ∫ x, entropyAlong μ f (e k) x ∂Measure.pi μ := by
    simp only [entropyAlong_def, hupd]
    exact hmp.integral_comp' (entropyAlong μ f (e k))
  calc
    entropy (Measure.pi μ) f = entropy (Measure.pi fun k ↦ μ (e k)) (fun x ↦ f (E x)) := htransport
    _ ≤ _ := entropy_pi_fin_le (fun k ↦ μ (e k)) (hmp.quasiMeasurePreserving.ae hnonneg)
      (hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
      (hmp.integrable_comp_of_integrable hlog)
    _ = ∑ k, ∫ x, entropyAlong μ f (e k) x ∂Measure.pi μ := Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = _ := Equiv.sum_comp e (fun i ↦ ∫ x, entropyAlong μ f i x ∂Measure.pi μ)

/-- Finite-product entropy subadditivity in extended nonnegative reals for a.e. nonnegative,
a.e. strongly measurable functions with integrable `x log x` transform. Each summand is the
lower integral of the nonnegative part of the coordinate section entropy. -/
theorem entropy_pi_le (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hnonneg : 0 ≤ᵐ[Measure.pi μ] f)
    (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μ)) :
    ENNReal.ofReal (entropy (Measure.pi μ) f) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal (entropyAlong μ f i x) ∂Measure.pi μ := by
  have hpos i := ae_entropyAlong_nonneg μ i hnonneg hf hlog
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (integrable_entropyAlong μ hf hlog _) (hpos _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg_of_ae (hpos i)]
  exact ENNReal.ofReal_le_ofReal (entropy_pi_le_sum_integral μ hnonneg hf hlog)

end TauCeti
