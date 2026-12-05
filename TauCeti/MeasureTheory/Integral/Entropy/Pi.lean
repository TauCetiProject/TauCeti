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

## Main results

* `TauCeti.entropyAlong`: entropy of the section in one coordinate.
* `TauCeti.integrable_entropyAlong`: integrability of the section entropies.
* `TauCeti.ae_entropyAlong_nonneg`: nonnegativity of the section entropies.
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

variable [Fintype ι]

/-- The coordinate section entropy of a possibly signed, a.e. strongly measurable function is
integrable when its `x log x` transform is integrable under the finite product measure. -/
theorem integrable_entropyAlong (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi μ))
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) (Measure.pi μ))
    (i : ι) : Integrable (entropyAlong μ f i) (Measure.pi μ) := by
  have hfint := hf.integrable_of_integrable_mul_log hlog
  have hg := TauCeti.integrable_comp_update_prod μ i hfint
  have hgl := TauCeti.integrable_comp_update_prod μ i hlog
  exact integrable_entropy_prod_left _ _ _ hgl
    (integrable_marginal_mul_log_left _ _ hg hgl)

omit [Fintype ι] in
/-- The entropy along a probability factor is a.e. nonnegative if the refreshed function is
nonnegative and a.e. strongly measurable, with integrable `x log x` transform. -/
theorem ae_entropyAlong_nonneg (μ : ∀ i, Measure (α i)) (i : ι)
    [IsProbabilityMeasure (μ i)] {P : Measure (∀ i, α i)} {f : (∀ i, α i) → ℝ}
    (hnonneg : ∀ᵐ p ∂P.prod (μ i), 0 ≤ f (Function.update p.1 i p.2))
    (hf : AEStronglyMeasurable (fun p ↦ f (Function.update p.1 i p.2)) (P.prod (μ i)))
    (hlog : Integrable (fun p ↦ f (Function.update p.1 i p.2) *
      Real.log (f (Function.update p.1 i p.2))) (P.prod (μ i))) :
    0 ≤ᵐ[P] entropyAlong μ f i := by
  have hsectionLog := ((integrable_prod_iff hlog.aestronglyMeasurable).mp hlog).1
  filter_upwards [ae_ae_of_ae_prod hnonneg, hf.prodMk_left, hsectionLog] with x hx hxi hli
  have hsection := hxi.integrable_of_integrable_mul_log hli
  exact entropy_nonneg (μ i) hx hsection hli

/-- In dimension zero the product carrier has one element and every function has zero entropy. -/
private theorem entropy_pi_fin_zero {β : Fin 0 → Type u} [∀ j, MeasurableSpace (β j)]
    (ν : ∀ j, Measure (β j)) (f : (∀ j, β j) → ℝ) :
    entropy (Measure.pi ν) f = 0 := by
  let _ : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ Fin.elim0 j
  have hf : f = fun _ ↦ f default := funext fun x ↦ congrArg f (Subsingleton.elim x default)
  rw [hf, entropy_const_of_isProbabilityMeasure]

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
  | 0, _, _, ν, _, f, _, _, _ => by rw [entropy_pi_fin_zero ν f, Fin.sum_univ_zero]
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
  -- The underlying equivalence of E is the inverse reindexing along e.symm.
  have hupd (k : Fin (Fintype.card ι)) (x : ∀ k, α (e k)) (y : α (e k)) :
      E (Function.update x k y) = Function.update (E x) (e k) y :=
    Function.piCongrLeft'_symm_update α e.symm x k y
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
  have hpos i : 0 ≤ᵐ[Measure.pi μ] entropyAlong μ f i := by
    have hrefresh := TauCeti.measurePreserving_update_prod_pi μ i
    exact ae_entropyAlong_nonneg μ i (hrefresh.quasiMeasurePreserving.ae hnonneg)
      (hf.comp_quasiMeasurePreserving hrefresh.quasiMeasurePreserving)
      (hrefresh.integrable_comp_of_integrable hlog)
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (integrable_entropyAlong μ hf hlog _) (hpos _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg_of_ae (hpos i)]
  exact ENNReal.ofReal_le_ofReal (entropy_pi_le_sum_integral μ hnonneg hf hlog)

end TauCeti
