/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Arrays.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Ghirlanda–Guerra identities for the law of an array

Let `ρ` be the law of a random array `R = (R (i, j))`. In the theory of spin glasses `R (i, j)` is
the overlap of the replicas `i` and `j`. The Ghirlanda–Guerra identities describe the entry
`R (0, n)` of a new replica given the entries `R (i, j)`, `i ≠ j`, of the first `n` replicas: with
probability `1 / n` it is an independent copy of `R (0, 1)`, and with probability `1 / n` each it is
equal to `R (0, l)` for `l = 1, …, n - 1`. For symmetric positive semidefinite arrays
they are the hypothesis of Panchenko's ultrametricity theorem.

Diagonal entries are left out: the identities say nothing about functions of `R (i, i)`. Replicas
are numbered from `0`, and the entries may lie in any measurable space.

## Main definitions

* `TauCeti.Probability.GhirlandaGuerra`: the identities, tested on products `f R * ψ (R (0, n))` of
  bounded measurable functions, where `f` depends only on the old entries.

## Main results

* `TauCeti.Probability.ghirlandaGuerra_iff_map_eq`: the identities as equalities of joint laws;
* `TauCeti.Probability.GhirlandaGuerra.integral_eq`: the identities for a bounded function of the
  old entries and the new entry together, with values in a normed space;
* `TauCeti.Probability.GhirlandaGuerra.map_eq_of_jointlyExchangeable` and
  `TauCeti.Probability.GhirlandaGuerra.integral_mul_eq_of_jointlyExchangeable`: for a jointly
  exchangeable array, replica `0` can be replaced by any replica `k < n`;
* `TauCeti.Probability.GhirlandaGuerra.map`: the identities pass to the array `κ (R (i, j))`;
* `TauCeti.Probability.GhirlandaGuerra.integral_sq_eq_sq_integral`: if `R (0, 1) = R (0, 2)` almost
  surely, then every bounded function of `R (0, 1)` has variance `0`;
* `TauCeti.Probability.ghirlandaGuerra_of_ae_eq_const`: an array whose entries `R (0, l)`, `l ≠ 0`,
  are all equal to one constant satisfies them.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Section 2.4, (2.106).
* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  f5adb9c714b7b0527d02aa8de8c77786ab12a332, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Exchangeable/GhirlandaGuerra/Identities.lean`
  (`ProbabilityTheory.GhirlandaGuerra`, `ProbabilityTheory.ghirlandaGuerra_iff_integral_mul`,
  `ProbabilityTheory.GhirlandaGuerra.integral_eq`, `ProbabilityTheory.GhirlandaGuerra.map`,
  `ProbabilityTheory.ghirlandaGuerra_of_zero`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

variable {E : Type*} [MeasurableSpace E] {ρ : Measure (ℕ × ℕ → E)}

/-- **The Ghirlanda–Guerra identities** for the law `ρ` of an array: for every `n ≥ 1`, every
bounded measurable `f` that depends only on the entries off the diagonal with both indices below
`n`, and every bounded measurable `ψ`,
`E[f ψ(R (0, n))] = (1/n) E[f] E[ψ(R (0, 1))] + (1/n) ∑_{1 ≤ l < n} E[f ψ(R (0, l))]`. -/
def GhirlandaGuerra (ρ : Measure (ℕ × ℕ → E)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : (ℕ × ℕ → E) → ℝ, Measurable f → (∃ C, ∀ r, |f r| ≤ C) →
    DependsOn f ((range n).offDiag : Set (ℕ × ℕ)) →
      ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
        ∫ r, f r * ψ (r (0, n)) ∂ρ =
          1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
            1 / n * ∑ l ∈ Ico 1 n, ∫ r, f r * ψ (r (0, l)) ∂ρ

/-- The defining identities, as a restatement. -/
theorem ghirlandaGuerra_def : GhirlandaGuerra ρ ↔
    ∀ n : ℕ, 1 ≤ n → ∀ f : (ℕ × ℕ → E) → ℝ, Measurable f → (∃ C, ∀ r, |f r| ≤ C) →
      DependsOn f ((range n).offDiag : Set (ℕ × ℕ)) →
        ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
          ∫ r, f r * ψ (r (0, n)) ∂ρ =
            1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
              1 / n * ∑ l ∈ Ico 1 n, ∫ r, f r * ψ (r (0, l)) ∂ρ :=
  (Iff.rfl)

/-! ## Joint laws and test functions -/

section JointLaw

variable {Ω A ι : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω}
  [IsFiniteMeasure μ] {c : ℕ} {s : Finset ι} {X : Ω → A} {Z Y₀ : Ω → E} {Y : ι → Ω → E}

/-- Integrating a bounded function against a decomposition of a joint law as in the
Ghirlanda–Guerra identities. -/
private theorem smul_integral_eq_of_map_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hX : Measurable X) (hZ : Measurable Z) (hY₀ : Measurable Y₀) (hY : ∀ l, Measurable (Y l))
    (h : (c : ℝ≥0∞) • μ.map (fun ω ↦ (X ω, Z ω)) =
      (μ.map X).prod (μ.map Y₀) + ∑ l ∈ s, μ.map fun ω ↦ (X ω, Y l ω))
    {g : A × E → F} (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (c : ℝ) • ∫ ω, g (X ω, Z ω) ∂μ =
      (∫ ω, ∫ ω', g (X ω, Y₀ ω') ∂μ ∂μ) + ∑ l ∈ s, ∫ ω, g (X ω, Y l ω) ∂μ := by
  have hi (m : Measure (A × E)) [IsFiniteMeasure m] : Integrable g m :=
    .of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have h := congrArg (fun m ↦ ∫ x, g x ∂m) h
  beta_reduce at h
  rw [integral_smul_measure, integral_add_measure (hi _)
      (integrable_finsetSum_measure.2 fun l _ ↦ hi _), integral_finsetSum_measure fun l _ ↦ hi _,
    integral_map (hX.prodMk hZ).aemeasurable hg.aestronglyMeasurable, integral_prod _ (hi _),
    integral_map hX.aemeasurable hg.integral_prod_right'.aestronglyMeasurable,
    ENNReal.toReal_natCast] at h
  refine h.trans (congrArg₂ _ (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    (sum_congr rfl fun l _ ↦ integral_map (hX.prodMk (hY l)).aemeasurable hg.aestronglyMeasurable))
  exact integral_map hY₀.aemeasurable
    (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable

/-- A decomposition of a joint law as in the Ghirlanda–Guerra identities can be tested on products
of bounded measurable functions of the two components. -/
private theorem map_eq_iff_forall_integral_mul (hX : Measurable X) (hZ : Measurable Z)
    (hY₀ : Measurable Y₀) (hY : ∀ l, Measurable (Y l)) :
    (c : ℝ≥0∞) • μ.map (fun ω ↦ (X ω, Z ω)) =
        (μ.map X).prod (μ.map Y₀) + ∑ l ∈ s, μ.map (fun ω ↦ (X ω, Y l ω)) ↔
      ∀ (f : A → ℝ) (ψ : E → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) → Measurable ψ →
        (∃ C, ∀ x, |ψ x| ≤ C) →
          (c : ℝ) * ∫ ω, f (X ω) * ψ (Z ω) ∂μ =
            (∫ ω, f (X ω) ∂μ) * (∫ ω, ψ (Y₀ ω) ∂μ) + ∑ l ∈ s, ∫ ω, f (X ω) * ψ (Y l ω) ∂μ := by
  constructor
  · rintro h f ψ hf ⟨C, hC⟩ hψ ⟨D, hD⟩
    have := smul_integral_eq_of_map_eq hX hZ hY₀ hY h (g := fun x ↦ f x.1 * ψ x.2) (C := C * D)
      (by fun_prop) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC x.1))
    simpa only [smul_eq_mul, integral_const_mul, integral_mul_const] using this
  · intro h
    have : IsFiniteMeasure ((c : ℝ≥0∞) • μ.map fun ω ↦ (X ω, Z ω)) :=
      Measure.smul_finite _ (ENNReal.natCast_ne_top c)
    refine Measure.ext_prod fun {u v} hu hv ↦ ?_
    have hm {W : Ω → E} (hW : Measurable W) :
        ∫ ω, u.indicator (1 : A → ℝ) (X ω) * v.indicator (1 : E → ℝ) (W ω) ∂μ =
          (μ.map fun ω ↦ (X ω, W ω)).real (u ×ˢ v) := by
      rw [← integral_indicator_one (hu.prod hv), integral_map (hX.prodMk hW).aemeasurable
        (measurable_one.indicator (hu.prod hv)).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (Set.indicator_prod_one ..).symm)
    have key := h (u.indicator 1) (v.indicator 1) (measurable_one.indicator hu)
      ⟨1, fun x ↦ by by_cases hx : x ∈ u <;> simp [hx]⟩ (measurable_one.indicator hv)
      ⟨1, fun x ↦ by by_cases hx : x ∈ v <;> simp [hx]⟩
    rw [hm hZ, sum_congr rfl fun l _ ↦ hm (hY l),
      ← integral_map hX.aemeasurable (measurable_one.indicator hu).aestronglyMeasurable,
      ← integral_map hY₀.aemeasurable (measurable_one.indicator hv).aestronglyMeasurable,
      integral_indicator_one hu, integral_indicator_one hv] at key
    rw [← measureReal_eq_measureReal_iff, measureReal_ennreal_smul_apply, ENNReal.toReal_natCast,
      key, measureReal_add_apply, measureReal_prod_prod]
    simp [measureReal_def, ENNReal.toReal_sum]

end JointLaw

/-- A bounded measurable function that depends on finitely many coordinates is a bounded measurable
function of the restriction to them. -/
private theorem exists_comp_restrict_eq [Nonempty E] {s : Finset (ℕ × ℕ)} {f : (ℕ × ℕ → E) → ℝ}
    (hf : Measurable f) (hb : ∃ C, ∀ r, |f r| ≤ C) (hs : DependsOn f (s : Set (ℕ × ℕ))) :
    ∃ g : (s → E) → ℝ, Measurable g ∧ (∃ C, ∀ x, |g x| ≤ C) ∧ ∀ r, g (s.restrict r) = f r := by
  classical
  obtain ⟨C, hC⟩ := hb
  let r₀ : ℕ × ℕ → E := fun _ ↦ Classical.arbitrary E
  refine ⟨fun x ↦ f (Function.updateFinset r₀ s x), hf.comp measurable_updateFinset,
    ⟨C, fun _ ↦ hC _⟩, fun r ↦ hs fun p hp ↦ ?_⟩
  simp [Function.updateFinset, mem_coe.1 hp]

/-- One Ghirlanda–Guerra identity, for the row `k` of the array, as an equality of joint laws. -/
private theorem map_restrict_eq_iff [IsFiniteMeasure ρ] {n k : ℕ} (hn : 1 ≤ n) {s : Finset ℕ} :
    (n : ℝ≥0∞) • ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (k, n))) =
        (ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ s, ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (k, l))) ↔
      ∀ f : (ℕ × ℕ → E) → ℝ, Measurable f → (∃ C, ∀ r, |f r| ≤ C) →
        DependsOn f ((range n).offDiag : Set (ℕ × ℕ)) →
          ∀ ψ : E → ℝ, Measurable ψ → (∃ C, ∀ x, |ψ x| ≤ C) →
            ∫ r, f r * ψ (r (k, n)) ∂ρ =
              1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
                1 / n * ∑ l ∈ s, ∫ r, f r * ψ (r (k, l)) ∂ρ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [map_eq_iff_forall_integral_mul (by fun_prop) (by fun_prop) (by fun_prop)
    fun l ↦ by fun_prop]
  constructor
  · intro h f hf hfb hfd ψ hψ hψb
    cases isEmpty_or_nonempty E
    · simp [Measure.eq_zero_of_isEmpty ρ]
    obtain ⟨g, hg, hgb, hgf⟩ := exists_comp_restrict_eq hf hfb hfd
    have := h g ψ hg hgb hψ hψb
    simp only [hgf] at this
    rw [← mul_add, ← this, one_div, inv_mul_cancel_left₀ hn']
  · rintro h f ψ hf ⟨C, hC⟩ hψ hψb
    rw [h (fun r ↦ f ((range n).offDiag.restrict r)) (by fun_prop) ⟨C, fun _ ↦ hC _⟩
      (fun r r' hr ↦ congrArg f (dependsOn_restrict _ hr)) ψ hψ hψb, ← mul_add, one_div,
      mul_inv_cancel_left₀ hn']

/-! ## Equivalent forms -/

/-- **The Ghirlanda–Guerra identities as equalities of joint laws.** For every `n ≥ 1`, `n` times
the joint law of the old entries `(R (i, j))`, `i ≠ j`, `i, j < n`, and the new entry `R (0, n)` is
the product of the laws of the old entries and of `R (0, 1)`, plus the joint laws of the old entries
and `R (0, l)` for `1 ≤ l < n`. -/
theorem ghirlandaGuerra_iff_map_eq [IsFiniteMeasure ρ] :
    GhirlandaGuerra ρ ↔ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ≥0∞) • ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (0, n))) =
        (ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
          ∑ l ∈ Ico 1 n, ρ.map fun r ↦ ((range n).offDiag.restrict r, r (0, l)) :=
  forall₂_congr fun _ hn ↦ (map_restrict_eq_iff hn).symm

namespace GhirlandaGuerra

/-- The Ghirlanda–Guerra identities for a bounded function, with values in a normed space, of the
old entries and the new entry together. -/
theorem integral_eq [IsFiniteMeasure ρ] (h : GhirlandaGuerra ρ) {n : ℕ} (hn : 1 ≤ n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ((range n).offDiag → E) × E → F}
    (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (n : ℝ) • ∫ r, g ((range n).offDiag.restrict r, r (0, n)) ∂ρ =
      (∫ r, ∫ r', g ((range n).offDiag.restrict r, r' (0, 1)) ∂ρ ∂ρ) +
        ∑ l ∈ Ico 1 n, ∫ r, g ((range n).offDiag.restrict r, r (0, l)) ∂ρ :=
  smul_integral_eq_of_map_eq (by fun_prop) (by fun_prop) (by fun_prop) (fun l ↦ by fun_prop)
    (ghirlandaGuerra_iff_map_eq.1 h n hn) hg hC

/-! ## Any replica in place of the first -/

/-- **Any replica can play the role of the first**: for a jointly exchangeable array, the
Ghirlanda–Guerra identities hold with any row `k < n` in place of the row `0`, the sum being over
the old replicas `l ≠ k`. -/
theorem integral_mul_eq_of_jointlyExchangeable (h : GhirlandaGuerra ρ)
    (hρ : JointlyExchangeable ρ fun p r ↦ r p) {n k : ℕ} (hk : k < n) {f : (ℕ × ℕ → E) → ℝ}
    (hf : Measurable f) (hfb : ∃ C, ∀ r, |f r| ≤ C)
    (hfd : DependsOn f ((range n).offDiag : Set (ℕ × ℕ))) {ψ : E → ℝ} (hψ : Measurable ψ)
    (hψb : ∃ C, ∀ x, |ψ x| ≤ C) :
    ∫ r, f r * ψ (r (k, n)) ∂ρ =
      1 / n * ((∫ r, f r ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
        1 / n * ∑ l ∈ (range n).erase k, ∫ r, f r * ψ (r (k, l)) ∂ρ := by
  have hn : 0 < n := k.zero_le.trans_lt hk
  -- The transposition of `0` and `k` preserves the law and the set of old replicas.
  let σ := Equiv.swap 0 k
  have hσk : σ k = 0 := Equiv.swap_apply_right 0 k
  have hσσ (i : ℕ) : σ (σ i) = i := Equiv.swap_apply_self 0 k i
  have hσn : σ n = n := Equiv.swap_apply_of_ne_of_ne hn.ne' hk.ne'
  have hσ (i : ℕ) : σ i < n ↔ i < n := by
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hint {G : (ℕ × ℕ → E) → ℝ} (hG : Measurable G) :
      ∫ r, G r ∂ρ = ∫ r, G (fun p ↦ r (σ p.1, σ p.2)) ∂ρ := by
    conv_lhs => rw [← hρ.map_pairReindex σ]
    rw [integral_map (measurable_pairReindex σ σ).aemeasurable hG.aestronglyMeasurable]
    simp only [pairReindex_def]
  obtain ⟨C, hC⟩ := hfb
  have key := h n hn (fun r ↦ f fun p ↦ r (σ p.1, σ p.2)) (by fun_prop) ⟨C, fun _ ↦ hC _⟩
    (fun r r' hr ↦ hfd fun p hp ↦ hr _ (by simpa [hσ] using hp)) ψ hψ hψb
  rw [hint (G := fun r ↦ f r * ψ (r (k, n))) (by fun_prop), hint hf]
  simp only [hσk, hσn]
  rw [key]
  congr 2
  refine sum_nbij' σ σ (fun l hl ↦ ?_) (fun l hl ↦ ?_) (fun l _ ↦ hσσ l) (fun l _ ↦ hσσ l)
    fun l _ ↦ ?_
  · rw [mem_Ico] at hl
    refine mem_erase.2 ⟨fun h ↦ ?_, mem_range.2 ((hσ l).2 hl.2)⟩
    have := hσσ l
    rw [h, hσk] at this
    omega
  · rw [mem_erase, mem_range] at hl
    refine mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 fun h ↦ hl.1 (σ.injective (h.trans hσk.symm)), ?_⟩
    exact (hσ l).2 hl.2
  · rw [hint (G := fun r ↦ f r * ψ (r (k, σ l))) (by fun_prop)]
    simp only [hσk, hσσ]

/-- **Any replica can play the role of the first**, as an equality of joint laws. This is
`GhirlandaGuerra.integral_mul_eq_of_jointlyExchangeable` for all test functions together. -/
theorem map_eq_of_jointlyExchangeable [IsFiniteMeasure ρ] (h : GhirlandaGuerra ρ)
    (hρ : JointlyExchangeable ρ fun p r ↦ r p) {n k : ℕ} (hk : k < n) :
    (n : ℝ≥0∞) • ρ.map (fun r ↦ ((range n).offDiag.restrict r, r (k, n))) =
      (ρ.map (range n).offDiag.restrict).prod (ρ.map fun r ↦ r (0, 1)) +
        ∑ l ∈ (range n).erase k, ρ.map fun r ↦ ((range n).offDiag.restrict r, r (k, l)) :=
  (map_restrict_eq_iff (k.zero_le.trans_lt hk)).2 fun _ hf hfb hfd _ hψ hψb ↦
    h.integral_mul_eq_of_jointlyExchangeable hρ hk hf hfb hfd hψ hψb

/-! ## Images and examples -/

/-- The Ghirlanda–Guerra identities pass from the array `R (i, j)` to the array `κ (R (i, j))`. -/
protected theorem map {E' : Type*} [MeasurableSpace E'] (h : GhirlandaGuerra ρ) {κ : E → E'}
    (hκ : Measurable κ) : GhirlandaGuerra (ρ.map fun r p ↦ κ (r p)) := by
  rintro n hn f hf ⟨C, hC⟩ hfd ψ hψ ⟨D, hD⟩
  have hm : Measurable fun (r : ℕ × ℕ → E) p ↦ κ (r p) := by fun_prop
  have := h n hn (fun r ↦ f fun p ↦ κ (r p)) (by fun_prop) ⟨C, fun _ ↦ hC _⟩
    (fun r r' hr ↦ hfd fun p hp ↦ congrArg κ (hr p hp)) (fun x ↦ ψ (κ x)) (by fun_prop)
    ⟨D, fun _ ↦ hD _⟩
  have hi {G : (ℕ × ℕ → E') → ℝ} (hG : Measurable G) :
      ∫ r, G r ∂ρ.map (fun r p ↦ κ (r p)) = ∫ r, G (fun p ↦ κ (r p)) ∂ρ :=
    integral_map hm.aemeasurable hG.aestronglyMeasurable
  rw [hi (G := fun r ↦ f r * ψ (r (0, n))) (by fun_prop), hi hf,
    hi (G := fun r ↦ ψ (r (0, 1))) (by fun_prop), this]
  congr 2
  exact sum_congr rfl fun l _ ↦ (hi (G := fun r ↦ f r * ψ (r (0, l))) (by fun_prop)).symm

/-- The case of two replicas: `R (0, 1)` and `R (0, 2)` are equal with probability `1/2` and
independent with probability `1/2`. -/
theorem integral_mul_eq (h : GhirlandaGuerra ρ) {φ ψ : E → ℝ}
    (hφ : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) (hψ : Measurable ψ)
    (hψb : ∃ C, ∀ x, |ψ x| ≤ C) :
    ∫ r, φ (r (0, 1)) * ψ (r (0, 2)) ∂ρ =
      1 / 2 * ((∫ r, φ (r (0, 1)) ∂ρ) * ∫ r, ψ (r (0, 1)) ∂ρ) +
        1 / 2 * ∫ r, φ (r (0, 1)) * ψ (r (0, 1)) ∂ρ := by
  obtain ⟨C, hC⟩ := hφb
  simpa using h 2 one_le_two (fun r ↦ φ (r (0, 1))) (by fun_prop) ⟨C, fun _ ↦ hC _⟩
    (fun r r' hr ↦ congrArg φ (hr (0, 1) (by simp))) ψ hψ hψb

/-- If `R (0, 1) = R (0, 2)` almost surely, then every bounded function of `R (0, 1)` has variance
`0`. So a mixture of two different constant arrays does not satisfy the Ghirlanda–Guerra
identities. -/
theorem integral_sq_eq_sq_integral (h : GhirlandaGuerra ρ) (h₀ : ∀ᵐ r ∂ρ, r (0, 1) = r (0, 2))
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψb : ∃ C, ∀ x, |ψ x| ≤ C) :
    ∫ r, ψ (r (0, 1)) ^ 2 ∂ρ = (∫ r, ψ (r (0, 1)) ∂ρ) ^ 2 := by
  have key := h.integral_mul_eq hψ hψb hψ hψb
  have h₂ : ∫ r, ψ (r (0, 1)) * ψ (r (0, 2)) ∂ρ = ∫ r, ψ (r (0, 1)) * ψ (r (0, 1)) ∂ρ :=
    integral_congr_ae (h₀.mono fun r hr ↦ by simp only [hr])
  simp only [sq]
  linarith

end GhirlandaGuerra

/-- If all entries `R (0, l)`, `l ≠ 0`, are almost surely equal to the same constant, then the array
satisfies the Ghirlanda–Guerra identities. -/
theorem ghirlandaGuerra_of_ae_eq_const [IsProbabilityMeasure ρ] {c : E}
    (hc : ∀ l ≠ 0, ∀ᵐ r ∂ρ, r (0, l) = c) : GhirlandaGuerra ρ := by
  intro n hn f _ _ _ ψ _ _
  have hψ {l : ℕ} (hl : l ≠ 0) : ∫ r, f r * ψ (r (0, l)) ∂ρ = (∫ r, f r ∂ρ) * ψ c := by
    rw [← integral_mul_const]
    exact integral_congr_ae ((hc l hl).mono fun r hr ↦ by simp only [hr])
  have h₁ : ∫ r, ψ (r (0, 1)) ∂ρ = ψ c := by
    rw [integral_congr_ae ((hc 1 one_ne_zero).mono fun r hr ↦ congrArg ψ hr)]
    simp
  rw [hψ (by omega), h₁, sum_congr rfl fun l hl ↦ hψ (by grind), sum_const, Nat.card_Ico,
    nsmul_eq_mul, Nat.cast_sub hn]
  field

end TauCeti.Probability
