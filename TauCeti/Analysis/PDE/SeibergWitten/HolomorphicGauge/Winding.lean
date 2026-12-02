/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Winding
public import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge

/-!
# Winding of the field along pseudoholomorphic discs

Let `(a, α)` be an abelian Higgs pair on the trivial line over a finite-dimensional real space `E`
with an almost complex structure `J`, with `a = i b` for a real one-form `b`, and let `σ : ℂ → E` be
a `J`-holomorphic disc. In Taubes's analysis of the large-parameter Seiberg–Witten equations near a
pseudoholomorphic curve, `σ` is a dilated normal disc of the curve and `∂bar_a α`
(`TauCeti.SeibergWitten.covariantDBar`) is small at the scale of the zeros of `α`. This file shows
that `α` then winds positively along `σ` around every circle enclosing a zero of `α ∘ σ` on which
`|α|` is bounded below.

**The scalar equation along the disc.** Along `σ` the section `f = α ∘ σ` solves
`∂bar f = ∂bar_a α (σ') - c f`, where `c` is the `(0,1)` part of the pulled-back connection form
`σ^* b` (`TauCeti.SeibergWitten.conjWirtingerDeriv_comp_apply_eq_covariantDBar_sub`). So `f` nearly
solves the scalar Cauchy–Riemann equation `∂bar f = a f` with `a = -c`:

`‖∂bar f - a f‖ ≤ ‖∂bar_a α‖ ‖dσ‖`,  `‖a‖ ≤ ‖b‖ ‖dσ‖`

(`TauCeti.SeibergWitten.norm_connectionZeroOneForm_apply_le`).

**Positive winding.** If on the disc `|z - c₀| < R` these products are bounded by `ε` and `B`, and
`|α ∘ σ| ≥ m` on the circle `|z - c₀| = ρ`, `ρ < R`, then once `4 R exp (8 R B) ε < m` the winding
number of `α ∘ σ` along the circle is a natural number
(`TauCeti.SeibergWitten.exists_nat_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`),
and once `8 R exp (8 R B) ε < m` and `α ∘ σ` vanishes inside the circle it is positive
(`TauCeti.SeibergWitten.`
`exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`).
These are the winding theorems for nearly holomorphic functions
(`TauCeti.exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`,
`TauCeti.exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`)
applied to `f`. Only the defect `ε` has to be small: the connection enters through `B`, which is of
size one at the scale of the zeros.

## Main results

* `TauCeti.SeibergWitten.`
  `exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`: a section with
  small `∂bar_a α` winds positively along a `J`-holomorphic disc around its zeros.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* I. N. Vekua, *Generalized Analytic Functions*, Pergamon, 1962, Chapter III.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Metric Set
open scoped Real

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E) {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ} {σ : ℂ → E}

/-- The inputs of the winding theorems for `f = α ∘ σ` with coefficient `a = -c`, where `c` is the
`(0,1)` part of the pulled-back connection form: `f` and `a` are `C¹` on the disc, `‖a‖ ≤ B` and
`‖∂bar f - a f‖ ≤ ε` there. -/
private lemma winding_inputs {c : ℂ} {R B ε : ℝ} (hα : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 b)
    (hσ : ContDiffOn ℝ 2 σ (ball c R))
    (hJ : ∀ z ∈ ball c R, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v))
    (hB : ∀ z ∈ ball c R, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ ε) :
    let a := fun z ↦
      -connectionZeroOneForm (fun w ↦ (b (σ w)).compContinuousLinearMap (fderiv ℝ σ w)) z 1
    ContDiffOn ℝ 1 (α ∘ σ) (ball c R) ∧ ContDiffOn ℝ 1 a (ball c R) ∧
      (∀ z ∈ ball c R, ‖a z‖ ≤ B) ∧
      ∀ z ∈ ball c R, ‖conjWirtingerDeriv (α ∘ σ) z 1 - a z * (α ∘ σ) z‖ ≤ ε := by
  intro a
  have hσ₁ : ContDiffOn ℝ 1 σ (ball c R) := hσ.of_le (by norm_num)
  have hσd {z : ℂ} (hz : z ∈ ball c R) : DifferentiableAt ℝ σ z :=
    (hσ₁.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  -- The pulled-back connection form `σ^* b` is `C¹`.
  have hpull : ContDiffOn ℝ 1
      (fun w ↦ (b (σ w)).compContinuousLinearMap (fderiv ℝ σ w)) (ball c R) :=
    ((contDiff_compContinuousLinearMapCLM (ι := Fin 1) (G := ℝ) 1).comp_contDiffOn
      (hσ.fderiv_of_isOpen isOpen_ball (by norm_num))).clm_apply (hb.comp_contDiffOn hσ₁)
  refine ⟨hα.comp_contDiffOn hσ₁, (contDiffOn_connectionZeroOneForm_apply hpull 1).neg,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · calc ‖a z‖ ≤ ‖(b (σ z)).compContinuousLinearMap (fderiv ℝ σ z)‖ * ‖(1 : ℂ)‖ := by
          rw [norm_neg]
          exact norm_connectionZeroOneForm_apply_le _ z 1
      _ ≤ ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ := by
          simpa using norm_compContinuousLinearMap_le (b (σ z)) (fderiv ℝ σ z)
      _ ≤ B := hB z hz
  · rw [conjWirtingerDeriv_comp_apply_eq_covariantDBar_sub J b (hα.differentiable one_ne_zero _)
      (hσd hz) (hJ z hz)]
    simp only [a, Function.comp_apply, neg_mul, sub_neg_eq_add, sub_add_cancel]
    calc ‖covariantDBar J b α (σ z) (fderiv ℝ σ z 1)‖
        ≤ ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z 1‖ := (covariantDBar J b α (σ z)).le_opNorm _
      _ ≤ ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ := by
          gcongr
          simpa using (fderiv ℝ σ z).le_opNorm 1
      _ ≤ ε := hε z hz

/-- **A section with small `∂bar_a α` winds nonnegatively along a `J`-holomorphic disc.** Let
`σ` be `C²` and `J`-holomorphic on the disc `|z - c| < R`, and suppose that there
`‖b (σ z)‖ ‖dσ‖ ≤ B` and `‖∂bar_a α (σ z)‖ ‖dσ‖ ≤ ε`. If `|α ∘ σ| ≥ m` on the circle
`|z - c| = ρ`, `ρ < R`, and `4 R exp (8 R B) ε < m`, then the winding number of `α ∘ σ` along the
circle is a natural number. -/
theorem exists_nat_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le {c : ℂ}
    {ρ R B ε m : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) (hα : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 b)
    (hσ : ContDiffOn ℝ 2 σ (ball c R))
    (hJ : ∀ z ∈ ball c R, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v))
    (hB : ∀ z ∈ ball c R, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖α (σ z)‖) (hsmall : 4 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, Contour.windingNumber (α ∘ σ ∘ circleMap c ρ) (-π) π 0 = n := by
  obtain ⟨hf, ha, haB, hfε⟩ := winding_inputs J hα hb hσ hJ hB hε
  exact exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le hρ hρR
    hf ha haB hfε hm hsmall

/-- **A section with small `∂bar_a α` winds positively along a `J`-holomorphic disc around its
zeros.** Let `σ` be `C²` and `J`-holomorphic on the disc `|z - c| < R`, and suppose that there
`‖b (σ z)‖ ‖dσ‖ ≤ B` and `‖∂bar_a α (σ z)‖ ‖dσ‖ ≤ ε`. If `|α ∘ σ| ≥ m` on the circle
`|z - c| = ρ`, `ρ < R`, `α ∘ σ` vanishes at a point inside the circle, and
`8 R exp (8 R B) ε < m`, then the winding number of `α ∘ σ` along the circle is a positive natural
number. -/
theorem exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le {c z₀ : ℂ}
    {ρ R B ε m : ℝ} (hρR : ρ < R) (hα : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 b)
    (hσ : ContDiffOn ℝ 2 σ (ball c R))
    (hJ : ∀ z ∈ ball c R, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v))
    (hB : ∀ z ∈ ball c R, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖α (σ z)‖) (hz₀ : z₀ ∈ ball c ρ) (hαz₀ : α (σ z₀) = 0)
    (hsmall : 8 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, 0 < n ∧ Contour.windingNumber (α ∘ σ ∘ circleMap c ρ) (-π) π 0 = n := by
  obtain ⟨hf, ha, haB, hfε⟩ := winding_inputs J hα hb hσ hJ hB hε
  exact exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le hρR
    hf ha haB hfε hm hz₀ hαz₀ hsmall

end TauCeti.SeibergWitten
