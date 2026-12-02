/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Winding
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Root.Support
public import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge

/-!
# Winding of the field along pseudoholomorphic discs and the charged cores of a slice

Let `(a, α)` be an abelian Higgs pair on the trivial line over a finite-dimensional real space `E`
with an almost complex structure `J`, with `a = i b` for a real one-form `b`, and let `σ : ℂ → E` be
a `J`-holomorphic disc. In Taubes's analysis of the large-parameter Seiberg–Witten equations near a
pseudoholomorphic curve, `σ` is a dilated normal disc of the curve and `∂bar_a α`
(`TauCeti.SeibergWitten.covariantDBar`) is small at the scale of the zeros of `α`. This file shows
that `α` then winds positively along `σ` around every circle enclosing a zero of `α ∘ σ` on which
`|α|` is bounded below, and draws the consequence for the roots of the Newton polynomial of the
slices of the cutoff current.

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

**No charged core is a ghost.** Once the negative mass and the Newton variance of the normalized
slice of the cutoff current along a `C²` disc are small, a vacuum circle around which `α ∘ σ` winds
positively has a root of the Newton polynomial within its radius plus `ε` of its centre
(`TauCeti.SeibergWitten.exists_forall_exists_mem_roots_dist_lt_of_windingNumber`). With the
positive winding above, a zero of `α` on a `J`-holomorphic disc, enclosed by a vacuum circle on
which `|α|` is bounded below and with `∂bar_a α` small on a slightly larger disc, therefore lies
near a root of the Newton polynomial
(`TauCeti.SeibergWitten.exists_forall_exists_mem_roots_dist_lt_of_norm_covariantDBar_mul_le`).
The tolerance on the slice is chosen before the field, the disc and the circle.

## Main results

* `TauCeti.SeibergWitten.`
  `exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`: a section with
  small `∂bar_a α` winds positively along a `J`-holomorphic disc around its zeros.
* `TauCeti.SeibergWitten.exists_forall_exists_mem_roots_dist_lt_of_norm_covariantDBar_mul_le`:
  such a zero lies near a root of the Newton polynomial of the slice.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* I. N. Vekua, *Generalized Analytic Functions*, Pergamon, 1962, Chapter III.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Metric Set Filter MeasureTheory
open scoped Real

universe u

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
  have hdσ : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ σ z) (ball c R) :=
    hσ.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hσd {z : ℂ} (hz : z ∈ ball c R) : DifferentiableAt ℝ σ z :=
    (hσ₁.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  -- Each coefficient `z ↦ b (σ z) (dσ u)` of the pulled-back form is `C¹`.
  have hp (u : ℂ) : ContDiffOn ℝ 1
      (fun z ↦ ((b (σ z) (fun _ ↦ fderiv ℝ σ z u) : ℝ) : ℂ)) (ball c R) := by
    have h := ofRealCLM.contDiff.comp_contDiffOn
      (((ofSubsingletonLIE (0 : Fin 1)).symm.contDiff.comp_contDiffOn
        (hb.comp_contDiffOn hσ₁)).clm_apply (hdσ.clm_apply (contDiffOn_const (c := u))))
    simpa [Function.comp_def, ofSubsingletonLIE_symm_apply] using h
  refine ⟨hα.comp_contDiffOn hσ₁, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have ha : a = fun z ↦ -((I * (b (σ z) (fun _ ↦ fderiv ℝ σ z 1) : ℂ) -
        b (σ z) (fun _ ↦ fderiv ℝ σ z I)) / 2) := by
      ext z
      simp only [a, connectionZeroOneForm_apply, compContinuousLinearMap_apply, Function.comp_def,
        smul_eq_mul, mul_one]
    rw [ha]
    exact (((contDiffOn_const.mul (hp 1)).sub (hp I)).div_const 2).neg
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

/-- **A zero of the field inside a vacuum circle lies near a root of the Newton polynomial.**
For every `ε > 0` there is `δ > 0` such that the following holds for every `C²` field `α` with `C¹`
connection form `b` on a finite-dimensional space `E` with an almost complex structure `J`, every
`C²` disc `σ` and every `C¹` cutoff `χ` vanishing near `0`. Suppose the normalized slice of the
cutoff current along `σ` on the disc of radius `R` has mass `m`, negative mass at most `δ` and
Newton variance at most `δ`. Let `ρ₁ < R₁` with the closed disc of radius `ρ₁` about `w₀` inside the
disc of radius `R`, such that on the disc `|z - w₀| < R₁` the map `σ` is `J`-holomorphic with
`‖b (σ z)‖ ‖dσ‖ ≤ B` and `‖∂bar_a α (σ z)‖ ‖dσ‖ ≤ η`, and on the circle `|z - w₀| = ρ₁` the field is
in the vacuum, `χ(|α|²) = 1`, with `|α ∘ σ| ≥ μ`. If `8 R₁ exp (8 R₁ B) η < μ` and `α ∘ σ` vanishes
inside the circle, then some root `V` of the Newton polynomial has `|V - w₀| < ρ₁ + ε`. -/
theorem exists_forall_exists_mem_roots_dist_lt_of_norm_covariantDBar_mul_le (m : ℕ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (J : AlmostComplexStructure E) {χ : ℝ → ℝ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ}
      {σ : ℂ → E},
      ContDiff ℝ 2 α → ContDiff ℝ 1 b → ContDiff ℝ 1 χ → χ =ᶠ[nhds 0] 0 → ContDiff ℝ 2 σ →
      (posSliceMeasure (sliceDensity χ b α σ) R).real univ -
        (negSliceMeasure (sliceDensity χ b α σ) R).real univ = m →
      (negSliceMeasure (sliceDensity χ b α σ) R).real univ ≤ δ →
      ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ b α σ) R -
        ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ b α σ) R) m).eval w‖ ^ 2
          ∂posSliceMeasure (sliceDensity χ b α σ) R ≤ δ →
      ∀ (w₀ : ℂ) {ρ₁ R₁ B η μ : ℝ}, ρ₁ < R₁ → closedBall w₀ ρ₁ ⊆ closedBall 0 R →
        (∀ θ, χ (normSq (α (σ (circleMap w₀ ρ₁ θ)))) = 1) →
        (∀ z ∈ ball w₀ R₁, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v)) →
        (∀ z ∈ ball w₀ R₁, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B) →
        (∀ z ∈ ball w₀ R₁, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ η) →
        (∀ z ∈ sphere w₀ ρ₁, μ ≤ ‖α (σ z)‖) → 8 * R₁ * Real.exp (8 * R₁ * B) * η < μ →
        ∀ z₀ ∈ ball w₀ ρ₁, α (σ z₀) = 0 →
        ∃ V ∈ (newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ b α σ) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ b α σ) R) m).roots,
          dist V w₀ < ρ₁ + ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_exists_mem_roots_dist_lt_of_windingNumber m R hε
  refine ⟨δ, hδ, ?_⟩
  intro E _ _ _ J χ b α σ hα hb hχ hχ₀ hσ hmass hneg hvar w₀ ρ₁ R₁ B η μ hρR hsub hvac hJ hB hη
    hμ hsmall z₀ hz₀ hαz₀
  obtain ⟨n, hn, hwind⟩ :=
    exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le J hρR
      (hα.of_le (by norm_num)) hb hσ.contDiffOn hJ hB hη hμ hz₀ hαz₀ hsmall
  refine h hα hb hχ hχ₀ hσ hmass hneg hvar w₀ ρ₁ (dist_nonneg.trans (mem_ball.1 hz₀).le) hsub
    hvac ?_
  rw [hwind, natCast_re]
  exact_mod_cast hn

end TauCeti.SeibergWitten
