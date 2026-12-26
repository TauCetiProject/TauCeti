/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.BoundedWeight
import TauCeti.Analysis.Normed.Operator.RBounded.Hull
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Family bounds of holomorphic operator ranges

Let `F` be a function from a complex domain to the bounded operators `X →L[ℂ] Y`. This file bounds
the family bound `TauCeti.RBounded.familyBound ν p q` of the range of `F` over bounded and compact
sets, for every field-symmetric probability law `ν` on `ℂ`, such as the law of uniform phases
(R-bounds) or of a standard complex Gaussian (γ-bounds).

* `TauCeti.RBounded.familyBound_image_closure_eq_frontier`: **maximum principle.** On a bounded
  set `D` of a nontrivial complex normed space, if every scalar pairing `z ↦ f (F z x)` is
  holomorphic on `D` and continuous on its closure, then the range of `F` over the closure of `D`
  has the same family bound as its range over the frontier of `D`, for every output moment `1 ≤ p`
  and input moment `q`. Neither a uniform bound on `F` nor completeness is needed. This holds, for
  instance, when every orbit `z ↦ F z x` is holomorphic on `D` and continuous on its closure.
* `TauCeti.RBounded.familyBound_image_closedBall_le`: **Cauchy estimate.** If every orbit
  `z ↦ F z x` is holomorphic on the open disc of radius `R` about `c` and continuous on its
  closure, and `Y` is complete, then for `r < R` the range of `F` over the closed disc of radius `r`
  has equal-moment family bound at most `R / (R - r)` times the supremum of `‖F‖` on the circle of
  radius `R`, at every moment `1 ≤ p ≤ ∞`.
* `TauCeti.RBounded.familyBound_image_lt_top_of_isCompact`: consequently, if `F` is holomorphic on
  an open set and `Y` is complete, its range over every compact subset has finite equal-moment
  family bound.

For the maximum principle, the maximum modulus principle bounds each scalar pairing on the
closure by its supremum on the frontier, and this scalar test bounds the family bound
(`TauCeti.RBounded.familyBound_le_of_forall_enorm_apply_le`). For the Cauchy estimate, the Cauchy
integral formula writes each `F w` with `w` in the smaller disc as an integral mean of the values
of `F` on the circle against weights of modulus at most one, and the bound for integral means
against bounded weights applies
(`TauCeti.RBounded.familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul`). Finitely many
discs cover a compact set, and family bounds are subadditive under unions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.5.b, Propositions 8.5.10–8.5.11, p. 224.
-/

public section

open MeasureTheory Metric Set Complex
open scoped ENNReal Real

namespace TauCeti.RBounded

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ν : Measure ℂ} [IsProbabilityMeasure ν] {p q : ℝ≥0∞}

/-- **Maximum principle for family bounds.** Let `D` be a bounded subset of a nontrivial complex
normed space `E` and let `F : E → X →L[ℂ] Y` be such that every scalar pairing `z ↦ f (F z x)`
is holomorphic on `D` and continuous on its closure. Then for every field-symmetric probability
law, output moment `1 ≤ p` and input moment `q`, the range of `F` over the closure of `D` has the
same family bound as its range over the frontier of `D`. The hypothesis holds when every orbit
`z ↦ F z x` is holomorphic on `D` and continuous on its closure
(`Differentiable.comp_diffContOnCl`). -/
theorem familyBound_image_closure_eq_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p)
    {D : Set E} (hD : Bornology.IsBounded D) {F : E → X →L[ℂ] Y}
    (hF : ∀ x (f : StrongDual ℂ Y), DiffContOnCl ℂ (fun z ↦ f (F z x)) D) :
    familyBound ν p q (F '' closure D) = familyBound ν p q (F '' frontier D) := by
  refine le_antisymm (familyBound_le_of_forall_enorm_apply_le hν hp ?_)
    (familyBound_mono (image_mono frontier_subset_closure))
  rintro _ ⟨w, hw, rfl⟩ x f
  rw [iSup_image]
  rcases eq_or_ne (⨆ z ∈ frontier D, ‖f (F z x)‖ₑ) ∞ with hC | hC
  · exact hC ▸ le_top
  -- The maximum modulus principle for the scalar pairing, with the supremum on the frontier.
  have hle : ‖f (F w x)‖ ≤ (⨆ z ∈ frontier D, ‖f (F z x)‖ₑ).toReal := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hD (hF x f) (fun z hz ↦ ?_) hw
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hC (le_iSup₂ (f := fun z _ ↦ ‖f (F z x)‖ₑ) z hz)
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hC]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Cauchy estimate for family bounds.** Let `Y` be complete and let every orbit `z ↦ F z x`
be holomorphic on the open disc `ball c R` and continuous on its closure. Then for `r < R` and
every field-symmetric probability law, the range of `F` over `closedBall c r` has family bound at
most `R / (R - r)` times the supremum of `‖F‖` on `sphere c R`, at every equal moment
`1 ≤ p ≤ ∞`. -/
theorem familyBound_image_closedBall_le [CompleteSpace Y] (hν : SymmetricLaw ℂ id ν) (hp : 1 ≤ p)
    {F : ℂ → X →L[ℂ] Y} {c : ℂ} {r R : ℝ} (hrR : r < R)
    (hF : ∀ x, DiffContOnCl ℂ (fun z ↦ F z x) (ball c R)) :
    familyBound ν p p (F '' closedBall c r) ≤
      ENNReal.ofReal (R / (R - r)) * ⨆ z ∈ sphere c R, ‖F z‖ₑ := by
  rcases (closedBall c r).eq_empty_or_nonempty with h | ⟨w₀, hw₀⟩
  · simp [h]
  have hR : 0 < R := (dist_nonneg.trans (mem_closedBall.1 hw₀)).trans_lt hrR
  have hRr : 0 < R - r := sub_pos.2 hrR
  -- The values of `F` on the circle, scaled so that the Cauchy weights have modulus at most one.
  set A : AddCircle (1 : ℝ) → X →L[ℂ] Y := fun t ↦
    ((R / (R - r) : ℝ) : ℂ) • F (R * (t.toCircle : ℂ) + c) with hA
  have hdist (t : AddCircle (1 : ℝ)) : ‖R * (t.toCircle : ℂ) + c - c‖ = R := by
    simp [abs_of_pos hR]
  refine (familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul
    (μ := AddCircle.haarAddCircle) (A := A) hν hp (fun x ↦ ?_) ?_).trans ?_
  · -- The orbits on the circle are continuous.
    refine (((hF x).continuousOn.comp_continuous (by fun_prop) fun t ↦ ?_).const_smul
      ((R / (R - r) : ℝ) : ℂ)).aestronglyMeasurable
    rw [closure_ball c hR.ne']
    exact mem_closedBall_iff_norm.2 (hdist t).le
  · rintro _ ⟨w, hw, rfl⟩
    have hcircle : Measurable fun t : AddCircle (1 : ℝ) ↦ R * (t.toCircle : ℂ) :=
      Continuous.measurable (by fun_prop)
    -- The Cauchy weights at the point `w`, of modulus at most `(R - r) * (R - r)⁻¹ = 1`.
    refine ⟨fun t ↦ (((R - r) / R : ℝ) : ℂ) *
      (R * (t.toCircle : ℂ) / (R * (t.toCircle : ℂ) + c - w)),
      (hcircle.div ((hcircle.add_const c).sub_const w)).const_mul _ |>.aestronglyMeasurable,
      ae_of_all _ fun t ↦ ?_, fun x ↦ ?_⟩
    · have hinv := norm_inv_sub_le_of_mem_closedBall hw (hrR.trans_eq (hdist t).symm)
      rw [hdist] at hinv
      have hnum : ‖R * (t.toCircle : ℂ)‖ = R := by simpa using hdist t
      rw [norm_mul, norm_div, hnum, Complex.norm_real, Real.norm_of_nonneg (div_pos hRr hR).le,
        div_mul_div_cancel₀ hR.ne', div_eq_mul_inv, ← norm_inv]
      exact (mul_le_mul_of_nonneg_left hinv hRr.le).trans_eq (mul_inv_cancel₀ hRr.ne')
    -- The Cauchy integral formula, as an integral mean over the circle.
    have hF' := hF x
    have hwR := closedBall_subset_ball hrR hw
    rw [← abs_of_pos hR] at hF' hwR
    rw [← AddCircle.integral_haarAddCircle_comp_toCircle_smul_div_eq_apply (T := 1) hF' hwR]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hcancel : (((R - r) / R : ℝ) : ℂ) * ((R / (R - r) : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, div_mul_div_cancel₀ hR.ne', div_self hRr.ne', ofReal_one]
    simp only [hA, smul_apply, smul_smul]
    rw [mul_right_comm, hcancel, one_mul]
  · -- The scaled operator norms are bounded on the circle, which has total mass one.
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (R / (R - r)) * ⨆ z ∈ sphere c R, ‖F z‖ₑ)
      fun t ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    rw [hA, eNorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_right (le_iSup₂ (f := fun z _ ↦ ‖F z‖ₑ) _
      (mem_sphere_iff_norm.2 (hdist t))) _

/-- **Holomorphic ranges over compact sets.** Let `Y` be complete and let `F : ℂ → X →L[ℂ] Y` be
holomorphic on an open set `D`. Then for every field-symmetric probability law and every equal
moment `1 ≤ p ≤ ∞`, the range of `F` over each compact subset of `D` has finite family bound. -/
theorem familyBound_image_lt_top_of_isCompact [CompleteSpace Y] (hν : SymmetricLaw ℂ id ν)
    (hp : 1 ≤ p) {D K : Set ℂ} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {F : ℂ → X →L[ℂ] Y} (hF : DifferentiableOn ℂ F D) :
    familyBound ν p p (F '' K) < ∞ := by
  have := hν.isNegInvariant
  refine hK.induction_on (p := fun s ↦ familyBound ν p p (F '' s) < ∞) (by simp)
    (fun _ _ hst ht ↦ (familyBound_mono (image_mono hst)).trans_lt ht)
    (fun s t hs ht ↦ ?_) fun z hz ↦ ?_
  · rw [image_union]
    exact (familyBound_union_le hp).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩)
  -- Around `z`, take a closed disc inside `D`, and apply the Cauchy estimate at half its radius.
  obtain ⟨ε, hε, hεD⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds (hKD hz))
  refine ⟨closedBall z (ε / 2),
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z (half_pos hε)), ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere z ε).exists_bound_of_continuousOn
    (hF.continuousOn.mono (sphere_subset_closedBall.trans hεD))
  refine (familyBound_image_closedBall_le hν hp (half_lt_self hε) fun x ↦
    (hF.clm_apply (differentiableOn_const x)).diffContOnCl_ball hεD).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  refine (iSup₂_le fun w hw ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC w hw)

end TauCeti.RBounded
