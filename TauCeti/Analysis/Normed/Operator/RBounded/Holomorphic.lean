/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.BoundedWeight
import TauCeti.Analysis.Normed.Operator.RBounded.Hull
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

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

/-- The Cauchy kernel of the circle of radius `R` about `c`, at a point `w` with
`‖w - c‖ ≤ r < R` and scaled by `(R - r) / R`, has modulus at most one. -/
private theorem norm_cauchyWeight_le {c w : ℂ} {r R : ℝ} (hR : 0 < R) (hrR : r < R)
    (hw : ‖w - c‖ ≤ r) (θ : ℝ) :
    ‖(((R - r) / R : ℝ) : ℂ) * (circleMap 0 R θ * (circleMap c R θ - w)⁻¹)‖ ≤ 1 := by
  -- The circle stays at distance at least `R - r` from `w`.
  have hd : R - r ≤ ‖circleMap c R θ - w‖ := by
    linarith [TauCeti.sub_norm_sub_le_norm_circleMap_sub c w R θ]
  have hRr : 0 < R - r := sub_pos.2 hrR
  have hdpos : 0 < ‖circleMap c R θ - w‖ := hRr.trans_le hd
  rw [norm_mul, norm_mul, norm_inv, norm_circleMap_zero, abs_of_pos hR, Complex.norm_real,
    Real.norm_of_nonneg (div_pos hRr hR).le]
  calc (R - r) / R * (R * ‖circleMap c R θ - w‖⁻¹) = (R - r) / ‖circleMap c R θ - w‖ := by
        field_simp
    _ ≤ 1 := (div_le_one hdpos).2 hd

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
  set κ : ℝ := R / (R - r) / (2 * π) with hκ
  set A : ℝ → X →L[ℂ] Y := fun θ ↦ (κ : ℂ) • F (circleMap c R θ) with hA
  have hcirc (θ : ℝ) : circleMap c R θ ∈ closure (ball c R) := by
    rw [closure_ball c hR.ne']
    exact circleMap_mem_closedBall c hR.le θ
  refine (familyBound_le_lintegral_eNorm_of_forall_eq_integral_smul (μ := volume.restrict
    (Icc 0 (2 * π))) (A := A) hν hp (fun x ↦ ?_) ?_).trans ?_
  · -- The orbits on the circle are continuous.
    exact (((hF x).continuousOn.comp_continuous (continuous_circleMap c R) hcirc).const_smul
      (κ : ℂ)).aestronglyMeasurable
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : ‖w - c‖ ≤ r := mem_closedBall_iff_norm.1 hw
    -- The Cauchy weights at the point `w`.
    refine ⟨fun θ ↦ (((R - r) / R : ℝ) : ℂ) * (circleMap 0 R θ * (circleMap c R θ - w)⁻¹),
      by fun_prop, ae_of_all _ (norm_cauchyWeight_le hR hrR hw'), fun x ↦ ?_⟩
    -- The Cauchy integral formula, written as an integral mean over the circle.
    have hcauchy := (hF x).two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (mem_ball_iff_norm.2 (hw'.trans_lt hrR))
    rw [← hcauchy, circleIntegral_def_Icc, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    simp only [hA, hκ, smul_apply, deriv_circleMap, smul_smul]
    congr 1
    have hRr' : (R : ℂ) - r ≠ 0 := by exact_mod_cast hRr.ne'
    push_cast
    field_simp
  · -- The integral of the scaled operator norms over the circle.
    calc ∫⁻ θ, ‖A θ‖ₑ ∂volume.restrict (Icc 0 (2 * π))
        ≤ ∫⁻ _, ENNReal.ofReal κ * ⨆ z ∈ sphere c R, ‖F z‖ₑ ∂volume.restrict (Icc 0 (2 * π)) := by
          refine lintegral_mono fun θ ↦ ?_
          rw [hA, eNorm_smul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_right (le_iSup₂ (f := fun z _ ↦ ‖F z‖ₑ) _
            (circleMap_mem_sphere c hR.le θ)) _
      _ = ENNReal.ofReal (R / (R - r)) * ⨆ z ∈ sphere c R, ‖F z‖ₑ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
            mul_right_comm, ← ENNReal.ofReal_mul (by positivity), hκ,
            div_mul_cancel₀ _ (by positivity)]

/-- **Holomorphic ranges over compact sets.** Let `Y` be complete and let `F : ℂ → X →L[ℂ] Y` be
holomorphic on an open set `D`. Then for every field-symmetric probability law and every equal
moment `1 ≤ p ≤ ∞`, the range of `F` over each compact subset of `D` has finite family bound. -/
theorem familyBound_image_lt_top_of_isCompact [CompleteSpace Y] (hν : SymmetricLaw ℂ id ν)
    (hp : 1 ≤ p) {D K : Set ℂ} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {F : ℂ → X →L[ℂ] Y} (hF : DifferentiableOn ℂ F D) :
    familyBound ν p p (F '' K) < ∞ := by
  have := hν.isNegInvariant
  -- Around each point of `K`, a closed disc inside `D`.
  have hrad (z : ℂ) (hz : z ∈ K) : ∃ ε > 0, closedBall z ε ⊆ D :=
    nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds (hKD hz))
  choose! ε hε hεD using hrad
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun z ↦ closedBall z (ε z / 2))
    fun z hz ↦ closedBall_mem_nhds z (half_pos (hε z hz))
  -- On each disc of half the radius, the Cauchy estimate gives a finite bound.
  have hball (z : ℂ) (hz : z ∈ t) : familyBound ν p p (F '' closedBall z (ε z / 2)) < ∞ := by
    have hzK := htK z hz
    obtain ⟨C, hC⟩ := (isCompact_sphere z (ε z)).exists_bound_of_continuousOn
      (hF.continuousOn.mono (sphere_subset_closedBall.trans (hεD z hzK)))
    refine (familyBound_image_closedBall_le hν hp (half_lt_self (hε z hzK)) fun x ↦
      (hF.clm_apply (differentiableOn_const x)).diffContOnCl_ball (hεD z hzK)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    refine (iSup₂_le fun w hw ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC w hw)
  calc familyBound ν p p (F '' K)
      ≤ familyBound ν p p (⋃ z ∈ t, F '' closedBall z (ε z / 2)) := by
        rw [← image_iUnion₂]
        exact familyBound_mono (image_mono hKt)
    _ ≤ ∑ z ∈ t, familyBound ν p p (F '' closedBall z (ε z / 2)) :=
        Finset.apply_union_le_sum familyBound_empty (familyBound_union_le hp) t
    _ < ∞ := ENNReal.sum_lt_top.2 hball

end TauCeti.RBounded
