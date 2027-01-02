/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
public import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.Calculus.ContDiff.Integrable

/-!
# Integrability of the Hessian of a power of the norm

For `d ≥ 2` and `α ≠ 0`, the Hessian of `x ↦ ‖x‖ ^ α` on `EuclideanSpace ℝ (Fin d)`
has `‖D²(‖·‖^α)(x)‖ = O(‖x‖ ^ (α - 2))` and, in every direction orthogonal to `x`,
attains `|α| ‖x‖ ^ (α - 2)`. Its squared norm is therefore comparable to
`‖x‖ ^ (2 α - 4)`, which is integrable on the unit ball exactly when `2 α - 4 > -d`, that
is, `α > 2 - d / 2` (`TauCeti.PDE.integrableOn_hessian_sq_norm_rpow_iff`). This is the
Hessian-integrability criterion behind the membership of `|x| ^ α - 1` in `H²` of the unit
ball in §2.2 of the `EllipticProblemsOnNonsmoothDomains` roadmap.

## References

* A. Maugeri, D. K. Palagachev, L. G. Softova, *Elliptic and Parabolic Equations with
  Discontinuous Coefficients*, Mathematical Research 109, Wiley-VCH, 2000.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti.PDE

private theorem norm_iteratedFDeriv_two_norm_rpow_sq {E : Type*}
    [NormedAddCommGroup E] (p : ℝ) (x : E) :
    (‖x‖ ^ (p - 2)) ^ 2 = ‖x‖ ^ (2 * p - 4) := by
  rw [← Real.rpow_mul_natCast (norm_nonneg x) (p - 2) 2]
  congr 1
  ring

/-- Upper bound for the squared operator norm of the Hessian of `‖·‖ ^ p`:
`‖D²(‖·‖^p)(x)‖² ≤ (|p| (|p - 2| + 1))² ‖x‖ ^ (2p - 4)`. -/
private theorem norm_iteratedFDeriv_two_norm_rpow_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ p) x‖ ^ 2 ≤
      (|p| * (|p - 2| + 1)) ^ 2 * ‖x‖ ^ (2 * p - 4) := by
  have hle := TauCeti.norm_iteratedFDeriv_two_norm_rpow_le (E := E) p x
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc ‖iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ p) x‖ ^ 2
      ≤ (|p| * (|p - 2| + 1) * ‖x‖ ^ (p - 2)) ^ 2 := hsq
    _ = (|p| * (|p - 2| + 1)) ^ 2 * ‖x‖ ^ (2 * p - 4) := by
      rw [mul_pow, norm_iteratedFDeriv_two_norm_rpow_sq]

/-- Lower bound for the squared operator norm of the Hessian of `‖·‖ ^ p`, obtained by
evaluating on a unit vector orthogonal to `x`:
`p² ‖x‖ ^ (2p - 4) ≤ ‖D²(‖·‖^p)(x)‖²`. -/
private theorem sq_mul_norm_rpow_le_norm_iteratedFDeriv_two_norm_rpow_sq {d : ℕ} (hd : 2 ≤ d)
    (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p ^ 2 * ‖x‖ ^ (2 * p - 4) ≤
      ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x‖ ^ 2 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨e, he_norm, he_orth⟩ := TauCeti.exists_norm_eq_one_inner_eq_zero_of_one_lt_rank
    (𝕜 := ℝ) (Module.one_lt_rank_of_one_lt_finrank (by rw [hfin]; omega)) x
  have hHeval : iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x ![e, e] =
      p * ‖x‖ ^ (p - 2) := by
    rw [TauCeti.iteratedFDeriv_two_norm_rpow_apply p x e e]
    have hee : ⟪e, e⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he_norm]
      norm_num
    rw [he_orth, hee]
    ring
  have hnorm_eval : ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x
      ![e, e]‖ = |p| * ‖x‖ ^ (p - 2) := by
    rw [hHeval, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  have hbound :
      ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x ![e, e]‖ ≤
        ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x‖ := by
    have h := (iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x).le_opNorm
      ![e, e]
    simpa [Fin.prod_univ_two, he_norm] using h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  calc p ^ 2 * ‖x‖ ^ (2 * p - 4) =
      ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x
        ![e, e]‖ ^ 2 := by
        rw [hnorm_eval, mul_pow, sq_abs, norm_iteratedFDeriv_two_norm_rpow_sq]
    _ ≤ ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x‖ ^ 2 :=
        hsq

/-- The squared operator norm of the Hessian of `‖·‖ ^ p` is almost everywhere strongly
measurable on the unit ball of `EuclideanSpace ℝ (Fin d)`: it is smooth away from the origin,
which is a null set. -/
private theorem aestronglyMeasurable_norm_iteratedFDeriv_two_norm_rpow_sq {d : ℕ} (hd : 2 ≤ d)
    (p : ℝ) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ p) x‖ ^ 2)
      (volume.restrict (ball 0 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : E → ℝ := fun y => ‖y‖ ^ p
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; omega)
  have h0 : volume ({0} : Set E) = 0 := by simp
  let s : Set E := ball 0 1 \ {0}
  have hs_open : IsOpen s := Metric.isOpen_ball.sdiff isClosed_singleton
  have hcd : ContDiffOn ℝ 2 f s := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx.2
    exact (TauCeti.contDiffAt_norm_rpow_of_ne p hx0).contDiffWithinAt
  have hH_ae : AEStronglyMeasurable (iteratedFDeriv ℝ 2 f) (volume.restrict s) :=
    hcd.aestronglyMeasurable_iteratedFDeriv hs_open le_rfl
  have hF_ae_s : AEStronglyMeasurable (fun x : E => ‖iteratedFDeriv ℝ 2 f x‖ ^ 2)
      (volume.restrict s) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hH_ae
  have hball_eq : ball (0 : E) 1 = s ∪ {0} := by
    ext x
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨hx, hx0⟩
    · rintro (⟨hx, -⟩ | rfl)
      · exact hx
      · simp
  have hsingle : AEStronglyMeasurable (fun x : E => ‖iteratedFDeriv ℝ 2 f x‖ ^ 2)
      (volume.restrict ({0} : Set E)) := by
    rw [Measure.restrict_eq_zero.mpr h0]
    exact aestronglyMeasurable_zero_measure _
  rw [hball_eq, aestronglyMeasurable_union_iff]
  exact ⟨hF_ae_s, hsingle⟩

/-- **The squared norm of the Hessian of a power of the norm is integrable on the unit ball
if and only if `α > 2 - d / 2`.** For `d ≥ 2` and `α ≠ 0`, the squared operator norm of
`D²(‖·‖^α)` on `EuclideanSpace ℝ (Fin d)` is integrable on `ball 0 1` exactly when
`2 - d / 2 < α`. -/
theorem integrableOn_hessian_sq_norm_rpow_iff {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ≠ 0) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) =>
        ‖iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ α) x‖ ^ 2)
      (ball 0 1) ↔ 2 - (d : ℝ) / 2 < α := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : E → ℝ := fun y => ‖y‖ ^ α
  let F : E → ℝ := fun x => ‖iteratedFDeriv ℝ 2 f x‖ ^ 2
  let g : E → ℝ := fun x => ‖x‖ ^ (2 * α - 4)
  let C : ℝ := |α| * (|α - 2| + 1)
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; omega)
  have hF_ae : AEStronglyMeasurable F (volume.restrict (ball (0 : E) 1)) :=
    aestronglyMeasurable_norm_iteratedFDeriv_two_norm_rpow_sq hd α
  have hg_ae : AEStronglyMeasurable g (volume.restrict (ball (0 : E) 1)) :=
    (by fun_prop : Measurable g).aestronglyMeasurable.restrict
  have hFG : IntegrableOn F (ball (0 : E) 1) ↔ IntegrableOn g (ball (0 : E) 1) := by
    constructor
    · intro hF
      have hα2 : (0 : ℝ) < α ^ 2 := sq_pos_of_ne_zero hα
      have hmajor : Integrable (fun x : E => (1 / α ^ 2) * F x)
          (volume.restrict (ball (0 : E) 1)) :=
        hF.const_mul (1 / α ^ 2)
      refine hmajor.mono' hg_ae ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      have hb := sq_mul_norm_rpow_le_norm_iteratedFDeriv_two_norm_rpow_sq hd α x
      calc g x ≤ F x / α ^ 2 := (le_div_iff₀ hα2).2 (by linarith)
        _ = (1 / α ^ 2) * F x := by ring
    · intro hg
      have hmajor : Integrable (fun x : E => C ^ 2 * g x)
          (volume.restrict (ball (0 : E) 1)) :=
        hg.const_mul (C ^ 2)
      refine hmajor.mono' hF_ae ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
      exact norm_iteratedFDeriv_two_norm_rpow_sq_le α x
  have hg_iff : IntegrableOn g (ball (0 : E) 1) ↔ 2 - (d : ℝ) / 2 < α := by
    rw [TauCeti.integrableOn_norm_rpow_ball_iff (E := E) (mu := volume) (s := 2 * α - 4)
      (R := 1) one_pos, hfin]
    constructor <;> intro h <;> linarith
  exact hFG.trans hg_iff

end TauCeti.PDE
