/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Derivative
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck

/-!
# Commutation of the Malliavin derivative and the Ornstein–Uhlenbeck semigroup

Let `W` be an isonormal process on a complete real inner product space `H`, and `h : H`. The
directional derivative `F ↦ ⟪DF, h⟫` maps the component of order `n + 1` of the chaos expansion of
`F ∈ 𝔻^{1,2}` to the component of order `n` of `⟪DF, h⟫`, and it annihilates the component of
order `0`. Since the Ornstein–Uhlenbeck semigroup `P_t` acts on the chaos of order `n` as `e⁻ⁿᵗ`,
this gives the commutation relation `⟪D P_t F, h⟫ = e⁻ᵗ P_t ⟪DF, h⟫`.

## Main results

* `TauCeti.IsIsonormal.ouSemigroup_mem_sobolev12`: `P_t` maps `𝔻^{1,2}` into itself.
* `TauCeti.IsIsonormal.malliavinDeriv_ouSemigroup`: `⟪D P_t F, h⟫ = e⁻ᵗ P_t ⟪DF, h⟫`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Proposition 1.2.2, p. 28.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, proof of Proposition 5.1.6, p. 78.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Proposition 1.3.4, p. 10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.IsIsonormal

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

section Complete

variable [CompleteSpace H]

/-- The Ornstein–Uhlenbeck semigroup maps `𝔻^{1,2}` into itself. -/
theorem ouSemigroup_mem_sobolev12 (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) {t : ℝ} (ht : 0 ≤ t) : ouSemigroup W P t F ∈ sobolev12 W P := by
  refine (hW.mem_sobolev12_iff _).1.2 ⟨hW.ouSemigroup_mem_gaussianL2 t F,
    (hW.summable_natCast_mul_norm_sq_chaosProj hF).of_nonneg_of_le (fun n ↦ by positivity)
      fun n ↦ ?_⟩
  rw [hW.chaosProj_ouSemigroup ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

/-- **Commutation of the derivative and the Ornstein–Uhlenbeck semigroup.** For `F ∈ 𝔻^{1,2}` and
`t ≥ 0`, `P_t F` lies in `𝔻^{1,2}` and `⟪D P_t F, h⟫ = e⁻ᵗ P_t ⟪DF, h⟫` for every `h`. -/
theorem malliavinDeriv_ouSemigroup (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) {t : ℝ} (ht : 0 ≤ t) (h : H) :
    ouSemigroup W P t F ∈ sobolev12 W P ∧
      toL2 P (fun ω ↦ ⟪malliavinDeriv W P (ouSemigroup W P t F) ω, h⟫) =
        Real.exp (-t) • ouSemigroup W P t (toL2 P fun ω ↦ ⟪malliavinDeriv W P F ω, h⟫) := by
  have hmem := hW.ouSemigroup_mem_sobolev12 hF ht
  have hG (G : Lp ℝ 2 P) : toL2 P (fun ω ↦ ⟪malliavinDeriv W P G ω, h⟫) ∈ gaussianL2 W P := by
    have hL := (Lp.memLp (malliavinDeriv W P G)).inner_const (𝕜 := ℝ) h
    refine mem_gaussianL2_iff.2 (AEStronglyMeasurable.congr ?_ hL.coeFn_toL2.symm)
    exact (mem_lpMeas_iff_aestronglyMeasurable.1 (hW.malliavinDeriv_mem_lpMeas G)).inner
      aestronglyMeasurable_const
  refine ⟨hmem, hW.eq_of_forall_chaosProj_eq (hG _)
    (Submodule.smul_mem _ _ (hW.ouSemigroup_mem_gaussianL2 t _)) fun n ↦ ?_⟩
  simp only [hW.chaosProj_toL2_inner_malliavinDeriv hmem, hW.chaosProj_ouSemigroup ht,
    map_smul, hW.chaosProj_toL2_inner_malliavinDeriv hF]
  simp only [Lp.toL2_inner_const_eq, hW.malliavinDeriv_smul _
    (hW.wienerChaos_le_sobolev12 _ (chaosProj_apply_mem W P (n + 1) F)), map_smul, smul_smul]
  rw [← Real.exp_add]
  congr 2
  push_cast
  ring

end Complete

end TauCeti.IsIsonormal
