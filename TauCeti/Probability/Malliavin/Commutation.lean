/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Derivative
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck

/-!
# The Malliavin derivative lowers the chaos order

Let `W` be an isonormal process on a complete real inner product space `H`, and `h : H`. The
directional derivative `F ↦ ⟪DF, h⟫` maps the component of order `n + 1` of the chaos expansion of
`F ∈ 𝔻^{1,2}` to the component of order `n` of `⟪DF, h⟫`, and it annihilates the component of
order `0`. Since the Ornstein–Uhlenbeck semigroup `P_t` acts on the chaos of order `n` as `e⁻ⁿᵗ`,
this gives the commutation relation `⟪D P_t F, h⟫ = e⁻ᵗ P_t ⟪DF, h⟫`.

## Main results

* `TauCeti.IsIsonormal.chaosProj_toL2_inner_malliavinDeriv`: `Jₙ ⟪DF, h⟫ = ⟪D Jₙ₊₁ F, h⟫`.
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

/-- The class of `⟪Y, h⟫` is the image of `Y` under the continuous linear map of `L²` spaces induced
by `⟪h, ·⟫`. -/
private theorem toL2_inner_const_eq (Y : Lp H 2 P) (h : H) :
    toL2 P (fun ω ↦ ⟪Y ω, h⟫) = (innerSL ℝ h).compLpL 2 P Y := by
  rw [← Lp.toL2_coeFn ((innerSL ℝ h).compLpL 2 P Y)]
  refine toL2_congr_ae ?_
  filter_upwards [(innerSL ℝ h).coeFn_compLpL Y] with ω hω
  rw [hω, innerSL_apply_apply, real_inner_comm]

section Complete

variable [CompleteSpace H]

/-- An element `X` of the Wiener chaos of order `n` has a derivative `G`, and `⟪G, h⟫` lies in the
chaos of order `n - 1`. -/
private theorem exists_mem_malliavinGraph_inner_mem_wienerChaos (hW : IsIsonormal W P) {n : ℕ}
    {X : Lp ℝ 2 P} (hX : X ∈ wienerChaos W P n) (h : H) :
    ∃ G, (X, G) ∈ malliavinGraph W P ∧ toL2 P (fun ω ↦ ⟪G ω, h⟫) ∈ wienerChaos W P (n - 1) := by
  have hmem := hW.wienerChaos_le_sobolev12 n
  refine ⟨_, mk_malliavinDeriv_mem_malliavinGraph (hmem hX), ?_⟩
  -- On the chaos of order `n` the derivative is a bounded linear map.
  let D : wienerChaos W P n →L[ℝ] Lp H 2 P := LinearMap.mkContinuous
    { toFun X := malliavinDeriv W P X
      map_add' X Y := hW.malliavinDeriv_add (hmem X.property) (hmem Y.property)
      map_smul' c X := hW.malliavinDeriv_smul c (hmem X.property) } √n fun X ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
    exact (hW.norm_malliavinDeriv_sq_of_mem_wienerChaos X.property).le
  let T := ((innerSL ℝ h).compLpL 2 P).comp D
  have hT (X : wienerChaos W P n) : T X = toL2 P (fun ω ↦ ⟪malliavinDeriv W P X ω, h⟫) :=
    (toL2_inner_const_eq _ h).symm
  let K := ((wienerChaos W P (n - 1)).comap T.toLinearMap).map (wienerChaos W P n).subtype
  have hK : IsClosed (K : Set (Lp ℝ 2 P)) := by
    rw [Submodule.map_coe]
    exact (isClosed_wienerChaos W P n).isClosedEmbedding_subtypeVal.isClosedMap _
      ((isClosed_wienerChaos W P (n - 1)).preimage T.continuous)
  have hle : wienerChaos W P n ≤ K := wienerChaos_le hK fun u ↦ by
    refine ⟨⟨_, toL2_wickPower_mem_wienerChaos W P n u⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, hT,
      hW.malliavinDeriv_eq_of_mem_malliavinGraph (hW.mk_toL2_wickPower_mem_malliavinGraph n u)]
    have heq : toL2 P (fun ω ↦ ⟪(toL2 P fun ω ↦ ((n : ℝ) * wickPower W (n - 1) u ω) • u) ω, h⟫) =
        ((n : ℝ) * ⟪u, h⟫) • toL2 P (wickPower W (n - 1) u) := by
      rw [← toL2_smul]
      refine toL2_congr_ae ?_
      filter_upwards [(hW.memLp_smul_wickPower n u).coeFn_toL2] with ω hω
      rw [hω, real_inner_smul_left, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (toL2_wickPower_mem_wienerChaos W P _ u)
  obtain ⟨Y, hY, rfl⟩ := hle hX
  rw [Submodule.subtype_apply, ← hT]
  exact hY

/-- **The derivative lowers the chaos order.** For `F ∈ 𝔻^{1,2}`, the component of order `n` of
`⟪DF, h⟫` is `⟪D Jₙ₊₁ F, h⟫`. -/
theorem chaosProj_toL2_inner_malliavinDeriv (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (n : ℕ) (h : H) :
    chaosProj W P n (toL2 P fun ω ↦ ⟪malliavinDeriv W P F ω, h⟫) =
      toL2 P fun ω ↦ ⟪malliavinDeriv W P (chaosProj W P (n + 1) F) ω, h⟫ := by
  have hmem (m : ℕ) : toL2 P (fun ω ↦ ⟪malliavinDeriv W P (chaosProj W P m F) ω, h⟫) ∈
      wienerChaos W P (m - 1) := by
    obtain ⟨G, hG, hGh⟩ :=
      hW.exists_mem_malliavinGraph_inner_mem_wienerChaos (chaosProj_apply_mem W P m F) h
    rwa [hW.malliavinDeriv_eq_of_mem_malliavinGraph hG]
  have hs := ((hW.hasSum_malliavinDeriv_chaosProj hF).mapL ((innerSL ℝ h).compLpL 2 P)).mapL
    (chaosProj W P n)
  simp only [← toL2_inner_const_eq] at hs
  rw [← chaosProj_eq_self_iff.2 (hmem (n + 1)), Nat.add_sub_cancel]
  refine hs.unique (hasSum_single (n + 1) fun m hm ↦ ?_)
  rcases m with _ | m
  · have h0 : malliavinDeriv W P (chaosProj W P 0 F) = 0 := by
      simpa using hW.norm_malliavinDeriv_sq_of_mem_wienerChaos (chaosProj_apply_mem W P 0 F)
    rw [h0, toL2_inner_const_eq, map_zero, map_zero]
  · exact hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos (by lia) (hmem (m + 1))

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
  rw [hW.chaosProj_toL2_inner_malliavinDeriv hmem, hW.chaosProj_ouSemigroup ht, map_smul,
    hW.chaosProj_ouSemigroup ht, hW.chaosProj_toL2_inner_malliavinDeriv hF, toL2_inner_const_eq,
    toL2_inner_const_eq, hW.malliavinDeriv_smul _
      (hW.wienerChaos_le_sobolev12 _ (chaosProj_apply_mem W P _ F)), map_smul, smul_smul,
    ← Real.exp_add]
  congr 2
  push_cast
  ring

end Complete

end TauCeti.IsIsonormal
