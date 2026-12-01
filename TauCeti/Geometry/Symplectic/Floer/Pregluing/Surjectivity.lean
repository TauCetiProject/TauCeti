/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Gluing
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# Floer cylinders converging to a broken trajectory are glued solutions

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a
family of endomorphisms, both of period one in `t`, and let `u` and `v` be regular Floer
cylinders of the datum `K = H_t dt` forming a trajectory broken once at a one-periodic orbit `x`:
`u` converges to `x` as `s → +∞` and `v` as `s → -∞`, in `C¹` at the rate `e^{-κ |s|}`. The
gluing theorem (`TauCeti.Geometry.Symplectic.Floer.Pregluing.Gluing`) shows that near the
pre-glued map `w_R = TauCeti.Floer.preglue x u v R` the Floer cylinders form a graph over the
kernel of the linearized operator `D_{w_R}`, uniformly in `R`: there is `r > 0` such that the weak
solutions `w_R + ξ`, `ξ ∈ W^{1,p}(ℝ × S¹, V)` with `‖ξ‖ ≤ r`, are determined by their kernel
components `ξ - Q (D_{w_R} ξ)`, and each kernel element of norm at most `r / 2` is reached
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`). This file
proves that a sequence of Floer cylinders converging to the broken trajectory enters that graph:
it is eventually in the image of the gluing construction.

Let `w_k` be `C²` Floer cylinders of period one in `t` and `R_k → ∞` gluing parameters such that
the translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in `C¹`, locally uniformly, and `w_k`
is exponentially close in `C¹` to the stationary cylinder over `x` on the neck `|s| ≤ R_k - ρ` and
to those over the outer orbits `x₋` of `u` and `x₊` of `v` beyond `∓(R_k + ρ)`, with constants
independent of `k`. These are the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`, under which the jets of
`w_k - w_{R_k}` tend to zero in `Lᵖ` of the strip.

* **The a priori estimate in `W^{1,p}`.** The differences `w_k - w_{R_k}` are `C²` and of period
  one in `t`, so for `1 ≤ p < ∞` the classes `ξ_k` of their jets lie in `W^{1,p}`
  (`TauCeti.CylinderSobolev.toLp_jet_mem_W1p`), and `‖ξ_k‖ → 0`
  (`TauCeti.Floer.exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue`).
* **The kernel components tend to zero.** The linearized operators `D_{w_R}` are bounded
  uniformly in `R` (`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_le`) and
  the right inverses `Q` of the gluing theorem have norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, so the kernel
  components `ξ_k - Q (D_{w_{R_k}} ξ_k)` tend to zero as well.
* **Surjectivity of the gluing construction.** Each `w_k` is a weak solution `w_{R_k} + ξ_k`
  (`TauCeti.SymplecticForm.ae_floer_add_of_floerOperator_eq_zero`). So for every `ε > 0` and every
  large `k`, `ξ_k` has norm at most `ε`, its kernel component has norm at most `ε`, and it is the
  only weak solution in the ball of radius `r` with that kernel component
  (`TauCeti.SymplecticForm.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue`).
  For `ε ≤ r / 2` this says that `w_k` is the solution which the gluing theorem attaches to a
  kernel element of norm at most `r / 2`.

The neck and end bounds are assumed here. For Floer cylinders of small energy on the necks they
have the form of the exponential decay near a nondegenerate orbit
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`);
deriving them from the energy, and identifying the kernel of `D_{w_R}` with the gluing parameter
and the translations, are not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the surjectivity of the gluing map and the a
  priori estimates behind it.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Floer

open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The a priori estimate near a broken trajectory, in `W^{1,p}`.** Under the hypotheses of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue`, with `x`, `u`, `v` and the
`w_k` of class `C²` and of period one in `t`, and `1 ≤ p < ∞`, there are elements `ξ_k` of
`W^{1,p}(ℝ × S¹, V)` whose norms tend to zero and which, for all large `k`, are the classes of the
jets of `w_k - w_{R_k}`. -/
theorem exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue {ι : Type*} {l : Filter ι}
    {x xm xp : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ ρ : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop)
    (hx : ContDiff ℝ 2 x) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hw : ∀ k, ContDiff ℝ 2 (w k)) (hxper : Periodic x 1)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * Real.exp (-(κ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * Real.exp (κ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * Real.exp (κ * s))
    (hvp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * Real.exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * Real.exp (-(κ * (R k - |s|))))
    (hwm : ∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤
        C * Real.exp (κ * (s + R k)))
    (hwp : ∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
        C * Real.exp (-(κ * (s - R k)))) :
    ∃ ξ : ι → CylinderSobolev.W1p V p, Tendsto (fun k ↦ ‖ξ k‖) l (𝓝 0) ∧
      ∀ᶠ k in l, (ξ k : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
        jet (w k - preglue x u v (R k)) := by
  obtain ⟨hmem, hlim⟩ := eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue p hκ hR
    (hx.of_le one_le_two) (hu.of_le one_le_two) (hv.of_le one_le_two)
    (fun k ↦ (hw k).of_le one_le_two) hwu hdwu hwv hdwv hux hum hvx hvp hwx hwm hwp
  -- The differences `w_k - w_{R_k}` are `C²` and of period one in `t`.
  have hd (k : ι) : ContDiff ℝ 2 (w k - preglue x u v (R k)) :=
    (hw k).sub (contDiff_preglue hx hu hv)
  have hdp (k : ι) (s t : ℝ) :
      (w k - preglue x u v (R k)) (s, t + 1) = (w k - preglue x u v (R k)) (s, t) := by
    simp only [Pi.sub_apply, hwper, periodic_preglue hxper hup hvper s t]
  classical
  refine ⟨fun k ↦ if h : MemLp (jet (w k - preglue x u v (R k))) p stripMeasure then
    ⟨h.toLp _, CylinderSobolev.toLp_jet_mem_W1p hpt (hd k) (hdp k) h⟩ else 0, ?_,
    hmem.mono fun k hk ↦ by simp only [hk, ↓reduceDIte]; exact hk.coeFn_toLp⟩
  -- Where the jet lies in `Lᵖ`, the norm of `ξ_k` is the `Lᵖ` norm of the jet.
  have h0 : Tendsto (fun k ↦ (eLpNorm (jet (w k - preglue x u v (R k))) p stripMeasure).toReal) l
      (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  refine h0.congr' (hmem.mono fun k hk ↦ ?_)
  simp only [hk, ↓reduceDIte]
  exact (Lp.norm_toLp _ hk).symm

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The linearized operators along the pre-glued maps of trajectories converging at an
exponential rate are bounded uniformly in `R`, also when `Lᵖ` is trivial. -/
private theorem exists_nonneg_eventually_norm_floerSobolevOperator_preglue_apply_le
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ R' in atTop, ∀ y : CylinderSobolev.W1p V p,
      ‖ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
        (preglue x u v R') y‖ ≤ b * ‖y‖ := by
  rcases subsingleton_or_nontrivial (Lp V p stripMeasure) with hL | hL
  · exact ⟨0, le_rfl, Eventually.of_forall fun R' y ↦ by
      rw [Subsingleton.elim (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) (preglue x u v R') y) 0, norm_zero, zero_mul]⟩
  -- Uniform `C¹` convergence at the ends follows from the exponential rate.
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hexp' : Tendsto (fun s ↦ C * Real.exp (κ * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  refine ⟨_, add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) zero_le_one,
    (ω.eventually_norm_floerSobolevOperator_preglue_le (q := p) hJ hH hJp hHp hx hxp hu hv
      (tendstoUniformly_of_eventually_norm_sub_le hexp hux)
      (tendstoUniformly_of_eventually_norm_sub_le hexp hdux)
      (tendstoUniformly_of_eventually_norm_sub_le hexp' hvx)
      (tendstoUniformly_of_eventually_norm_sub_le hexp' hdvx)
      (memLp_floerJetCoeff_of_comp_eq_id ω hQu) (memLp_floerJetCoeff_of_comp_eq_id ω hQv)).mono
      fun R' hR' y ↦ (le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hR' (norm_nonneg _))⟩

/-- **Floer cylinders converging to a broken trajectory are glued solutions.** Let `2 < p < ∞`.
Let `u` and `v` be `C²` Floer cylinders of period one in `t` forming a regular trajectory broken
once at the orbit `x`, under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq`, and let `u`
converge to `x₋` as `s → -∞` and `v` to `x₊` as `s → +∞`, in `C¹` at the rate `e^{-κ |s|}`.
Let `w_k` be `C²` Floer cylinders of period one in `t` and `R_k → ∞` gluing
parameters such that the translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in `C¹`, locally
uniformly, and `w_k` is within `C e^{-κ (R_k - |s|)}` in `C¹` of the stationary cylinder over `x` on
the neck `|s| ≤ R_k - ρ` and within `C e^{-κ (|s| - R_k)}` of those over `x₋` and `x₊` beyond
`∓(R_k + ρ)`.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_{w_{R_k}}` along
the pre-glued map, of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. The class `ξ ∈ W^{1,p}(ℝ × S¹, V)` of the
jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm
at most `ε`, `w_{R_k} + ξ` is a weak solution of the Floer equation, and `ξ` is the only weak
solution of norm at most `r` with that kernel component. For `ε ≤ r / 2`, `w_k` is thus the
solution that the gluing theorem attaches to a kernel element of norm at most `r / 2`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {x xm xp : ℝ → V} {u v : ℝ × ℝ → V} {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V}
    {R : ι → ℝ} {C κ ρ : ℝ}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤ C * Real.exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * Real.exp (-(κ * s)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → V → V →L[ℝ] V}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hG' : ∀ t y, HasFDerivAt (fun y ↦ -J t y (ω.hamiltonianVectorField (H t) y)) (G' t y) y)
    (hG'K : ∀ t y, ‖G' t y‖ ≤ L)
    (hG'L : ∀ t, LipschitzWith N (G' t))
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (w k) z = 0)
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (hwx : ∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤
        C * Real.exp (-(κ * (R k - |s|))))
    (hwm : ∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xm t)‖ ≤
        C * Real.exp (κ * (s + R k)))
    (hwp : ∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
      ‖fderiv ℝ (w k) (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤
        C * Real.exp (-(κ * (s - R k)))) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∃ ξ : CylinderSobolev.W1p V p,
        (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ ε ∧
        ‖ξ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v (R k)) ξ)‖ ≤ ε ∧
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
            J z.2 (preglue x u v (R k) z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2)
                  (preglue x u v (R k) z + continuousValue p ξ z)) = 0) ∧
        ∀ η : CylinderSobolev.W1p V p, ‖η‖ ≤ r →
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v (R k)) z (1, 0) +
                ((η : Lp (V × V × V) p stripMeasure) z).2.1 +
              J z.2 (preglue x u v (R k) z + continuousValue p η z)
                (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2)
                    (preglue x u v (R k) z + continuousValue p η z)) = 0) →
          η - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              (preglue x u v (R k)) η) =
            ξ - Q (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              (preglue x u v (R k)) ξ) →
          η = ξ := by
  -- The radius `r` and the right inverses of the gluing theorem.
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq hp hpt hJ hH hJp
      hHp hx hxp (hu.of_le one_le_two) (hv.of_le one_le_two) hκ hux hdux hvx hdvx huF hvF hQu hQv
      huB hvB hJC hJ' hJ'K hJ'L hG' hG'K hG'L
  -- The operators `D_{w_R}` are bounded uniformly in `R`.
  obtain ⟨b, hb0, hb⟩ := exists_nonneg_eventually_norm_floerSobolevOperator_preglue_apply_le ω
    hJ hH hJp hHp hx hxp (hu.of_le one_le_two) (hv.of_le one_le_two) hκ hux hdux hvx hdvx hQu hQv
  -- The estimates of `u` and `v` near `x` in the form of the a priori estimate, with `2 C`.
  have hC : 0 ≤ C := by
    obtain ⟨s, hs⟩ := hux.exists
    nlinarith [(norm_nonneg _).trans (hs 0), Real.exp_pos (-(κ * s))]
  have hW (e : ℝ) : C * Real.exp e ≤ 2 * C * Real.exp e := by nlinarith [Real.exp_pos e]
  have hx2 : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hH hx
  obtain ⟨ξ, hξ0, hξae⟩ := exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue (C := 2 * C)
    (ρ := ρ) hpt hκ hR hx2 hu hv hw hxp hup hvp hwper hwu hdwu hwv hdwv
    ((hux.and hdux).mono fun s h t _ ↦ by rw [(hx t).deriv]; linarith [h.1 t, h.2 t])
    (hum.mono fun s h t ht ↦ (h t ht).trans (hW _))
    ((hvx.and hdvx).mono fun s h t _ ↦ by rw [(hx t).deriv]; linarith [h.1 t, h.2 t])
    (hvxp.mono fun s h t ht ↦ (h t ht).trans (hW _))
    (hwx.mono fun k h s hs t ht ↦ (h s hs t ht).trans (hW _))
    (hwm.mono fun k h s hs t ht ↦ (h s hs t ht).trans (hW _))
    (hwp.mono fun k h s hs t ht ↦ (h s hs t ht).trans (hW _))
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  -- Choose `k` so large that `‖ξ_k‖ ≤ δ`, where `δ (1 + 8 (‖Q_u‖ + ‖Q_v‖) b) ≤ ε` and `δ ≤ r`.
  set c := 1 + 8 * (‖Qu‖ + ‖Qv‖) * b with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [norm_nonneg Qu, norm_nonneg Qv]
  set δ := min r (ε / c)
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  filter_upwards [hξ0.eventually (eventually_le_nhds hδ), hξae, hR.eventually hev,
    hR.eventually hb] with k hk hkae ⟨Q, hQR, hQn, hinj, _⟩ hbk
  have hδc : δ * c ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans
    (div_mul_cancel₀ ε (by linarith)).le
  -- `w_k` is the weak solution `w_{R_k} + ξ_k`.
  have hξF := ae_floer_add_of_floerOperator_eq_zero ω hp hpt
    ((contDiff_preglue hx2 hu hv).differentiable two_ne_zero) ((hw k).differentiable two_ne_zero)
    (fun s t ↦ periodic_preglue hxp hup hvp s t) (hwper k) (hwF k) hkae
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hξF
  have hkr : ‖ξ k‖ ≤ r := hk.trans (min_le_left _ _)
  refine ⟨Q, hQR, hQn, ξ k, hkae, ?_, ?_, hξF, fun η hη hηF hηk ↦ ?_⟩
  · exact hk.trans ((min_le_right _ _).trans (div_le_self hε.le hc1))
  · -- The kernel component is at most `(1 + ‖Q‖ b) ‖ξ_k‖ ≤ c δ ≤ ε`.
    calc _ ≤ ‖ξ k‖ + ‖Q‖ * (b * ‖ξ k‖) := (norm_sub_le _ _).trans (add_le_add_right
            ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hbk _) (norm_nonneg _))) _)
      _ ≤ ‖ξ k‖ + 8 * (‖Qu‖ + ‖Qv‖) * (b * ‖ξ k‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hQn (mul_nonneg hb0 (norm_nonneg _))) _
      _ = ‖ξ k‖ * c := by rw [hc]; ring
      _ ≤ δ * c := mul_le_mul_of_nonneg_right hk (by linarith)
      _ ≤ ε := hδc
  · -- Two solutions in the ball of radius `r` with equal kernel components agree.
    have hle := hinj η (ξ k) hη hkr hηF hξF
    rw [hηk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

end TauCeti.SymplecticForm
