/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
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

The same holds for domain-dependent Floer data, as in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing`: `u` and `v` solve the Floer
equations of data that are the cylindrical data `(J_t, 0, H_t)` near the glued ends, such as a
continuation cylinder or the capped pair of pants read on the cylinder, and `w_k` solves that of
the data `(J_{R_k}, K_s^{R_k}, K_t^{R_k})` which are those of `u` and of `v` translated by `±R_k`
on the two halves of the strip
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq`). The
statement for the datum `K = H_t dt` is its case of constant data. When `u` is a Floer cylinder of
`K = H_t dt` and `v` carries data `D` that are cylindrical for large `-s`, the data along `w_k` can
be taken to be the translate `D(s - R_k, t)`, and the hypotheses are then on `u`, `v` and `D` alone
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`), as for the
existence of the glued cylinders,
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_sub`.
Symmetrically, when `v` is a Floer cylinder of `K = H_t dt` and `u` carries data `D` that are
cylindrical for large `s`, the data along `w_k` can be taken to be the translate `D(s + R_k, t)`
(`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_add`), as for
`TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_comp_add`.
The operators `D_{w_R}` of these data are bounded uniformly in `R` by
`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_le_of_eventually_eq`.

The neck and end bounds are assumed here. For Floer cylinders of small energy on the necks they
have the form of the exponential decay near a nondegenerate orbit
(`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`).
That the necks and ends of a sequence converging to a broken trajectory have small energy and stay
near the orbits, which gives these bounds, is proved in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck`, together with the resulting a priori
estimate
`SymplecticForm.eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`.
Identifying the kernel of `D_{w_R}` with the gluing parameter and the translations is not treated
here.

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
  obtain ⟨hmem, hlim⟩ := eventually_memLp_and_tendsto_eLpNorm_jet_sub_preglue p
    (zero_lt_one.trans_le Fact.out).ne' hκ hR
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
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ} {C κ : ℝ}

/-- The linearized operators along the pre-glued maps of trajectories converging at an
exponential rate are bounded uniformly in `R`, also when `Lᵖ` is trivial. -/
private theorem exists_nonneg_eventually_norm_floerSobolevOperator_preglue_apply_le
    (ω : SymplecticForm V) (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ R' in atTop, ∀ y : CylinderSobolev.W1p V p,
      ‖ω.floerSobolevOperator p (Jg R') (Ksg R') (Ktg R') (preglue x u v R') y‖ ≤ b * ‖y‖ := by
  rcases subsingleton_or_nontrivial (Lp V p stripMeasure) with hL | hL
  · exact ⟨0, le_rfl, Eventually.of_forall fun R' y ↦ by
      rw [Subsingleton.elim (ω.floerSobolevOperator p (Jg R') (Ksg R') (Ktg R')
        (preglue x u v R') y) 0, norm_zero, zero_mul]⟩
  -- Uniform `C¹` convergence at the ends follows from the exponential rate.
  obtain ⟨hux', hdux', hvx', hdvx'⟩ := tendstoUniformly_ends_of_exp hκ hux hdux hvx hdvx
  refine ⟨_, add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) zero_le_one,
    (ω.eventually_norm_floerSobolevOperator_preglue_le_of_eventually_eq (q := p) hJ hH hJp hHp hx
      hxp hu hv hux' hdux' hvx' hdvx' hdu hdv hgu hgv (memLp_floerJetCoeff_of_comp_eq_id ω hQu)
      (memLp_floerJetCoeff_of_comp_eq_id ω hQv)).mono
      fun R' hR' y ↦ (le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hR' (norm_nonneg _))⟩

/-- The a priori estimate near a broken trajectory in `W^{1,p}`
(`TauCeti.Floer.exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue`), with the convergence of
`u` and `v` to the orbit `x` at the glued ends given as in the gluing theorem, through the
Hamiltonian vector field of `H`. -/
private theorem exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue_of_exp
    (ω : SymplecticForm V) (hpt : p ≠ ∞) {xm xp : ℝ → V} {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {ρ : ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hκ : 0 < κ)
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
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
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
    ∃ ξ : ι → CylinderSobolev.W1p V p, Tendsto (fun k ↦ ‖ξ k‖) l (𝓝 0) ∧
      ∀ᶠ k in l, (ξ k : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
        jet (w k - preglue x u v (R k)) := by
  -- The estimates of `u` and `v` near `x` in the form of the a priori estimate, with `2 C`.
  have hC : 0 ≤ C := by
    obtain ⟨s, hs⟩ := hux.exists
    nlinarith [(norm_nonneg _).trans (hs 0), Real.exp_pos (-(κ * s))]
  have hW (e : ℝ) : C * Real.exp e ≤ 2 * C * Real.exp e := by nlinarith [Real.exp_pos e]
  exact exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue (C := 2 * C) (ρ := ρ) hpt hκ hR
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hH hx) hu hv hw hxp
    hup hvp hwper hwu hdwu hwv hdwv
    ((hux.and hdux).mono fun s h t _ ↦ by rw [(hx t).deriv]; linarith [h.1 t, h.2 t])
    (hum.mono fun s h t ht ↦ (h t ht).trans (hW _))
    ((hvx.and hdvx).mono fun s h t _ ↦ by rw [(hx t).deriv]; linarith [h.1 t, h.2 t])
    (hvxp.mono fun s h t ht ↦ (h t ht).trans (hW _))
    (hwx.mono fun k h s hs t ht ↦ (h s hs t ht).trans (hW _))
    (hwm.mono fun k h s hs t ht ↦ (h s hs t ht).trans (hW _))
    (hwp.mono fun k h s hs t ht ↦ (h s hs t ht).trans (hW _))

/-- **Floer cylinders of domain-dependent data converging to a broken trajectory are glued
solutions.** Let `2 < p < ∞`. Let `u` and `v` be `C²` cylinders of period one in `t`, solving the
Floer equations of data `(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)` and forming a regular
trajectory broken once at the orbit `x`, under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq`, and
let `u` converge to `x₋` as `s → -∞` and `v` to `x₊` as `s → +∞`, in `C¹` at the rate
`e^{-κ |s|}`. Let `R_k → ∞` be gluing parameters and `w_k` be `C²` cylinders of period one in `t`
solving the Floer equation of the data `(J_{R_k}, K_s^{R_k}, K_t^{R_k})`, such that the
translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in `C¹`, locally uniformly, and `w_k` is
within `C e^{-κ (R_k - |s|)}` in `C¹` of the stationary cylinder over `x` on the neck
`|s| ≤ R_k - ρ` and within `C e^{-κ (|s| - R_k)}` of those over `x₋` and `x₊` beyond `∓(R_k + ρ)`.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_{w_{R_k}}` of
these data along the pre-glued map, of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. The class
`ξ ∈ W^{1,p}(ℝ × S¹, V)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` is a weak solution of the Floer
equation, and `ξ` is the only weak solution of norm at most `r` with that kernel component. For
`ε ≤ r / 2`, `w_k` is thus the solution that the gluing theorem attaches to a kernel element of norm
at most `r / 2`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {xm xp : ℝ → V} {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {ρ : ℝ} (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hκ : 0 < κ)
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
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B C₀ : ℝ} {K M L N : ℝ≥0}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z)))
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (Jg (R k)) (Ksg (R k)) (Ktg (R k)) (w k) z = 0)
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
      (ω.floerSobolevOperator p (Jg (R k)) (Ksg (R k)) (Ktg (R k)) (preglue x u v (R k))).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∃ ξ : CylinderSobolev.W1p V p,
        (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ ε ∧
        ‖ξ - Q (ω.floerSobolevOperator p (Jg (R k)) (Ksg (R k)) (Ktg (R k))
            (preglue x u v (R k)) ξ)‖ ≤ ε ∧
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksg (R k) z)
                (preglue x u v (R k) z + continuousValue p ξ z) +
            Jg (R k) z (preglue x u v (R k) z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktg (R k) z)
                  (preglue x u v (R k) z + continuousValue p ξ z)) = 0) ∧
        ∀ η : CylinderSobolev.W1p V p, ‖η‖ ≤ r →
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (Ksg (R k) z)
                  (preglue x u v (R k) z + continuousValue p η z) +
              Jg (R k) z (preglue x u v (R k) z + continuousValue p η z)
                (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (Ktg (R k) z)
                    (preglue x u v (R k) z + continuousValue p η z)) = 0) →
          η - Q (ω.floerSobolevOperator p (Jg (R k)) (Ksg (R k)) (Ktg (R k))
              (preglue x u v (R k)) η) =
            ξ - Q (ω.floerSobolevOperator p (Jg (R k)) (Ksg (R k)) (Ktg (R k))
              (preglue x u v (R k)) ξ) →
          η = ξ := by
  -- The radius `r` and the right inverses of the gluing theorem.
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq
      hp hpt hJp hHp hx hxp (hu.of_le one_le_two) (hv.of_le one_le_two) hκ hux hdux hvx hdvx hJu
      hKsu hKtu hJv hKsv hKtv hdu hdv hgu hgv huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K hJu'L
      hJv'L hGu'K hGv'K hGu'L hGv'L
  -- The cylindrical data are as smooth as the data of `u`, which they are for large `s`.
  have hJ : ContDiff ℝ 1 (uncurry J) :=
    contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq hJu (hdu.mono fun _ h t ↦ (h t).1)
  have hH : ContDiff ℝ 2 (uncurry H) :=
    contDiff_uncurry_of_contDiff_uncurry_of_eventually_eq hKtu (hdu.mono fun _ h t ↦ (h t).2.2)
  -- The operators `D_{w_R}` are bounded uniformly in `R`.
  obtain ⟨b, hb0, hb⟩ := exists_nonneg_eventually_norm_floerSobolevOperator_preglue_apply_le ω
    hJ hH hJp hHp hx hxp (hu.of_le one_le_two) (hv.of_le one_le_two) hκ hux hdux hvx hdvx hdu hdv
    hgu hgv hQu hQv
  -- The jets of `w_k - w_{R_k}` tend to zero in `W^{1,p}`.
  have hx2 : ContDiff ℝ 2 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hH hx
  obtain ⟨ξ, hξ0, hξae⟩ := exists_tendsto_norm_and_eventually_ae_eq_jet_sub_preglue_of_exp ω hpt
    hH hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hum hvxp hR hw hwper hwu hdwu hwv hdwv hwx hwm hwp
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
  -- `w_k` is the weak solution `w_{R_k} + ξ_k`. The periodicity of the pre-glued map is passed
  -- pointwise in `t`, the form of `hwper` that `ae_floer_add_of_floerOperator_eq_zero` takes.
  have hξF := ae_floer_add_of_floerOperator_eq_zero ω hp hpt
    ((contDiff_preglue hx2 hu hv).differentiable two_ne_zero) ((hw k).differentiable two_ne_zero)
    (fun s t ↦ periodic_preglue hxp hup hvp s t) (hwper k) (hwF k) hkae
  have hkr : ‖ξ k‖ ≤ r := hk.trans (min_le_left _ _)
  refine ⟨Q, hQR, hQn, ξ k, hkae, ?_, ?_, hξF, fun η hη hηF hηk ↦ ?_⟩
  · exact hk.trans ((min_le_right _ _).trans (div_le_self hε.le hc1))
  · -- The kernel component is at most `(1 + ‖Q‖ b) ‖ξ_k‖ ≤ c δ ≤ ε`.
    calc _ ≤ (1 + 8 * (‖Qu‖ + ‖Qv‖) * b) * ‖ξ k‖ :=
          norm_sub_apply_le_of_opNorm_le_of_norm_le Q hQn (hbk _)
      _ = ‖ξ k‖ * c := by rw [hc, mul_comm]
      _ ≤ δ * c := mul_le_mul_of_nonneg_right hk (by linarith)
      _ ≤ ε := hδc
  · -- Two solutions in the ball of radius `r` with equal kernel components agree.
    have hle := hinj η (ξ k) hη hkr hηF hξF
    rw [hηk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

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
solution that the gluing theorem attaches to a kernel element of norm at most `r / 2`. This is the
case of data `(J_t, 0, H_t)` at every point of `TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq`. -/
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
  -- The cylindrical datum is the domain-dependent datum that is cylindrical everywhere.
  have hJz : ContDiff ℝ 1 (uncurry fun z : ℝ × ℝ ↦ J z.2) := hJ.uncurry_comp_snd
  have hHz : ContDiff ℝ 2 (uncurry fun z : ℝ × ℝ ↦ H z.2) := hH.uncurry_comp_snd
  obtain ⟨hJ'K', hJ'L', hG'K', hG'L'⟩ :=
    norm_fderiv_floerZerothOrder_cylindrical_le_and_lipschitzWith ω hJ' hJ'K hJ'L hG' hG'K hG'L
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq
      (J := J) (H := H) (Ksu := fun _ _ ↦ 0) (Ksv := fun _ _ ↦ 0) (Jg := fun _ z ↦ J z.2)
      (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ z ↦ H z.2) hp hpt hJp hHp hx hxp hu hv
      hup hvp hκ hux hdux hvx hdvx hum hvxp hJz contDiff_const hHz hJz contDiff_const hHz
      (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
      (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (eventually_cylindricalData_translate J H).1
      (eventually_cylindricalData_translate J H).2 huF hvF hQu hQv huB hvB (fun z y ↦ hJC z.2 y)
      (fun z y ↦ hJC z.2 y) hJ'K' hJ'K' hJ'L' hJ'L' hG'K' hG'K' hG'L' hG'L' hR hw hwper hwF hwu
      hdwu hwv hdwv hwx hwm hwp
  -- With `K_s = 0`, the weak equations of the two forms agree.
  refine ⟨r, hr, fun ε hε ↦ (hev ε hε).mono fun k ⟨Q, hQR, hQn, ξ, hξ, hξn, hξk, hξF, huniq⟩ ↦
    ⟨Q, hQR, hQn, ξ, hξ, hξn, hξk,
      hξF.mono fun z hz ↦ by
        simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hz,
      fun η hη hηF hηk ↦ huniq η hη
        (hηF.mono fun z hz ↦ by
          simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hz) hηk⟩⟩
/-- **Floer cylinders converging to a Floer cylinder broken off the negative end of
domain-dependent data are glued solutions.** Let `2 < p < ∞`. Let `u` be a `C²` Floer cylinder of
the datum `K = H_t dt` and `v` a `C²` solution of the Floer equation of data
`D = (J_v, K_s^v, K_t^v)` that are the cylindrical data `(J_t, 0, H_t)` for large `-s`, such as a
continuation cylinder or the capped pair of pants read on the cylinder, both of period one in `t`,
forming a regular trajectory broken once at the orbit `x` under the hypotheses of
`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_eq_of_floerOperator_eq_zero_preglue_comp_sub`, and let
`u` converge to `x₋` as `s → -∞` and `v` to `x₊` as `s → +∞`, in `C¹` at the rate `e^{-κ |s|}`.
Let `R_k → ∞` be gluing parameters and `w_k` be `C²` cylinders of period one in `t` solving the
Floer equation of the translated data `D(s - R_k, t)`, such that the translates `w_k(s ∓ R_k, t)`
converge to `u` and to `v` in `C¹`, locally uniformly, and `w_k` is within `C e^{-κ (R_k - |s|)}`
in `C¹` of the stationary cylinder over `x` on the neck `|s| ≤ R_k - ρ` and within
`C e^{-κ (|s| - R_k)}` of those over `x₋` and `x₊` beyond `∓(R_k + ρ)`.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_{w_{R_k}}` of the
translated data along the pre-glued map, of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. The class
`ξ ∈ W^{1,p}(ℝ × S¹, V)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` is a weak solution of the Floer
equation, and `ξ` is the only weak solution of norm at most `r` with that kernel component. This is
`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq` for the
translated data `D(s - R, t)`, which are the cylindrical data on `s < 0` for large `R`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {xm xp : ℝ → V} {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {ρ : ℝ} (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hκ : 0 < κ)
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
    (hJv : ContDiff ℝ 1 (uncurry Jv)) (hKsv : ContDiff ℝ 2 (uncurry Ksv))
    (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'v : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'v : ℝ × ℝ → V → V →L[ℝ] V} (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJv' : ∀ z y, HasFDerivAt (Jv z) (J'v z y) y) (hJ'vK : ∀ z y, ‖J'v z y‖ ≤ K)
    (hJ'vL : ∀ z, LipschitzWith M (J'v z))
    (hGv' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Jv Ksv Ktv z) (G'v z y) y)
    (hG'vK : ∀ z y, ‖G'v z y‖ ≤ L) (hG'vL : ∀ z, LipschitzWith N (G'v z))
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Jv (z - (R k, 0)))
      (fun z ↦ Ksv (z - (R k, 0))) (fun z ↦ Ktv (z - (R k, 0))) (w k) z = 0)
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
      (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0))) (fun z ↦ Ksv (z - (R k, 0)))
          (fun z ↦ Ktv (z - (R k, 0))) (preglue x u v (R k))).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∃ ξ : CylinderSobolev.W1p V p,
        (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ ε ∧
        ‖ξ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0))) (fun z ↦ Ksv (z - (R k, 0)))
            (fun z ↦ Ktv (z - (R k, 0))) (preglue x u v (R k)) ξ)‖ ≤ ε ∧
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksv (z - (R k, 0)))
                (preglue x u v (R k) z + continuousValue p ξ z) +
            Jv (z - (R k, 0)) (preglue x u v (R k) z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktv (z - (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p ξ z)) = 0) ∧
        ∀ η : CylinderSobolev.W1p V p, ‖η‖ ≤ r →
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (Ksv (z - (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p η z) +
              Jv (z - (R k, 0)) (preglue x u v (R k) z + continuousValue p η z)
                (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (Ktv (z - (R k, 0)))
                    (preglue x u v (R k) z + continuousValue p η z)) = 0) →
          η - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0)))
              (fun z ↦ Ksv (z - (R k, 0))) (fun z ↦ Ktv (z - (R k, 0)))
              (preglue x u v (R k)) η) =
            ξ - Q (ω.floerSobolevOperator p (fun z ↦ Jv (z - (R k, 0)))
              (fun z ↦ Ksv (z - (R k, 0))) (fun z ↦ Ktv (z - (R k, 0)))
              (preglue x u v (R k)) ξ) →
          η = ξ := by
  -- The cylindrical data of `u` are the data `D` at a large negative `s`, so the hypotheses on
  -- them follow from those on `D`.
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdv
  obtain ⟨hJuC, hJu'K, hJv'K, hJu'L, hJv'L, hGu'K, hGv'K, hGu'L, hGv'L⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdv hJvC hJv' hJ'vK hJ'vL hGv' hG'vK hG'vL
  -- Along `w_R` the translated data `D(s - R, t)` are the cylindrical data on `s < 0`.
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq
    hp hpt (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    (Jg := fun R z ↦ Jv (z - (R, 0))) (Ksg := fun R z ↦ Ksv (z - (R, 0)))
    (Ktg := fun R z ↦ Ktv (z - (R, 0))) hJp hHp hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hum
    hvxp (hJ hJv).uncurry_comp_snd contDiff_const (hH hKtv).uncurry_comp_snd hJv hKsv hKtv
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K
    hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L hR hw hwper hwF hwu hdwu hwv hdwv hwx hwm hwp

/-- **Floer cylinders converging to a Floer cylinder broken off the positive end of
domain-dependent data are glued solutions.** Let `2 < p < ∞`. Let `u` be a `C²` solution of the
Floer equation of data `D = (J_u, K_s^u, K_t^u)` that are the cylindrical data `(J_t, 0, H_t)` for
large `s`, such as a continuation cylinder or the capped pair of pants read on the cylinder, and
`v` a `C²` Floer cylinder of the datum `K = H_t dt`, both of period one in `t`, forming a regular
trajectory broken once at the orbit `x`: `u` converges to `x` as `s → +∞` and `v` as `s → -∞`, in
`C¹` at the rate `e^{-κ |s|}`, and the linearized operators
`D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded right inverses `Q_u`, `Q_v`. Let `u`
converge to `x₋` as `s → -∞` and `v` to `x₊` as `s → +∞`, in `C¹` at the same rate. Suppose that
`J_u` is bounded, with derivatives in the target point of `J_u` and of the zeroth-order term of `D`
that are bounded and Lipschitz. Let `R_k → ∞` be gluing parameters and `w_k` be `C²` cylinders of
period one in `t` solving the Floer equation of the translated data `D(s + R_k, t)`, such that the
translates `w_k(s ∓ R_k, t)` converge to `u` and to `v` in `C¹`, locally uniformly, and `w_k` is
within `C e^{-κ (R_k - |s|)}` in `C¹` of the stationary cylinder over `x` on the neck
`|s| ≤ R_k - ρ` and within `C e^{-κ (|s| - R_k)}` of those over `x₋` and `x₊` beyond `∓(R_k + ρ)`.

Then there is `r > 0`, the radius of the gluing theorem, such that for every `ε > 0` and every large
`k` the following holds for some right inverse `Q` of the linearized operator `D_{w_{R_k}}` of the
translated data along the pre-glued map, of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. The class
`ξ ∈ W^{1,p}(ℝ × S¹, V)` of the jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` is a weak solution of the Floer
equation, and `ξ` is the only weak solution of norm at most `r` with that kernel component. This is
`TauCeti.SymplecticForm.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq` for the
translated data `D(s + R, t)`, which are the cylindrical data on `s ≥ 0` for large `R`, as in the
existence theorem `TauCeti.SymplecticForm.`
`exists_eventually_exists_floerOperator_eq_zero_preglue_comp_add`. The cylindrical data
`(J_t, 0, H_t)` inherit their smoothness and bounds from `D`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_add
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) {xm xp : ℝ → V} {ι : Type*} {l : Filter ι}
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {ρ : ℝ} (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hκ : 0 < κ)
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
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    {B : ℝ} (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    {C₀ : ℝ} {K M L N : ℝ≥0} {J'u : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G'u : ℝ × ℝ → V → V →L[ℝ] V} (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀)
    (hJu' : ∀ z y, HasFDerivAt (Ju z) (J'u z y) y) (hJ'uK : ∀ z y, ‖J'u z y‖ ≤ K)
    (hJ'uL : ∀ z, LipschitzWith M (J'u z))
    (hGu' : ∀ z y, HasFDerivAt (ω.floerZerothOrder Ju Ksu Ktu z) (G'u z y) y)
    (hG'uK : ∀ z y, ‖G'u z y‖ ≤ L) (hG'uL : ∀ z, LipschitzWith N (G'u z))
    (hR : Tendsto R l atTop) (hw : ∀ k, ContDiff ℝ 2 (w k))
    (hwper : ∀ k s t, w k (s, t + 1) = w k (s, t))
    (hwF : ∀ k, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun z ↦ Ju (z + (R k, 0)))
      (fun z ↦ Ksu (z + (R k, 0))) (fun z ↦ Ktu (z + (R k, 0))) (w k) z = 0)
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
      (ω.floerSobolevOperator p (fun z ↦ Ju (z + (R k, 0))) (fun z ↦ Ksu (z + (R k, 0)))
          (fun z ↦ Ktu (z + (R k, 0))) (preglue x u v (R k))).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
      ∃ ξ : CylinderSobolev.W1p V p,
        (ξ : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] jet (w k - preglue x u v (R k)) ∧
        ‖ξ‖ ≤ ε ∧
        ‖ξ - Q (ω.floerSobolevOperator p (fun z ↦ Ju (z + (R k, 0))) (fun z ↦ Ksu (z + (R k, 0)))
            (fun z ↦ Ktu (z + (R k, 0))) (preglue x u v (R k)) ξ)‖ ≤ ε ∧
        (∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 -
              ω.hamiltonianVectorField (Ksu (z + (R k, 0)))
                (preglue x u v (R k) z + continuousValue p ξ z) +
            Ju (z + (R k, 0)) (preglue x u v (R k) z + continuousValue p ξ z)
              (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (Ktu (z + (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p ξ z)) = 0) ∧
        ∀ η : CylinderSobolev.W1p V p, ‖η‖ ≤ r →
          (∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v (R k)) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
                ω.hamiltonianVectorField (Ksu (z + (R k, 0)))
                  (preglue x u v (R k) z + continuousValue p η z) +
              Ju (z + (R k, 0)) (preglue x u v (R k) z + continuousValue p η z)
                (fderiv ℝ (preglue x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (Ktu (z + (R k, 0)))
                    (preglue x u v (R k) z + continuousValue p η z)) = 0) →
          η - Q (ω.floerSobolevOperator p (fun z ↦ Ju (z + (R k, 0)))
              (fun z ↦ Ksu (z + (R k, 0))) (fun z ↦ Ktu (z + (R k, 0)))
              (preglue x u v (R k)) η) =
            ξ - Q (ω.floerSobolevOperator p (fun z ↦ Ju (z + (R k, 0)))
              (fun z ↦ Ksu (z + (R k, 0))) (fun z ↦ Ktu (z + (R k, 0)))
              (preglue x u v (R k)) ξ) →
          η = ξ := by
  -- The cylindrical data of `v` are the data `D` at a large `s`, so the hypotheses on them follow
  -- from those on `D`.
  obtain ⟨hJ, hH, -, -, -⟩ := cylindrical_data_of_eventually_eq hdu
  obtain ⟨hJC, hJK, hJuK, hJL, hJuL, hGK, hGuK, hGL, hGuL⟩ :=
    cylindrical_bounds_of_eventually_eq ω hdu hJuC hJu' hJ'uK hJ'uL hGu' hG'uK hG'uL
  -- Along `w_R` the translated data `D(s + R, t)` are the cylindrical data on `s ≥ 0`.
  exact ω.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_of_eventually_eq
    hp hpt (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    (Jg := fun R z ↦ Ju (z + (R, 0))) (Ksg := fun R z ↦ Ksu (z + (R, 0)))
    (Ktg := fun R z ↦ Ktu (z + (R, 0))) hJp hHp hx hxp hu hv hup hvp hκ hux hdux hvx hdvx hum
    hvxp hJu hKsu hKtu (hJ hJu).uncurry_comp_snd contDiff_const (hH hKtu).uncurry_comp_snd hdu
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_forall_nonneg_comp_add_eq hdu) huF hvF hQu hQv huB hvB hJuC hJC hJuK hJK
    hJuL hJL hGuK hGK hGuL hGL hR hw hwper hwF hwu hdwu hwv hdwv hwx hwm hwp

end TauCeti.SymplecticForm
