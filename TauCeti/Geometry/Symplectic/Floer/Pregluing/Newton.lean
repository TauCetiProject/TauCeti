/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Newton
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Topology.Instances.Real.Periodic
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Gluing Floer cylinders broken at an orbit

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a
family of endomorphisms, both of period one in `t`, and consider the Floer operator of the
cylindrical datum `K = H_t dt`, `F(w) = ∂s w + J_t(w) (∂t w - X_{H_t}(w))`. A broken Floer
trajectory is a pair of Floer cylinders `u` and `v` asymptotic to the same one-periodic orbit `x`,
`u` as `s → +∞` and `v` as `s → -∞`. This file glues such a pair: for every large gluing parameter
`R` it corrects the pre-glued map `w_R` (`TauCeti.Floer.preglue`) to an actual solution
`w_R + ξ_R`, with `ξ_R` exponentially small in `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`.

The proof combines three estimates.

* **The defect.** If `u` and `v` converge to `x` exponentially in `C¹`, at the rate `κ`, the
  Floer operator `F(w_R)` of the pre-glued map has `Lᵖ` norm `O(e^{-κ R})`
  (`TauCeti.SymplecticForm.`
  `exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`).
* **Uniformly bounded right inverses.** If the linearized operators `D_u` and `D_v`, from
  `W^{1,p}` to `Lᵖ`, have bounded right inverses `Q_u` and `Q_v`, as they do along regular
  trajectories, then for every large `R` the linearized operator `D_{w_R}` has a right inverse of
  norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`).
* **The Newton step.** For the quasilinear section `S` of the Floer operator around `w_R`, the
  Floer section `TauCeti.SymplecticForm.floerSection`, a defect `c` with `2 ‖Q‖² Λ ‖c‖ < 1` is
  corrected by a zero `ξ` of `c + S` of norm at most `2 ‖Q‖ ‖c‖`; for a single approximate
  solution `w` this is `TauCeti.SymplecticForm.exists_norm_le_ae_floer_of_comp_eq_id`. Here
  `Λ = ‖e‖ (2 K + M B + N)`, with `e` the Sobolev embedding, depends only on the bound `K` and the
  Lipschitz constant `M` of the derivative `J'` of `J`, the Lipschitz constant `N` of the
  derivative `G'` of the zeroth-order term `G = -J X_H` and the bound `B` on `∂t w_R`, all uniform
  in `R`.

**The glued solutions.** Since the defect is `O(e^{-κ R})` and the constants of the Newton step are
uniform in `R`, the Newton condition holds for every large `R`, and the correction satisfies
`‖ξ_R‖ ≤ C e^{-κ R}`. The equation `F(w_R) + S ξ_R = 0` in `Lᵖ` says that `w_R + ξ_R` solves the
Floer equation `∂s u + J_t(u) (∂t u - X_{H_t}(u)) = 0` almost everywhere on the strip, with the
weak derivatives of `ξ_R`
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue`). The theorem also
returns the right inverse `Q_R` of `D_{w_R}`, of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, whose range
contains `ξ_R`.
When `J_t` is a complex structure and the data are of class `C^ℓ`, elliptic regularity
(`TauCeti.SymplecticForm.contDiff_add_continuousValue_of_ae_floer`) makes the glued map
`w_R + ξ_R` of class `C^ℓ`
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_contDiff_ae_floer_preglue`). This is the
existence half of the gluing theorem for broken Floer trajectories. Two complements are not
treated here: the uniqueness of the correction in the range of `Q_R`, which the Newton step
supplies (`TauCeti.eq_of_add_quasilinearSection_eq_zero`) and for which the range condition above
is the input, and the surjectivity of gluing, that the glued solutions exhaust the solutions near
the broken trajectory.

The Newton step needs global bounds: `J`, its derivative `J'` and the derivative `G'` of the
zeroth-order term bounded, and `J'` and `G'` Lipschitz in the value, uniformly in the domain point,
as for data that are constant outside a compact set. The `t`-derivatives of `u` and `v` are bounded.

## Main results

* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue`: for every large `R`
  there is `ξ_R ∈ W^{1,p}`, in the range of a right inverse of `D_{w_R}` of bounded norm, with
  `‖ξ_R‖ ≤ C e^{-κ R}` such that `w_R + ξ_R` solves the Floer equation almost everywhere.
* `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_contDiff_ae_floer_preglue`: for `C^ℓ`
  data with `J_t² = -1`, the glued maps `w_R + ξ_R` are moreover of class `C^ℓ`.

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813, on gluing Floer trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on gluing by the Newton iteration.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Newton step `TauCeti.SymplecticForm.exists_norm_le_ae_floer_of_comp_eq_id` for the
cylindrical datum `K = H_t dt`, with `J` of class `C¹` and `H` of class `C²`: then the
coefficients are continuous, with continuous derivatives in the value. -/
private theorem exists_norm_le_ae_floer_of_comp_eq_id_of_contDiff (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {H : ℝ → V → ℝ} {G' : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V} {B CJ δ : ℝ} {K L M N : ℝ≥0}
    (hJ : ContDiff ℝ 1 (uncurry J)) (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJC : ∀ t y, ‖J t y‖ ≤ CJ) (hJ'K : ∀ t y, ‖J' t y‖ ≤ K) (hJ'L : ∀ t, LipschitzWith M (J' t))
    (hH : ContDiff ℝ 2 (uncurry H))
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z)) (hw : ContDiff ℝ 1 w)
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hδ : 0 ≤ δ)
    (hF : eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w) p
      stripMeasure ≤ ENNReal.ofReal δ)
    {Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).comp Q =
      ContinuousLinearMap.id ℝ _)
    (hQc : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p‖ * (2 * K + M * B + N)) * δ < 1) :
    ∃ ξ ∈ Set.range Q, ‖ξ‖ ≤ 2 * ‖Q‖ * δ ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (w z + continuousValue p ξ z)
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (w z + continuousValue p ξ z)) = 0 := by
  have hpt' {n : WithTop ℕ∞} : ContDiff ℝ n fun q : (ℝ × ℝ) × V ↦ (q.1.2, q.2) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have hptc : Continuous fun q : (ℝ × ℝ) × V ↦ (q.1.2, q.2) :=
    continuous_fst.snd.prodMk continuous_snd
  have hG1 := ω.contDiff_uncurry_floerZerothOrder (n := 1) (J := fun z ↦ J z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (hJ.comp hpt') contDiff_const (hH.comp hpt')
  obtain ⟨ξ, hξQ, hξn, hξ⟩ := exists_norm_le_ae_floer_of_comp_eq_id ω hp hpt (J := fun z ↦ J z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (hJ.continuous.comp hptc) (fun z ↦ hJ' z.2)
    (((continuous_fderiv_slice_right (f := J) hJ).congr fun q ↦ (hJ' q.1 q.2).fderiv).comp hptc)
    (fun z ↦ hJC z.2) (fun z ↦ hJ'K z.2) (fun z ↦ hJ'L z.2) hG1.continuous hG
    ((continuous_fderiv_slice_right hG1).congr fun q ↦ (hG q.1 q.2).fderiv) hG'K hG'L
    (fun _ ↦ by simp) (fun z ↦ ((ω.contDiff_hamiltonianVectorField (n := 1)
      (hH.comp (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero) _)
    hw hwB hδ hF hQ hQc
  refine ⟨ξ, hξQ, hξn, ?_⟩
  filter_upwards [hξ] with z hz
  simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hz

/-- **Gluing Floer cylinders broken at an orbit.** Let `2 < p < ∞`. Let `J_t` be a `C¹` family of
endomorphisms and `H_t` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of
`X_{H_t}` of period one. Suppose that `J`, its derivative `J'` in the value and the derivative `G'`
of the zeroth-order term `G = -J X_H` of the Floer operator are bounded, with `J'` and `G'`
Lipschitz in the value, uniformly in the domain point. Let `u` and `v` be `C¹` Floer cylinders of
the datum `K = H_t dt`, of period one in `t` with bounded `t`-derivatives, converging to `x`
exponentially in `C¹` at the rate `κ > 0`, `u` as `s → +∞` and `v` as `s → -∞`, and suppose that
their linearized operators `D_u`, `D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ` have bounded right inverses.
Then for every large gluing parameter `R` the linearized operator `D_{w_R}` of the pre-glued map
`w_R` has a right inverse `Q_R` of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, and there is
`ξ_R = (ξ, ξ_s, ξ_t)` in the range of `Q_R` with `‖ξ_R‖ ≤ C e^{-κ R}` such that `w_R + ξ` solves
the Floer equation `∂s w_R + ξ_s + J_t(w_R + ξ) (∂t w_R + ξ_t - X_{H_t}(w_R + ξ)) = 0` almost
everywhere on the strip, with the continuous representative `ξ` of `ξ_R`. -/
theorem exists_eventually_exists_norm_le_ae_floer_preglue (ω : SymplecticForm V) (hp : 2 < p)
    (hpt : p ≠ ∞) {J : ℝ → V → V →L[ℝ] V} {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {H : ℝ → V → ℝ}
    {G' : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V} {u v : ℝ × ℝ → V} {B CJ C κ : ℝ}
    {K L M N : ℝ≥0} (hJ : ContDiff ℝ 1 (uncurry J)) (hJp : Periodic J 1)
    (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJC : ∀ t y, ‖J t y‖ ≤ CJ) (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t)) (hH : ContDiff ℝ 2 (uncurry H)) (hHp : Periodic H 1)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧ ∃ ξ ∈ Set.range Q, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2)
                (preglue x u v R z + continuousValue p ξ z)) = 0 := by
  -- The ends converge uniformly in `t`, as the right inverses along `w_R` require: they do on the
  -- fundamental domain `t ∈ [0, 1]`, at the rate `C e^{∓κ s}`, and all maps have period one in `t`.
  have hexp' : Tendsto (fun s ↦ C * Real.exp (κ * s)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)).const_mul C
  have hX₀p : Periodic (fun t ↦ ω.hamiltonianVectorField (H t) (x t)) 1 :=
    fun t ↦ by simp only [hHp t, hxp t]
  have hU {W : Type _} [NormedAddCommGroup W] {l : Filter ℝ} {a : ℝ → ℝ} {f : ℝ → ℝ → W}
      {g : ℝ → W} (hf : ∀ s, Periodic (f s) 1) (hg : Periodic g 1) (ha : Tendsto a l (𝓝 0))
      (h : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖f s t - g t‖ ≤ a s) : TendstoUniformly f g l :=
    Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc hf hg one_pos
      (tendstoUniformlyOn_of_dist_le ha (by simpa only [dist_eq_norm] using h))
  have hdX : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) 1 :=
    fun t ↦ by simp only [hX₀p t]
  have hQ := ω.eventually_exists_rightInverse_floerSobolevOperator_preglue (q := p) hJ hH hJp hHp
    hx hxp hu hv (hU (fun s t ↦ hup s t) hxp (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) hux)
    (hU (fun s t ↦ fderiv_add_snd_of_periodic_snd hup s t) hdX
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) hdux)
    (hU (fun s t ↦ hvp s t) hxp hexp' hvx)
    (hU (fun s t ↦ fderiv_add_snd_of_periodic_snd hvp s t) hdX hexp' hdvx) hQu hQv
  -- The defect `F(w_R)` is `O(e^{-κ R})` in `Lᵖ`.
  obtain ⟨C₁, hC₁⟩ := ω.exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero
    hH hJ.continuous hx hκ hu.continuous hv.continuous
    (Eventually.of_forall fun _ _ _ ↦ (hu.differentiable one_ne_zero) _) hux hdux
    (Eventually.of_forall fun _ _ _ ↦ (hv.differentiable one_ne_zero) _) hvx hdvx huF hvF
  -- `∂t w_R` is bounded uniformly in `R`, since the orbit is `C¹` with bounded velocity.
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx
  obtain ⟨Bx, hBx⟩ := hX₀p.exists_forall_norm_le one_ne_zero
    ((ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le (by norm_num))).continuous.comp
      (continuous_id.prodMk hx1.continuous))
  have hwB (R : ℝ) (z : ℝ × ℝ) : ‖fderiv ℝ (preglue x u v R) z (0, 1)‖ ≤ 2 * B + 3 * Bx :=
    norm_fderiv_preglue_apply_le hx (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero) huB hvB hBx
  -- With `‖Q_R‖ ≤ 8 K₀` and `‖F(w_R)‖ ≤ C₂ e^{-κ R}`, the Newton condition holds for large `R`.
  set K₀ := ‖Qu‖ + ‖Qv‖
  set Λ := ‖continuousValue (V := V) p‖ * (2 * K + M * (2 * B + 3 * Bx) + N)
  set C₂ := max C₁ 0
  have hsmall : ∀ᶠ R in atTop, 2 * (8 * K₀) ^ 2 * Λ * (C₂ * Real.exp (-(κ * R))) < 1 :=
    ((Real.tendsto_const_mul_exp_neg_mul_atTop C₂ hκ).const_mul _).eventually
      (gt_mem_nhds (by simp only [mul_zero, zero_lt_one]))
  refine ⟨2 * (8 * K₀) * C₂, ?_⟩
  filter_upwards [hC₁, hQ, hsmall] with R hR ⟨Q, hQ, hQn⟩ hRs
  have hΛ : 0 ≤ Λ := by
    have : 0 ≤ 2 * B + 3 * Bx := (norm_nonneg _).trans (hwB 0 0)
    positivity
  obtain ⟨ξ, hξQ, hξn, hξ⟩ := exists_norm_le_ae_floer_of_comp_eq_id_of_contDiff ω hp hpt hJ hJ' hJC
    hJ'K hJ'L hH hG hG'K hG'L (contDiff_preglue hx1 hu hv) (hwB R)
    (δ := C₂ * Real.exp (-(κ * R))) (by positivity)
    ((hR p Fact.out).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))) hQ
    (hRs.trans_le' (by gcongr))
  refine ⟨Q, hQ, hQn, ξ, hξQ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * (C₂ * Real.exp (-(κ * R))) ≤ 2 * (8 * K₀) * (C₂ * Real.exp (-(κ * R))) := by
        gcongr
    _ = _ := by ring

/-- **Glued Floer cylinders are regular.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue`, with `J` of class
`C^ℓ`, `1 ≤ ℓ ≤ ∞`, a complex structure on every fibre (`J_t(y)² = -1`), `H` of class `C^(ℓ+1)`
and `u`, `v` of class `C^ℓ`, the glued maps `w_R + ξ`, for every large `R`, are moreover of class
`C^ℓ` on the plane. -/
theorem exists_eventually_exists_norm_le_contDiff_ae_floer_preglue (ω : SymplecticForm V)
    (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {J : ℝ → V → V →L[ℝ] V}
    {J' : ℝ → V → V →L[ℝ] V →L[ℝ] V} {H : ℝ → V → ℝ} {G' : ℝ × ℝ → V → V →L[ℝ] V} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {B CJ C κ : ℝ} {K L M N : ℝ≥0} (hJ : ContDiff ℝ ℓ (uncurry J))
    (hJp : Periodic J 1) (hJ2 : ∀ t y, J t y * J t y = -1)
    (hJ' : ∀ t y, HasFDerivAt (J t) (J' t y) y)
    (hJC : ∀ t y, ‖J t y‖ ≤ CJ) (hJ'K : ∀ t y, ‖J' t y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (J' t)) (hH : ContDiff ℝ (ℓ + 1) (uncurry H))
    (hHp : Periodic H 1)
    (hG : ∀ z y, HasFDerivAt (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N (G' z))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ ℓ u) (hv : ContDiff ℝ ℓ v) (hup : ∀ s t, u (s, t + 1) = u (s, t))
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQu : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ Q : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p,
      (ω.floerSobolevOperator p (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧ ∃ ξ ∈ Set.range Q, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ContDiff ℝ ℓ (fun z ↦ preglue x u v R z + continuousValue p ξ z) ∧
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) p stripMeasure) z).2.1 +
          J z.2 (preglue x u v R z + continuousValue p ξ z)
            (fderiv ℝ (preglue x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2)
                (preglue x u v R z + continuousValue p ξ z)) = 0 := by
  have hℓ2 : (2 : WithTop ℕ∞) ≤ ℓ + 1 := by
    calc (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr; exact_mod_cast hℓ
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue hp hpt
    (hJ.of_le (by exact_mod_cast hℓ)) hJp hJ' hJC hJ'K hJ'L (hH.of_le hℓ2) hHp hG hG'K
    hG'L hx hxp (hu.of_le (by exact_mod_cast hℓ)) (hv.of_le (by exact_mod_cast hℓ)) hup hvp huB
    hvB hκ hux hdux hvx hdvx huF hvF hQu hQv
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ℓ) (by exact_mod_cast hH) hx).of_le
      (by exact_mod_cast le_self_add)
  refine ⟨C', hC'.mono fun R ⟨Q, hQ, hQn, ξ, hξQ, hξn, hξ⟩ ↦
    ⟨Q, hQ, hQn, ξ, hξQ, hξn, ?_, hξ⟩⟩
  -- Elliptic regularity for the Floer equation, written with the vanishing `ds` term.
  refine ω.contDiff_add_continuousValue_of_ae_floer hp hpt hℓ (J := fun z ↦ J z.2)
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) contDiff_const
    (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ t ↦ hJp t) (fun _ _ ↦ rfl)
    (fun _ t ↦ hHp t) (contDiff_preglue hxℓ hu hv)
    (fun s t ↦ periodic_preglue hxp (fun s t ↦ hup s t) (fun s t ↦ hvp s t) s t) ξ
    (Eventually.of_forall fun z ↦ hJ2 _ _) ?_
  filter_upwards [hξ] with z hz
  simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using hz

end TauCeti.SymplecticForm
