/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Cayley.Section
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Transversality.Cayley.Surjective
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Generic compatible structures make Floer trajectories regular

Let `H` be a one-periodic Hamiltonian on a finite-dimensional complex inner product space `F`, with
`ω = Im ⟪·, ·⟫`, and let `x₀`, `x₁` be nondegenerate one-periodic orbits. This file applies the
Sard–Smale theorem to the universal Floer section over the perturbations of a compatible family
`J_t`: for a residual set of perturbations, all nonstationary trajectories connecting `x₀` to `x₁`
that pass through the region where `J` is perturbed are regular, that is, their linearized operators
are onto.

The section is taken at the exponent `p = 3`, around the interpolation between `x₀` and `x₁`. Every
connecting trajectory is a `W^{1,3}` perturbation of this map, because it converges exponentially
to its ends. Its linearized operator is Fredholm, and is onto on `W^{1,3}` exactly when it is on
`W^{1,2}`, so the conclusion is stated on `W^{1,2}`.

## Main results

* `TauCeti.SymplecticForm.mem_residual_setOf_forall_surjective_floerSobolevOperator`: a residual set
  of perturbations makes the connecting trajectories between two orbits regular.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, Section 5.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2.
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti.CylinderSobolev
open TauCeti.StripSobolev (stripMeasure jet memLp_stripMeasure_of_continuous
  exists_forall_norm_jet_sub_le_exp)
open scoped ENNReal NNReal BoundedContinuousFunction Manifold

namespace TauCeti.SymplecticForm

section Reference

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {L : ℝ≥0}
  {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- Off the region `|s| ≤ 1`, the interpolation between two orbits is a stationary cylinder. -/
private theorem fderiv_loopInterpolation
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (z : ℝ × ℝ) :
    (z.1 < 0 → fderiv ℝ (loopInterpolation x₀ x₁) z = (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (H z.2) (x₀ z.2))) ∧
    (1 < z.1 → fderiv ℝ (loopInterpolation x₀ x₁) z = (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (H z.2) (x₁ z.2))) := by
  have h {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) :
      fderiv ℝ (fun w : ℝ × ℝ ↦ x w.2) z = (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H z.2) (x z.2)) := by
    refine ((hx z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).fderiv.trans ?_
    ext <;> simp
  exact ⟨fun hz ↦ (eventuallyEq_loopInterpolation_of_fst_neg x₀ x₁ hz).fderiv_eq.trans (h hx₀),
    fun hz ↦ (eventuallyEq_loopInterpolation_of_one_lt_fst x₀ x₁ hz).fderiv_eq.trans (h hx₁)⟩

/-- **The reference map.** The interpolation between two one-periodic orbits is a bounded smooth map
whose failure to solve the Floer equation has compact support in `s`. -/
private theorem exists_reference (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t) (hx₀p : Periodic x₀ 1)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hx₁p : Periodic x₁ 1)
    (p : ℝ≥0∞) :
    ∃ w : ℝ × ℝ →ᵇ V, ⇑w = loopInterpolation x₀ x₁ ∧ ContDiff ℝ 2 w ∧
      MemLp (fun z ↦ fderiv ℝ w z (1, 0)) p stripMeasure ∧
      MemLp (fun z ↦ fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H z.2) (w z)) p
        stripMeasure := by
  have hx {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) :
      ContDiff ℝ (1 + 1 : ℕ∞) x := by
    exact_mod_cast ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1)
      (hH.of_le (WithTop.coe_le_coe.2 le_top)) hx
  have hw := contDiff_loopInterpolation (hx hx₀) (hx hx₁)
  -- The map is determined by its values on the unit square, so it is bounded.
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hw.continuous.continuousOn
  have hbd (z : ℝ × ℝ) : ‖loopInterpolation x₀ x₁ z‖ ≤ C := by
    obtain ⟨s, t⟩ := z
    have ht : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hper := Periodic.apply_fract (periodic_loopInterpolation hx₀p hx₁p s) t
    beta_reduce at hper
    rw [← hper]
    rcases le_total s 0 with hs | hs
    · rw [loopInterpolation_of_nonpos _ _ hs, ← loopInterpolation_of_nonpos x₀ x₁ le_rfl]
      exact hC _ ⟨by simp, ht⟩
    rcases le_total s 1 with hs' | hs'
    · exact hC _ ⟨⟨hs, hs'⟩, ht⟩
    · rw [loopInterpolation_of_one_le _ _ hs', ← loopInterpolation_of_one_le x₀ x₁ le_rfl]
      exact hC _ ⟨by simp, ht⟩
  have hw1 : ContDiff ℝ 1 (loopInterpolation x₀ x₁) := hw.of_le (WithTop.coe_le_coe.2 le_self_add)
  have hdw (e : ℝ × ℝ) : Continuous fun z ↦ fderiv ℝ (loopInterpolation x₀ x₁) z e :=
    (hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hX : Continuous fun z : ℝ × ℝ ↦
      ω.hamiltonianVectorField (H z.2) (loopInterpolation x₀ x₁ z) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0)
      (hH.of_le (WithTop.coe_le_coe.2 le_top))).continuous.comp
        (continuous_snd.prodMk hw.continuous)
  have hend (z : ℝ × ℝ) (hz : 1 < |z.1|) :
      fderiv ℝ (loopInterpolation x₀ x₁) z (1, 0) = 0 ∧
        fderiv ℝ (loopInterpolation x₀ x₁) z (0, 1) -
          ω.hamiltonianVectorField (H z.2) (loopInterpolation x₀ x₁ z) = 0 := by
    rcases lt_abs.1 hz with h | h
    · rw [(fderiv_loopInterpolation hx₀ hx₁ z).2 h, loopInterpolation_of_one_le x₀ x₁ h.le z.2]
      simp
    · have h' : z.1 < 0 := by linarith
      rw [(fderiv_loopInterpolation hx₀ hx₁ z).1 h', loopInterpolation_of_nonpos x₀ x₁ h'.le z.2]
      simp
  exact ⟨.ofNormedAddCommGroup _ hw.continuous C hbd, rfl, hw,
    memLp_stripMeasure_of_continuous (hdw _) (fun z hz ↦ (hend z hz).1) p,
    memLp_stripMeasure_of_continuous ((hdw _).sub hX) (fun z hz ↦ (hend z hz).2) p⟩

/-- **Connecting trajectories are `W^{1,p}` perturbations of the reference map**, since they
converge exponentially to their ends. -/
private theorem IsConnectingTrajectory.exists_eq_add_continuousValue {C : Set V}
    (h : ω.IsConnectingTrajectory H J C x₀ x₁ u) (hH : ContDiff ℝ 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJt : ∀ t x, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {w : ℝ × ℝ →ᵇ V} (hw : ⇑w = loopInterpolation x₀ x₁) (hw2 : ContDiff ℝ 2 w)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ x : CylinderSobolev.W1p V p, ∀ z, u z = w z + continuousValue p x z := by
  obtain ⟨r, hr⟩ := h.exists_closedBall
  obtain ⟨κ, hκ, B, R, hdu⟩ := hr.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH hHper hJ hJper
    (isCompact_closedBall 0 r) (fun t x _ ↦ hJt t x) hL hx₀ hnd₀ hx₁ hnd₁
  -- The reference map is stationary for `|s| ≥ 2`.
  have hdw (s : ℝ) : ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -2 → ‖w (s, t) - x₀ t‖ + ‖fderiv ℝ w (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x₀ t))‖ ≤ 0 * Real.exp (-(κ * |s|))) ∧
      (2 ≤ s → ‖w (s, t) - x₁ t‖ + ‖fderiv ℝ w (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x₁ t))‖ ≤ 0 * Real.exp (-(κ * |s|))) := fun t _ ↦ by
    have hd := fderiv_loopInterpolation hx₀ hx₁ (s, t)
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [hw, hd.1 (show s < 0 by linarith), loopInterpolation_of_nonpos _ _ (by linarith)]
      simp
    · rw [hw, hd.2 (show 1 < s by linarith), loopInterpolation_of_one_le _ _ (by linarith)]
      simp
  obtain ⟨B', hB'⟩ := exists_forall_norm_jet_sub_le_exp (hw2.of_le one_le_two) (h.contDiff_nat 1)
    hdw hdu
  have hper (s t : ℝ) : w (s, t + 1) = w (s, t) := by
    rw [hw]
    exact periodic_loopInterpolation h.left_periodic h.right_periodic s t
  have hper' (s t : ℝ) : (u - w) (s, t + 1) = (u - w) (s, t) :=
    congrArg₂ (· - ·) (h.periodic s t) (hper s t)
  rw [min_self] at hB'
  obtain ⟨hj, hmem, -⟩ := exists_mem_W1p_norm_le hpt ((h.contDiff_nat 2).sub hw2) hper'
    ((memLp_exp_neg_mul_abs hκ p (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').const_mul B') hB'
  refine ⟨⟨_, hmem⟩, fun z ↦ ?_⟩
  rw [coe_continuousValue_eq_of_ae_eq_jet hp hpt ((h.contDiff_nat 2).sub hw2).continuous hper'
    ⟨_, hmem⟩ hj.coeFn_toLp]
  simp

end Reference

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

variable {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F} {L : ℝ≥0}
  {x₀ x₁ : ℝ → F} {K : Compacts (ℝ × F)}

/-- The linearized operator of a connecting trajectory between nondegenerate orbits has essentially
bounded coefficients and is Fredholm on `W^{1,p}`, `2 ≤ p < ∞`. -/
private theorem IsConnectingTrajectory.memLp_and_isFredholm {C : Set F} {u : ℝ × ℝ → F}
    (h : ω.IsConnectingTrajectory H J C x₀ x₁ u) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    MemLp (ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u) ∞ stripMeasure ∧
      (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm := by
  obtain ⟨r, hb⟩ := h.exists_closedBall
  obtain ⟨hδ₀, hδ₁⟩ := hb.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper
    (isCompact_closedBall 0 r) (fun t x _ ↦ (hJc t x).tames) hL hx₀ hnd₀ hx₁ hnd₁
  have hcyl := Floer.isCylindricalNearEnds_comp_snd (hJ.of_le one_le_two) (hH.of_le (by norm_num))
    (R := 0) u
  exact ⟨ω.memLp_floerJetCoeff (hH.of_le (by norm_num)) (hJ.of_le one_le_two) (h.contDiff_nat 1)
      h.tendstoUniformly_atBot.tendstoUniformlyOn h.tendstoUniformly_atTop.tendstoUniformlyOn
      hδ₀ hδ₁,
    ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω hcyl
      (hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)) (fun _ ↦ hJper)
      (fun _ _ ↦ hJc _ _) (h.contDiff_nat 2) h.periodic hL hH hHper hx₀ h.left_periodic hnd₀
      h.tendstoUniformly_atBot.tendstoUniformlyOn hδ₀ hL hH hHper hx₁ h.right_periodic hnd₁
      h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₁ hp hpt⟩

/-- **Generic perturbations of the complex structure make connecting trajectories regular.** Let
`ω = Im ⟪·, ·⟫`, let `H` be a smooth one-periodic Hamiltonian with globally Lipschitz suspended
vector field, `J` a smooth family of structures compatible with `ω`, and `K` a compact subset of
`(0, 1) × F`. For the perturbations `b` in a subset `𝒱` of the separable Banach carrier, let `J'_b`
be a smooth one-periodic family of compatible structures with `(1 + C) J'_b = (1 - C) J`, where `C`
is the Cayley coordinate of `b` and `1 + C` is invertible.

Let `x₀` and `x₁` be nondegenerate one-periodic orbits of `H`. Then for all `b` in a residual subset
of the carrier, if `b ∈ 𝒱` then every nonstationary connecting trajectory of `(H, J'_b)` from `x₀`
to `x₁`, whose graph `(t, u(s, t))` meets the interior of `K`, is regular: its linearized operator
maps `W^{1,2}` onto `L²`. -/
theorem mem_residual_setOf_forall_surjective_floerSobolevOperator
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ t y, ω.Compatible (J t y)) (hK₀ : (K : Set (ℝ × F)) ⊆ Ioo 0 1 ×ˢ univ)
    {𝒱 : Set (ω.CayleyCarrier K)} {J' : ω.CayleyCarrier K → ℝ → F → AlmostComplexStructure F}
    (hJ' : ∀ b ∈ 𝒱, ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × F ↦
      (J' b q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJ'per : ∀ b ∈ 𝒱, Periodic (J' b) 1) (hJ'c : ∀ b ∈ 𝒱, ∀ t y, ω.Compatible (J' b t y))
    (hunit : ∀ b ∈ 𝒱, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsUnit (1 + cayleyCoordinate J b (t, y)))
    (hrel : ∀ b ∈ 𝒱, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (1 + cayleyCoordinate J b (t, y)) *
      (J' b t y).toLinearMap.toContinuousLinearMap = (1 - cayleyCoordinate J b (t, y)) *
        (J t y).toLinearMap.toContinuousLinearMap)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t) (hx₀p : Periodic x₀ 1)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hx₁p : Periodic x₁ 1)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    {b | b ∈ 𝒱 → ∀ (C : Set F) (u : ℝ × ℝ → F), ω.IsConnectingTrajectory H (J' b) C x₀ x₁ u →
      (∃ s t, u (s, t) ≠ u (0, t)) → (∃ z, (z.2, u z) ∈ interior (K : Set (ℝ × F))) →
        Surjective (ω.floerSobolevOperator 2
          (fun w y ↦ (J' b w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) u)} ∈ residual (ω.CayleyCarrier K) := by
  -- Work at the exponent `p = 3`, where `W^{1,p}` consists of continuous maps.
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have : Fact ((3 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have h23 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3t : (3 : ℝ≥0∞) ≠ ∞ := by norm_num
  have : SecondCountableTopology (ω.CayleyCarrier K) :=
    UniformSpace.secondCountable_of_separable _
  have hH3 : ContDiff ℝ 3 (uncurry H) := hH.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨w, hw, hw2, hS, hT⟩ := exists_reference hH hx₀ hx₀p hx₁ hx₁p 3
  have hw1 : ContDiff ℝ 1 w := hw2.of_le one_le_two
  set Ψ := cayleyFloerSection (K := K) J H w (hS.toLp _) (hT.toLp _)
  -- Apply Sard–Smale where the universal section is a submersion with Fredholm restriction.
  refine Filter.mem_of_superset (mem_residual_setOf_isRegularParameterOn (f := Ψ) (c := 0)
    (U := {r | Surjective (fderiv ℝ Ψ r) ∧ ((fderiv ℝ Ψ r).comp (.inl ℝ _ _)).IsFredholm})
    (n := (⊤ : ℕ∞)) (fun _ _ _ ↦ (contDiff_cayleyFloerSection hJ hH w _ _).contDiffAt)
    (fun _ hr _ ↦ hr.2) (fun _ hr _ ↦ hr.1) fun _ _ _ ↦ by exact_mod_cast le_top)
    fun b hb hbV C u hu hns hKu ↦ ?_
  have hJ'2 : ContDiff ℝ 2 fun q : ℝ × F ↦ (J' b q.1 q.2).toLinearMap.toContinuousLinearMap :=
    (hJ' b hbV).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨x, hx⟩ := hu.exists_eq_add_continuousValue hH3 hHper hJ'2 (hJ'per b hbV)
    (fun t y ↦ (hJ'c b hbV t y).tames) hL hx₀ hnd₀ hx₁ hnd₁ hw hw2 h23 h3t
  obtain ⟨hM, hD⟩ := hu.memLp_and_isFredholm hω hH3 hHper hJ'2 (hJ'per b hbV) (hJ'c b hbV) hL hx₀
    hnd₀ hx₁ hnd₁ h23.le h3t
  obtain ⟨M, hMi, -, hinl⟩ := exists_isInvertible_fderiv_cayleyFloerSection_comp_inl_eq hJ hH hK₀
    (hunit b hbV) (hu.contDiff_nat 2) (hJ' b hbV) hu.floerOperator_eq_zero h23 h3t hw1
    hS.coeFn_toLp hT.coeFn_toLp hx (hrel b hbV) hM
  have hreg := isRegularParameterOn_iff.1 hb x ⟨surjective_fderiv_cayleyFloerSection hJ hJc hH hK₀
      (hunit b hbV) (hu.contDiff_nat 2) (hJ' b hbV) (fun t y ↦ (hJ'c b hbV t y).tames)
      hu.floerOperator_eq_zero (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt)
      (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) hu.tendstoUniformly_atBot
      hu.tendstoUniformly_atTop (hu.exists_fderiv_apply_one_zero_ne_zero hns) hKu h23 h3t hw1
      hS.coeFn_toLp hT.coeFn_toLp hx (hrel b hbV) hM hD, hinl ▸ hMi.isFredholm.comp hD⟩
    (cayleyFloerSection_eq_zero_of_floerOperator_eq_zero hJ hH h23 h3t hw1 hS.coeFn_toLp
      hT.coeFn_toLp (hu.contDiff_nat 1) hx (hrel b hbV) hu.floerOperator_eq_zero)
  -- Regularity at `p = 3` is regularity at `2`.
  rw [hinl] at hreg
  refine (hu.surjective_floerSobolevOperator_iff hω hH3 hHper hJ'2 (hJ'per b hbV) (hJ'c b hbV) hL
    hx₀ hnd₀ hx₁ hnd₁ h23.le h3t le_rfl ENNReal.ofNat_ne_top).1 fun g ↦ ?_
  obtain ⟨η, hη⟩ := hreg (M g)
  exact ⟨η, hMi.bijective.injective hη⟩

end TauCeti.SymplecticForm
