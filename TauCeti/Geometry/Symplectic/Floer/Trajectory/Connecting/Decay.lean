/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Exponential decay of connecting trajectories

A connecting trajectory `u` of the Floer equation in a compact set `K` converges exponentially,
together with its derivative, to its ends `x₀` and `x₁` when these are nondegenerate one-periodic
orbits
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp`).
Throughout, `ω` is assumed to tame `J` on the compact set `K`, and the suspended Hamiltonian vector
field to be globally Lipschitz, so that the time-one flow, whose fixed points the ends are, is
defined. The decay is the uniform estimate for
Floer cylinders with thin necks and ends
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`)
applied to `u` alone, with an empty neck: near an end the loops of `u` are close to the orbit, and
the energy of a window is a difference of actions, which is small.

The file records the consequences that put a connecting trajectory in the scope of the Sobolev
theory of the linearized operator:

* the infinitesimal translation `∂_s u` decays exponentially and lies in every `Lᵖ`, `p ≠ 0`, of the
  strip `ℝ × [0, 1]`
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.memLp_fderiv_apply_one_zero`), and it does not
  vanish almost everywhere unless `u` is stationary
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.not_fderiv_apply_one_zero_ae_eq_zero`);
* the difference of two connecting trajectories with the same ends decays exponentially with its
  first derivatives
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_norm_jet_sub_le_exp`);
* the slice defect of `u` tends uniformly to zero at both ends
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.tendstoUniformlyOn_sliceDefect`), which is the
  asymptotic condition in the Fredholm theory of the linearized operator.

For a broken trajectory, a connecting trajectory `u` from `x₀` to `x` followed by one `v` from `x`
to `x₁`, the two decay estimates hold at a common rate and with a common constant
(`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp`), as the
estimates for the pre-glued maps assume.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Proposition 1.21 and Section 2.7, on exponential decay.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Section 8.9.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open StripSobolev (jet stripMeasure)

namespace IsConnectingTrajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {u v : ℝ × ℝ → V}

/-- On a window `[a, b] ⊆ S` of heights `s` at which the loops of a connecting trajectory are
`δ`-close to a loop `x` and have action within `δ / 2` of `c`, the trajectory is `δ`-close to `x`
and has energy at most `δ`: the energy of the window is the difference of the actions of its two
sides, and it vanishes when the window is empty. -/
private theorem forall_norm_sub_le_and_integral_floerEnergyDensity_le
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hH : ContDiff ℝ 1 (uncurry H)) {x : ℝ → V}
    {c δ : ℝ} (hδ : 0 ≤ δ) {S : Set ℝ}
    (hS : ∀ s ∈ S, (∀ t, dist (x t) (u (s, t)) < δ) ∧
      dist (ω.hamiltonianAction H (fun t ↦ u (s, t))) c ≤ δ / 2)
    {a b : ℝ} (hab : Icc a b ⊆ S) :
    (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) u z ≤ δ := by
  refine ⟨fun z hz ↦ by simpa [dist_eq_norm'] using ((hS z.1 (hab hz.1)).1 z.2).le, ?_⟩
  rcases le_or_gt a b with hab' | hab'
  · rw [ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub hH isOpen_univ
      (h.contDiff_nat 2).contDiffOn hab' (subset_univ _) (fun s _ ↦ by simpa using h.periodic s 0)]
    have ha := Real.dist_eq _ _ ▸ (hS a (hab (left_mem_Icc.2 hab'))).2
    have hb := Real.dist_eq _ _ ▸ (hS b (hab (right_mem_Icc.2 hab'))).2
    linarith [abs_le.1 ha, abs_le.1 hb]
  · rw [Icc_eq_empty hab'.not_ge, empty_prod, Measure.restrict_empty, integral_zero_measure]
    exact hδ

/-- **Connecting trajectories converge exponentially at both ends.** Let `u` be a connecting
trajectory in the compact set `K`, on which `ω` tames `J`, between the nondegenerate one-periodic
orbits `x₀` and `x₁`, for a Hamiltonian whose suspended vector field is globally Lipschitz. There
are `κ > 0`, `C` and `R` such that, for `t ∈ [0, 1]`, the sum of the distances of `u(s, t)` and
`du(s, t)` to the value and the derivative of the stationary cylinder at `x₀` is at most
`C e^{-κ |s|}` for `s ≤ -R`, and likewise at `x₁` for `s ≥ R`. -/
theorem exists_pos_norm_sub_add_norm_fderiv_sub_le_exp
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C R, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -R → ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₀ t))‖ ≤
          C * Real.exp (-(κ * |s|))) ∧
      (R ≤ s → ‖u (s, t) - x₁ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₁ t))‖ ≤
          C * Real.exp (-(κ * |s|))) := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hH1 : ContDiff ℝ 1 (uncurry H) := hH.of_le (by norm_num)
  -- `u` is the constant family over `Unit`, broken at `x₀` with gluing parameter `0`: the neck
  -- `[1, -1]` is empty, and the windows of the ends are thin by the convergence of the loops and
  -- of their actions.
  obtain ⟨C, κ, hκ, ρ, hρ, -, hm, hp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck (l := pure ())
      (w := fun _ ↦ u) (R := fun _ ↦ 0) hH hHper isOpen_univ hJ.contDiffOn hJper hK
      (subset_univ _) hJt hx₀ (by simpa using h.left_periodic 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hx₀ hnd₀)
      hx₀ (by simpa using h.left_periodic 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hx₀ hnd₀)
      hx₁ (by simpa using h.right_periodic 0)
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hx₁ hnd₁)
      (fun _ ↦ h.contDiff_nat 3) (fun _ s ↦ h.periodic s) (fun _ s t ↦ h.mem (s, t))
      (fun _ z _ ↦ h.isComplexLinearMap z)
      (fun δ hδ ↦ ⟨1, .of_forall fun _ ↦ forall_norm_sub_le_and_integral_floerEnergyDensity_le h
        hH1 hδ.le (S := ∅) (c := 0) (fun _ hs ↦ hs.elim)
        (fun s hs ↦ absurd (hs.1.trans hs.2) (by norm_num))⟩)
      (fun δ hδ ↦ by
        obtain ⟨T, hT⟩ := eventually_atBot.1
          ((Metric.tendstoUniformly_iff.1 h.tendstoUniformly_atBot δ hδ).and
            ((h.tendsto_hamiltonianAction_atBot hH2 hHper hJ hK hJt hx₀).eventually
              (Metric.closedBall_mem_nhds _ (half_pos hδ))))
        exact ⟨-T, .of_forall fun _ a ↦ forall_norm_sub_le_and_integral_floerEnergyDensity_le h
          hH1 hδ.le (S := Iic T) hT fun s hs ↦ by simpa using hs.2⟩)
      (fun δ hδ ↦ by
        obtain ⟨T, hT⟩ := eventually_atTop.1
          ((Metric.tendstoUniformly_iff.1 h.tendstoUniformly_atTop δ hδ).and
            ((h.tendsto_hamiltonianAction_atTop hH2 hHper hJ hK hJt hx₁).eventually
              (Metric.closedBall_mem_nhds _ (half_pos hδ))))
        exact ⟨T, .of_forall fun _ b ↦ forall_norm_sub_le_and_integral_floerEnergyDensity_le h
          hH1 hδ.le (S := Ici T) hT fun s hs ↦ by simpa using hs.1⟩)
  refine ⟨κ, hκ, C, ρ, fun s t ht ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · refine (eventually_pure.1 hm s (by simpa using hs) t ht).trans_eq ?_
    rw [abs_of_nonpos (by linarith [hρ]), add_zero, mul_neg, neg_neg]
  · refine (eventually_pure.1 hp s (by simpa using hs) t ht).trans_eq ?_
    rw [abs_of_nonneg (by linarith [hρ]), sub_zero]

/-- **The derivative `∂_s u` of a connecting trajectory decays exponentially**: for a connecting
trajectory between nondegenerate one-periodic orbits, in a compact set `K` on which `ω` tames `J`,
it is at most `C e^{-κ |s|}` on the strip `ℝ × [0, 1]`, for some `κ > 0`. -/
theorem exists_pos_norm_fderiv_apply_one_zero_le_exp
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) (1, 0)‖ ≤ C * Real.exp (-(κ * |s|)) := by
  obtain ⟨κ, hκ, C, R, hdec⟩ := h.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH hHper
    hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  -- The derivative of a stationary cylinder vanishes on `(1, 0)`.
  have hle (A : ℝ × ℝ →L[ℝ] V) (w : V) :
      ‖A (1, 0)‖ ≤ ‖A - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w‖ := by
    simpa using (A - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w).unit_le_opNorm (1, 0) (by simp)
  refine ⟨κ, hκ, StripSobolev.exists_forall_le_mul_exp_of_le_abs (R := R) (C := C)
    (((h.contDiff_nat 1).continuous_fderiv (by simp)).clm_apply continuous_const).norm
    fun s hs t ht ↦ ?_⟩
  rcases le_abs'.1 hs with hs | hs
  · exact ((hle _ _).trans (le_add_of_nonneg_left (norm_nonneg _))).trans ((hdec s t ht).1 hs)
  · exact ((hle _ _).trans (le_add_of_nonneg_left (norm_nonneg _))).trans ((hdec s t ht).2 hs)

/-- The infinitesimal translation `∂_s u` of a connecting trajectory between nondegenerate
one-periodic orbits, in a compact set `K` on which `ω` tames `J`, lies in every `Lᵖ`, `p ≠ 0`, of
the strip `ℝ × [0, 1]`. -/
theorem memLp_fderiv_apply_one_zero (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {p : ℝ≥0∞} (hp : p ≠ 0) : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) p stripMeasure := by
  obtain ⟨κ, hκ, C, hC⟩ := h.exists_pos_norm_fderiv_apply_one_zero_le_exp hH hHper hJ hJper
    hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  refine ((StripSobolev.memLp_exp_neg_mul_abs_fst hκ p hp).const_mul C).of_le
    (((h.contDiff_nat 1).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact (hC z.1 z.2 hz.2).trans (le_abs_self _)

/-- **The jet of the difference of two connecting trajectories with the same ends decays
exponentially**: when the ends are nondegenerate one-periodic orbits and `ω` tames `J` on the
compact set `K`, the value and both partial derivatives of `v - u` are at most `C e^{-κ |s|}` on the
strip `ℝ × [0, 1]`, for some `κ > 0`. -/
theorem exists_pos_norm_jet_sub_le_exp
    (hu : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hv : ω.IsConnectingTrajectory H J K x₀ x₁ v)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖jet (v - u) (s, t)‖ ≤ C * Real.exp (-(κ * |s|)) := by
  obtain ⟨κ₁, hκ₁, C₁, R₁, hdu⟩ := hu.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH
    hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  obtain ⟨κ₂, hκ₂, C₂, R₂, hdv⟩ := hv.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH
    hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  have hu1 := hu.contDiff_nat 1
  have hv1 := hv.contDiff_nat 1
  set κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  -- The jet of `v - u` is bounded by the distances of `u` and `v` to a common stationary cylinder,
  -- so it decays at the slower of the two rates wherever both distances do.
  have hend {z : ℝ × ℝ} {y : V} {Λ : ℝ × ℝ →L[ℝ] V}
      (h₂ : ‖v z - y‖ + ‖fderiv ℝ v z - Λ‖ ≤ C₂ * Real.exp (-(κ₂ * |z.1|)))
      (h₁ : ‖u z - y‖ + ‖fderiv ℝ u z - Λ‖ ≤ C₁ * Real.exp (-(κ₁ * |z.1|))) :
      ‖jet (v - u) z‖ ≤ |C₂| * Real.exp (-(κ * |z.1|)) + |C₁| * Real.exp (-(κ * |z.1|)) :=
    (StripSobolev.norm_jet_sub_le_add (hv1.differentiable (by simp) z)
      (hu1.differentiable (by simp) z) y Λ).trans (add_le_add
      (h₂.trans (mul_exp_neg_mul_le_mul_exp_neg_mul (le_abs_self _) (abs_nonneg _)
        (min_le_right _ _) (abs_nonneg _)))
      (h₁.trans (mul_exp_neg_mul_le_mul_exp_neg_mul (le_abs_self _) (abs_nonneg _)
        (min_le_left _ _) (abs_nonneg _))))
  refine ⟨κ, hκ, StripSobolev.exists_forall_le_mul_exp_of_le_abs (R := max R₁ R₂) (C := |C₂| + |C₁|)
    (StripSobolev.continuous_jet (hv1.sub hu1)).norm fun s hs t ht ↦ ?_⟩
  rw [add_mul]
  rcases le_abs'.1 hs with hs | hs
  · exact hend ((hdv s t ht).1 (by linarith [le_max_right R₁ R₂]))
      ((hdu s t ht).1 (by linarith [le_max_left R₁ R₂]))
  · exact hend ((hdv s t ht).2 ((le_max_right _ _).trans hs))
      ((hdu s t ht).2 ((le_max_left _ _).trans hs))

/-- The infinitesimal translation `∂_s u` of a nonstationary connecting trajectory does not vanish
almost everywhere on the strip `ℝ × [0, 1]`. -/
theorem not_fderiv_apply_one_zero_ae_eq_zero (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    ¬(fun z ↦ fderiv ℝ u z (1, 0)) =ᵐ[stripMeasure] 0 :=
  CylinderSobolev.not_fderiv_apply_ae_eq_zero (h.contDiff_nat 1) (fun s t ↦ h.periodic s t)
    (h.exists_fderiv_apply_one_zero_ne_zero hns)

/-- **The slice defect of a connecting trajectory tends uniformly to zero at both ends.** The slice
defect `∂_t u - X_{H_t}(u)` measures the failure of the loop `u(s, ·)` to be an orbit; for a
connecting trajectory between nondegenerate one-periodic orbits, in a compact set `K` on which `ω`
tames `J`, it tends to zero as `s → ±∞`, uniformly in `t ∈ [0, 1]`. -/
theorem tendstoUniformlyOn_sliceDefect (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0
        atBot (Icc 0 1) ∧
      TendstoUniformlyOn
        (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
          (Icc 0 1) := by
  obtain ⟨κ, hκ, C, hC⟩ := h.exists_pos_norm_fderiv_apply_one_zero_le_exp hH hHper hJ hJper
    hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  have hzero {l : Filter ℝ} (hl : Tendsto (fun s : ℝ ↦ |s|) l atTop) :
      TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t) stdComplexLineReal) 0 l (Icc 0 1) :=
    tendstoUniformlyOn_of_dist_le ((Real.tendsto_const_mul_exp_neg_mul_atTop C hκ).comp hl)
      (.of_forall fun s t ht ↦ by simpa [stdComplexLineReal_eq] using hC s t ht)
  exact ⟨ω.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero hJ.continuous isCompact_Icc
      (HasDerivAt.continuousOn fun t _ ↦ hx₀ t) h.tendstoUniformly_atBot.tendstoUniformlyOn
      (.of_forall fun s t _ ↦ h.floerOperator_eq_zero (s, t)) (hzero tendsto_abs_atBot_atTop),
    ω.tendstoUniformlyOn_sliceDefect_of_floerOperator_eq_zero hJ.continuous isCompact_Icc
      (HasDerivAt.continuousOn fun t _ ↦ hx₁ t) h.tendstoUniformly_atTop.tendstoUniformlyOn
      (.of_forall fun s t _ ↦ h.floerOperator_eq_zero (s, t)) (hzero tendsto_abs_atTop_atTop)⟩

end IsConnectingTrajectory

/-- **The exponential decay of a broken trajectory.** Let `u` and `v` be connecting trajectories
from `x₀` to `x` and from `x` to `x₁` between nondegenerate orbits, in a compact set `K` on which
`ω` tames `J`. Then `u` and `v` converge to their ends exponentially in `C¹`, at a common rate `κ`
and with a common constant. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
    {K : Set V} {L : ℝ≥0} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V}
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x₀ t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₀ t))‖ ≤
          C * Real.exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x₁ t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₁ t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  obtain ⟨κ₁, hκ₁, C₁, R₁, h₁⟩ := hu.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH hHper hJ
    hJper hK hJt hL hx₀ hnd₀ hx hnd
  obtain ⟨κ₂, hκ₂, C₂, R₂, h₂⟩ := hv.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH hHper hJ
    hJper hK hJt hL hx hnd hx₁ hnd₁
  -- Weaken both estimates to the smaller rate and the larger constant.
  have hle {κ' C' : ℝ} (hκ' : min κ₁ κ₂ ≤ κ') (hC' : C' ≤ max |C₁| |C₂|) (s : ℝ) :
      C' * Real.exp (-(κ' * |s|)) ≤ max |C₁| |C₂| * Real.exp (-(min κ₁ κ₂ * |s|)) := by
    gcongr
  have hC₁ : C₁ ≤ max |C₁| |C₂| := (le_abs_self _).trans (le_max_left _ _)
  have hC₂ : C₂ ≤ max |C₁| |C₂| := (le_abs_self _).trans (le_max_right _ _)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-R₁), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using
      ((h₁ s t ht).1 hs).trans (hle (min_le_left _ _) hC₁ s)
  · filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using
      ((h₁ s t ht).2 hs).trans (hle (min_le_left _ _) hC₁ s)
  · filter_upwards [eventually_le_atBot (-R₂), eventually_le_atBot 0] with s hs hs0 t ht
    simpa [abs_of_nonpos hs0] using
      ((h₂ s t ht).1 hs).trans (hle (min_le_right _ _) hC₂ s)
  · filter_upwards [eventually_ge_atTop R₂, eventually_ge_atTop 0] with s hs hs0 t ht
    simpa [abs_of_nonneg hs0] using
      ((h₂ s t ht).2 hs).trans (hle (min_le_right _ _) hC₂ s)

end TauCeti.SymplecticForm
