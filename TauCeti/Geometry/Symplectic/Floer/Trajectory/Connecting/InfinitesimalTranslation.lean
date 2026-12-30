/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Isolation
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.ContDiff.Translation
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev

/-!
# The infinitesimal translation of a connecting trajectory in `W^{1,q}`

Let `u` be a connecting trajectory of the Floer equation between nondegenerate one-periodic orbits
of a Hamiltonian in a symplectic vector space `(V, ω)`. Differentiating the translates
`u(s + h, t)` shows that `∂_s u` solves the linearized equation `D_u (∂_s u) = 0`. This file shows
that `∂_s u` lies in the Sobolev space `W^{1,q}(ℝ × S¹, V)`, for `2 < q < ∞`, when the linearized
operator `D_u : W^{1,q} → L^q` has closed range and a finite-dimensional kernel, for instance
when it is onto with a finite-dimensional kernel
(`TauCeti.SymplecticForm.IsConnectingTrajectory.memLp_jet_fderiv_apply_one_zero`). This is the
integrability of the kernel element `∂_s u` that the gluing theorem asks of the two trajectories. So
`∂_s u` represents an element of the kernel of `D_u` (`TauCeti.SymplecticForm.`
`IsConnectingTrajectory.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv`).

The proof is by difference quotients. The differences `ξ_h = u(· + h, ·) - u` lie in `W^{1,q}`,
and `‖D_u ξ_h‖ ≤ A ε_h ‖ξ_h‖`, where `ε_h = sup ‖ξ_h‖ ≤ C |h|`, since `u` and its translate solve
the same equation. An operator with closed range and a finite-dimensional kernel satisfies
`‖ξ‖ ≤ C (‖D_u ξ‖ + sup ‖ξ‖)`, so `‖ξ_h‖ ≤ C' |h|` for small `h`
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_forall_exists_ae_eq_jet_and_norm_le`).
The quotients `ξ_h / h` are therefore bounded in `W^{1,q}`, and their jets converge pointwise to the
jet of `∂_s u`, which lies in `L^q` by Fatou's lemma.

The coefficients of the linearized operator along a connecting trajectory are bounded on the whole
plane (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_forall_norm_floerJetCoeff_le`), as the
gluing theorem also asks, so they are essentially bounded on the cylinder
(`TauCeti.SymplecticForm.IsConnectingTrajectory.memLp_floerJetCoeff`).

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math.
  **41** (1988), 775–813.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti

open StripSobolev (jet stripMeasure contDiff_jet continuous_jet)

open CylinderSobolev

namespace SymplecticForm.IsConnectingTrajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The differences of translates are Lipschitz in `W^{1,q}`.** In the situation of
`TauCeti.SymplecticForm.IsConnectingTrajectory.memLp_jet_fderiv_apply_one_zero`, the `L^q` norm on
the strip of the jet of `u(· + h, ·) - u` is at most a multiple of `|h|`, for small `h`. -/
private theorem exists_eventually_eLpNorm_jet_comp_add_sub_le (hq : 2 < q) (hqt : q ≠ ∞)
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hcl : IsClosed ((ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      u).range : Set (Lp V q stripMeasure)))
    [FiniteDimensional ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      u).ker] :
    ∃ C : ℝ≥0, ∀ᶠ a in 𝓝 (0 : ℝ),
      eLpNorm (jet fun z ↦ u (z + (a, 0)) - u z) q stripMeasure ≤ C * ‖a‖ₑ := by
  obtain ⟨δ, hδ, C, hC, hnear⟩ := h.exists_pos_forall_exists_ae_eq_jet_and_norm_le hq hqt hH hHper
    hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁ hcl
  obtain ⟨M, hM⟩ := h.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsmall : Tendsto (fun a : ℝ ↦ M * |a|) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.const_mul M
  refine ⟨(C * M).toNNReal, (hsmall.eventually_le_const hδ).mono fun a ha ↦ ?_⟩
  -- The difference is uniformly of size `M |a|`, so it is of this size in `W^{1,q}`.
  obtain ⟨x, hxj, hx⟩ := hnear _ (h.comp_add_right a) (M * |a|) ha fun z ↦ by
    have := ((h.contDiff_nat 1).differentiable one_ne_zero).norm_comp_add_sub_le hM (g := u)
      (η := 0) (by simp) (a, 0) z
    simpa using this
  have hxn : ‖x‖ₑ = eLpNorm (jet fun z ↦ u (z + (a, 0)) - u z) q stripMeasure :=
    (Lp.eNorm_def _).trans (eLpNorm_congr_ae hxj)
  rw [← hxn, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal (hx.trans_eq (mul_assoc _ _ _).symm)).trans_eq
    (ENNReal.ofReal_mul (by positivity))

/-- **The infinitesimal translation of a connecting trajectory lies in `W^{1,q}`.** Let `u` be a
connecting trajectory in the compact set `K` between nondegenerate one-periodic orbits, for a
Hamiltonian whose suspended vector field is globally Lipschitz and structures `J` tamed by `ω` on
`K`. If, for some `2 < q < ∞`, the linearized operator `D_u : W^{1,q} → L^q` has closed range and
a finite-dimensional kernel, for instance if it is onto with a finite-dimensional kernel, then
the jet `(∂_s u, ∂_s ∂_s u, ∂_t ∂_s u)` lies in `L^q` on the strip `ℝ × [0, 1]`. -/
theorem memLp_jet_fderiv_apply_one_zero (hq : 2 < q) (hqt : q ≠ ∞)
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hcl : IsClosed ((ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      u).range : Set (Lp V q stripMeasure)))
    [FiniteDimensional ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      u).ker] :
    MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure := by
  obtain ⟨C, hC⟩ := exists_eventually_eLpNorm_jet_comp_add_sub_le hq hqt h hH hHper hJ hJper hK hJt
    hL hx₀ hnd₀ hx₁ hnd₁ hcl
  have hu2 := h.contDiff_nat 2
  have hju : Differentiable ℝ (jet u) := (contDiff_jet (n := 1) hu2).differentiable one_ne_zero
  have hj' : Continuous (jet fun z ↦ fderiv ℝ u z (1, 0)) :=
    continuous_jet ((hu2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
  -- The jets of the difference quotients converge to the jet of `∂_s u` at every point.
  have hquot (z : ℝ × ℝ) : Tendsto (fun a : ℝ ↦ a⁻¹ • jet (fun z ↦ u (z + (a, 0)) - u z) z)
      (𝓝[≠] 0) (𝓝 (jet (fun z ↦ fderiv ℝ u z (1, 0)) z)) := by
    rw [← StripSobolev.fderiv_jet_apply hu2.contDiffAt]
    refine ((hju z).hasFDerivAt.hasLineDerivAt ((1, 0) : ℝ × ℝ)).tendsto_slope_zero.congr
      fun a ↦ ?_
    have hsub := congrFun (StripSobolev.jet_sub
      (((h.comp_add_right a).contDiff_nat 1).differentiable one_ne_zero)
      ((h.contDiff_nat 1).differentiable one_ne_zero)) z
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    rw [← StripSobolev.jet_comp_add]
    exact congrArg (a⁻¹ • ·) hsub.symm
  obtain ⟨a, ha⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_two.trans hq).ne').2 ?_
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q)
    (f := fun n ↦ (a n)⁻¹ • jet (fun z ↦ u (z + (a n, 0)) - u z)) (fun n ↦ ?_) _
    hj'.aestronglyMeasurable (ae_of_all _ fun z ↦ (hquot z).comp ha)).trans_lt ?_
  · exact ((StripSobolev.continuous_jet (((h.comp_add_right (a n)).contDiff_nat 1).sub
      (h.contDiff_nat 1))).const_smul _).aestronglyMeasurable
  · refine lt_of_le_of_lt (liminf_le_of_frequently_le' (x := (C : ℝ≥0∞)) ?_) ENNReal.coe_lt_top
    refine Eventually.frequently ?_
    filter_upwards [ha.eventually (hC.filter_mono nhdsWithin_le_nhds),
      ha.eventually self_mem_nhdsWithin] with n hn hn0
    rw [eLpNorm_const_smul]
    calc _ ≤ ‖(a n)⁻¹‖ₑ * (C * ‖a n‖ₑ) := by gcongr
      _ = C := by
        rw [eNorm_inv hn0, mul_comm (C : ℝ≥0∞), ← mul_assoc,
          ENNReal.inv_mul_cancel (by simpa using hn0) eNorm_ne_top, one_mul]

/-- **The infinitesimal translation of a connecting trajectory lies in the kernel of `D_u`.** Under
the hypotheses of
`TauCeti.SymplecticForm.IsConnectingTrajectory.memLp_jet_fderiv_apply_one_zero`, the kernel of the
linearized operator `D_u : W^{1,q} → L^q` has an element whose continuous representative is
`∂_s u`. -/
theorem exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv (hq : 2 < q) (hqt : q ≠ ∞)
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hcl : IsClosed ((ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      u).range : Set (Lp V q stripMeasure)))
    [FiniteDimensional ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      u).ker] :
    ∃ ξ ∈ (ω.floerSobolevOperator q (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker,
      ⇑(continuousValue q ξ) = fun z ↦ fderiv ℝ u z (1, 0) := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hJ1 := hJ.of_le one_le_two
  obtain ⟨hδ₀, hδ₁⟩ := h.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁
    hnd₁
  exact ω.exists_mem_ker_floerSobolevOperator_continuousValue_eq_fderiv hq hqt hH2
    (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) hJ1
    (h.contDiff_nat 3) (fun s t ↦ h.periodic s t) h.floerOperator_eq_zero
    (ω.memLp_floerJetCoeff hH2 hJ1 (h.contDiff_nat 1) h.tendstoUniformly_atBot.tendstoUniformlyOn
      h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁)
    (h.memLp_jet_fderiv_apply_one_zero hq hqt hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁ hcl)

/-- **The coefficients of the linearized operator along a connecting trajectory are bounded**, at
every point of the plane, if `H` is `C²` and `J` is `C²`, both of period one in `t`, and `J` is
tamed by `ω` on the compact set `K`. -/
theorem exists_forall_norm_floerJetCoeff_le (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    ∃ C, ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) u ζ‖ ≤ C := by
  obtain ⟨M, hM⟩ := h.exists_forall_norm_fderiv_le hH hHper hJ hK hJt
  obtain ⟨Cu, hCu⟩ := hK.isBounded.exists_norm_le
  have hX : Continuous fun p : ℝ × V ↦ ω.hamiltonianVectorField (H p.1) p.2 :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous
  obtain ⟨CX, hCX⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ K) hX.continuousOn
  obtain ⟨C, hC⟩ := ω.exists_forall_norm_floerJetCoeff_le hH (hJ.of_le one_le_two) u Cu (M + CX)
  refine ⟨C, fun ζ ↦ ?_⟩
  -- By periodicity it suffices to bound the coefficients over the strip.
  have hper : Periodic (fun t ↦ ω.floerJetCoeff
      (fun p y ↦ (J p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2) u
        (ζ.1, t)) 1 :=
    ω.floerJetCoeff_add_snd_of_periodic
      (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap)
      (fun t ↦ funext fun y ↦ by simp only [hJper t]) hHper h.periodic ζ.1
  have hζ := hper.apply_fract ζ.2
  refine (congrArg norm hζ).symm.trans_le ?_
  have ht : Int.fract ζ.2 ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine hC _ ht (hCu _ (h.mem _)) ?_
  rw [sliceDefect_def]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hCX (_, _) ⟨ht, h.mem _⟩))
  exact (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hM _)

/-- **The linearized operator of a connecting trajectory has bounded coefficients.** If `H` is `C²`
and `J` is `C²`, both of period one in `t`, and `J` is tamed by `ω` on the compact set `K`, then the
coefficients of the linearized operator are essentially bounded on the cylinder. -/
theorem memLp_floerJetCoeff (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    MemLp (ω.floerJetCoeff (fun p y ↦ (J p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) u) ∞ stripMeasure := by
  obtain ⟨C, hC⟩ := h.exists_forall_norm_floerJetCoeff_le hH hHper hJ hJper hK hJt
  have hg : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (p.1.2, p.2) := contDiff_fst.snd.prodMk contDiff_snd
  have hc : Continuous (ω.floerJetCoeff
      (fun p y ↦ (J p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) :=
    ω.continuous_floerJetCoeff (fun _ ↦ ((hJ.comp hg).of_le one_le_two).contDiffAt)
      (fun _ ↦ contDiffAt_const) (fun _ ↦ (hH.comp hg).contDiffAt) (h.contDiff_nat 1)
  exact memLp_top_of_bound (E := V × V × V →L[ℝ] V) hc.aestronglyMeasurable C (.of_forall hC)

end SymplecticForm.IsConnectingTrajectory

end TauCeti
