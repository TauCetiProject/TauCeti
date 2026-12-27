/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Isolation
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The infinitesimal translation of a connecting trajectory in `W^{1,q}`

Let `u` be a connecting trajectory of the Floer equation between nondegenerate one-periodic orbits
of a Hamiltonian in a symplectic vector space `(V, ω)`. Differentiating the translates
`u(s + h, t)` shows that `∂_s u` solves the linearized equation `D_u (∂_s u) = 0`. This file shows
that `∂_s u` lies in the Sobolev space `W^{1,q}(ℝ × S¹, V)`, for `2 < q < ∞`, when the linearized
operator `D_u : W^{1,q} → L^q` has closed range and a finite-dimensional kernel, for instance
when it is onto with a finite-dimensional kernel
(`TauCeti.SymplecticForm.IsConnectingTrajectory.memLp_jet_fderiv_apply_one_zero`). This is the
integrability of the kernel element `∂_s u` that the gluing theorem asks of the two trajectories.

The proof is by difference quotients. The differences `ξ_h = u(· + h, ·) - u` lie in `W^{1,q}`,
and `‖D_u ξ_h‖ ≤ A ε_h ‖ξ_h‖`, where `ε_h = sup ‖ξ_h‖ ≤ C |h|`, since `u` and its translate solve
the same equation. An operator with closed range and a finite-dimensional kernel satisfies
`‖ξ‖ ≤ C (‖D_u ξ‖ + sup ‖ξ‖)`
(`CylinderSobolev.exists_forall_norm_le_mul_norm_add_norm_continuousValue_of_isClosed_range`),
so `‖ξ_h‖ ≤ C' |h|` for small `h`. The quotients `ξ_h / h` are therefore bounded in `W^{1,q}`,
and their jets converge pointwise to the jet of `∂_s u`, which lies in `L^q` by Fatou's lemma.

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
  -- The operator and the supremum control the `W^{1,q}` norm, as the range of `D_u` is closed.
  obtain ⟨c, hc0, hc⟩ :=
    exists_forall_norm_le_mul_norm_add_norm_continuousValue_of_isClosed_range hq hqt hcl
  obtain ⟨δ, hδ, A, -, hquad⟩ := h.exists_pos_forall_norm_floerSobolevOperator_le_mul (p := q)
    hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  obtain ⟨M, hM⟩ := h.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℝ), M * |a| ≤ δ ∧ c * (A * (M * |a|)) ≤ 1 / 2 := by
    have h₁ : Tendsto (fun a : ℝ ↦ M * |a|) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.const_mul M
    have h₂ : Tendsto (fun a : ℝ ↦ c * (A * (M * |a|))) (𝓝 0) (𝓝 0) := by
      simpa using (h₁.const_mul A).const_mul (c : ℝ)
    exact (h₁.eventually_le_const hδ).and (h₂.eventually_le_const (by norm_num))
  refine ⟨(2 * c * M).toNNReal, hsmall.mono fun a ⟨ha₁, ha₂⟩ ↦ ?_⟩
  have hv := h.comp_add_right a
  -- The difference is uniformly of size `M |a|`, and defines an element `x` of `W^{1,q}`.
  have hvu (z : ℝ × ℝ) : ‖u (z + (a, 0)) - u z‖ ≤ M * |a| := by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ ↦ (h.contDiff_nat 1).differentiable one_ne_zero z) (fun z _ ↦ hM z)
      (mem_univ z) (mem_univ (z + (a, 0)))
    rwa [add_sub_cancel_left, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg a),
      Real.norm_eq_abs] at this
  have hξ : ContDiff ℝ 2 fun z ↦ u (z + (a, 0)) - u z :=
    (hv.contDiff_nat 2).sub (h.contDiff_nat 2)
  have hξper (s t : ℝ) : u ((s, t + 1) + (a, 0)) - u (s, t + 1) = u ((s, t) + (a, 0)) - u (s, t) :=
    congrArg₂ (· - ·) (hv.periodic s t) (h.periodic s t)
  obtain ⟨κ, hκ, B, hB⟩ := h.exists_pos_norm_jet_sub_le_exp hv hH hHper hJ hJper hK hJt hL
    hx₀ hnd₀ hx₁ hnd₁
  obtain ⟨hj, hmem, -⟩ := exists_mem_W1p_norm_le hqt hξ hξper
    ((memLp_exp_neg_mul_abs hκ q (zero_lt_two.trans hq).ne').const_mul B) hB
  set x : W1p V q := ⟨_, hmem⟩
  have hD := hquad _ hv (M * |a|) ha₁ hvu x hj.coeFn_toLp
  have hcv : ‖continuousValue q x‖ ≤ M * |a| := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
    rw [coe_continuousValue_eq_of_ae_eq_jet hq hqt hξ.continuous hξper x hj.coeFn_toLp]
    exact hvu z
  have hx := hc x
  have hx' : ‖x‖ ≤ 2 * c * M * |a| := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hD hcv) hc0
    have h₂ := mul_le_mul_of_nonneg_right ha₂ (norm_nonneg x)
    linarith
  have hxn : ‖x‖ = (eLpNorm (jet fun z ↦ u (z + (a, 0)) - u z) q stripMeasure).toReal :=
    Lp.norm_toLp _ hj
  rw [← ENNReal.ofReal_toReal hj.eLpNorm_ne_top, ← hxn, ← ofReal_norm, Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal hx').trans_eq (ENNReal.ofReal_mul (by positivity))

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

end SymplecticForm.IsConnectingTrajectory

end TauCeti
