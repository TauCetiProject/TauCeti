/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.ContDiff.Translation
import TauCeti.Analysis.Fredholm.OrthogonalSplitting
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Analysis.Sobolev.Strip.Translation
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Isolation of rigid connecting trajectories modulo translation

Let `u` be a nonstationary connecting trajectory of the Floer equation between nondegenerate
one-periodic orbits, for a Hamiltonian whose suspended vector field is globally Lipschitz, so that
the time-one flow is defined. Its translates `(s, t) ↦ u(s + c, t)` are connecting trajectories,
so the linearized operator `D_u` on `W^{1,2}` has the element `∂_s u` in its kernel. This file
shows that if the kernel is no larger, then every connecting trajectory close to `u` is a
translate of `u`
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_forall_exists_comp_add_eq`).

The proof does not use surjectivity of `D_u`, but only that its range is closed.

* **Slice.** The function `c ↦ ∫ ⟪∂_s u(z), v(z + (c, 0)) - u(z)⟫` has derivative
  `∫ ‖∂_s u‖² > 0` at `c = 0` when `v = u`. By the intermediate value theorem it vanishes at a small
  `c` when `v` is uniformly close to `u`
  (`TauCeti.StripSobolev.exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero`). So, after a
  small translation of `v`, the difference `v - u` is orthogonal to `∂_s u`.
* **Linear estimate.** On the orthogonal complement of `∂_s u` the operator `D_u` is bounded below,
  because its range is closed and its kernel is the line spanned by `∂_s u`.
* **Uniqueness on the slice.** The difference `v - u` decays exponentially, so it lies in `W^{1,2}`
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_ae_eq_jet_sub`).
  Since `u` and `v` solve the same equation, `D_u (v - u)` is the quadratic remainder, whose norm is
  at most a multiple of `sup ‖v - u‖` times the norm of `v - u`, in `W^{1,p}` for every
  `1 ≤ p ≤ ∞` (`TauCeti.SymplecticForm.IsConnectingTrajectory.`
  `exists_pos_forall_norm_floerSobolevOperator_le_mul`). When the supremum is small, this
  contradicts the linear estimate unless `v = u`
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_forall_eq_of_integral_inner_eq_zero`).

The quadratic estimate also shows, for `2 < q < ∞`, when `D_u : W^{1,q} → L^q` has closed range
and a kernel of any finite dimension, not only the line spanned by `∂_s u`, that trajectories
uniformly close to `u` are close to `u` in `W^{1,q}`
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_pos_forall_exists_ae_eq_jet_and_norm_le`).

## References

* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math.
  **41** (1988), 775–813, on the spaces of trajectories as zero sets of Fredholm sections.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold RealInnerProductSpace

namespace TauCeti

open CylinderSobolev
open StripSobolev (jet stripMeasure)

namespace SymplecticForm.IsConnectingTrajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {u v : ℝ × ℝ → V}

/-- If `x ≤ r / (2 (a + 1))` then `a x ≤ r / 2`, for `a, r ≥ 0`. This absorbs the quadratic error
terms below. -/
private theorem mul_le_half_of_le_div {a r x : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hx : x ≤ r / (2 * (a + 1))) : a * x ≤ r / 2 := by
  have h := div_mul_add_mul_div_le_half (a := 0) (b := a) (K := a + 1) hr (by positivity)
    (by linarith)
  rw [mul_zero, zero_add] at h
  exact (mul_le_mul_of_nonneg_left hx ha).trans h

/-- **The linearized operator is bounded below transversally to translation.** If the kernel of the
linearized operator `D_u` at a nonstationary connecting trajectory `u` has dimension one, then
`‖x‖ ≤ C ‖D_u x‖` for all `x` in `W^{1,2}` that are `L²`-orthogonal to `∂_s u`. -/
private theorem exists_pos_forall_norm_le_mul_norm_floerSobolevOperator
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hker : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).ker = 1) :
    ∃ C > 0, ∀ x : W1p V 2, ∫ z, ⟪fderiv ℝ u z (1, 0), valueL 2 x z⟫ ∂stripMeasure = 0 →
      ‖x‖ ≤ C * ‖ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          u x‖ := by
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x hx ↦ (hJc t x hx).tames
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hJ1 := hJ.of_le one_le_two
  have hu1 := h.contDiff_nat 1
  have hcl := hK.isClosed
  have hw : MemLp (fun z ↦ fderiv ℝ u z (1, 0)) 2 stripMeasure :=
    h.memLp_fderiv_apply_one_zero hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁ two_ne_zero
  obtain ⟨hδ₀, hδ₁⟩ := h.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁
    hnd₁
  obtain ⟨x, hx, hxv⟩ := ω.exists_mem_ker_floerSobolevOperator_valueL_eq hL hH2 hx₀ hnd₀ hx₁ hnd₁
    hJ1 (fun t ↦ hJc _ _ (h.left_mem hcl t)) (fun t ↦ hJc _ _ (h.right_mem hcl t))
    (h.contDiff_nat 3) (fun z ↦ hJc _ _ (h.mem z)) (fun s t ↦ h.periodic s t)
    h.floerOperator_eq_zero h.tendstoUniformly_atBot.tendstoUniformlyOn
    h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁ hw
  have hclosed := ω.isClosed_range_floerSobolevOperator hL hH2 hx₀ hnd₀ hx₁ hnd₁ hJ1
    (fun t ↦ hJc _ _ (h.left_mem hcl t)) (fun t ↦ hJc _ _ (h.right_mem hcl t)) hu1
    (fun z ↦ hJc _ _ (h.mem z)) h.tendstoUniformly_atBot.tendstoUniformlyOn
    h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁
  generalize ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun w ↦ H w.2) u = D at hker hx hclosed ⊢
  -- The kernel is the line spanned by `x`, whose image in `L²` is `∂_s u`.
  set W := hw.toLp fun z ↦ fderiv ℝ u z (1, 0)
  have hW : W ≠ 0 := fun hW ↦ h.not_fderiv_apply_one_zero_ae_eq_zero hns
    (hw.coeFn_toLp.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 hW))
  have hx0 : x ≠ 0 := fun hx0 ↦ hW (by rw [← hxv, hx0, map_zero])
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hker hx hx0
  have : FiniteDimensional ℝ D.ker := by
    rw [hspan]
    infer_instance
  obtain ⟨C, hC, hCx⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_forall_inner_eq_zero
    (E := W1p V 2) (ι := valueL 2) valueL_injective hclosed
  refine ⟨C, hC, fun y hy ↦ hCx y fun k hk ↦ ?_⟩
  rw [hspan] at hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hk
  have hWy : ⟪W, valueL 2 y⟫ = 0 := by
    rw [L2.inner_def, ← hy]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with z hz
    rw [hz]
  rw [map_smul, hxv, inner_smul_right, real_inner_comm, hWy, mul_zero]

/-- **The linearized operator is quadratically small on differences of trajectories.** Let
`1 ≤ p ≤ ∞`. If `v` is a connecting trajectory with the same ends as `u` and `‖v - u‖ ≤ ε` is small,
then the element `x` of `W^{1,p}` represented by `v - u` satisfies `‖D_u x‖ ≤ A ε ‖x‖`, where `A`
depends only on `u`. -/
theorem exists_pos_forall_norm_floerSobolevOperator_le_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ δ > 0, ∃ A, 0 ≤ A ∧ ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → ∀ ε ≤ δ,
      (∀ z, ‖v z - u z‖ ≤ ε) → ∀ x : W1p V p,
        ((x : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) →
          ‖ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ H w.2) u x‖ ≤ A * ε * ‖x‖ := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hu1 := h.contDiff_nat 1
  obtain ⟨hδ₀, hδ₁⟩ := h.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁
    hnd₁
  have hM := ω.memLp_floerJetCoeff hH2 (hJ.of_le one_le_two) hu1
    h.tendstoUniformly_atBot.tendstoUniformlyOn h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁
  obtain ⟨B, hd⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc
    ((continuousOn_sliceDefect (X := fun t ↦ ω.hamiltonianVectorField (H t)) isOpen_univ
      hu1.contDiffOn
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH2).continuous).mono (subset_univ _))
    hδ₀ hδ₁
  obtain ⟨δ, hδ, A, hA, hq⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero
      (P := ℝ) (K := Icc (0 : ℝ) 1 ×ˢ K) (isCompact_Icc.prod hK)
      (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0) (Kt := H)
      (fun _ _ ↦ hJ.contDiffAt) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ hH.contDiffAt) B
  refine ⟨δ, hδ, A * 2, by positivity, fun v hv ε hεδ hvu x hxj ↦ ?_⟩
  set ξ : ℝ × ℝ → V := v - u
  have hξ : ContDiff ℝ 1 ξ := (hv.contDiff_nat 1).sub hu1
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_floerSobolevOperator ω hM x, hxj,
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ hz
  rw [h₁, h₂, floerJetCoeff_jet]
  have hξε : ‖ξ z‖ ≤ ε := hvu z
  have hdz := hd z.1 z.2 hz.2
  rw [sliceDefect_def, ← stdComplexLineImag_eq] at hdz
  refine (hq Prod.snd u ξ z (hu1.differentiable one_ne_zero z) (hξ.differentiable one_ne_zero z)
    ⟨hz.2, h.mem z⟩ hdz (hξε.trans hεδ) (h.floerOperator_eq_zero z)
    ((add_sub_cancel u v).symm ▸ hv.floerOperator_eq_zero z)).trans ?_
  have hj0 : ‖ξ z‖ ≤ ‖jet ξ z‖ := StripSobolev.norm_le_norm_jet ξ z
  have hj1 : ‖fderiv ℝ ξ z stdComplexLineImag‖ ≤ ‖jet ξ z‖ := by
    rw [stdComplexLineImag_eq]
    exact StripSobolev.norm_fderiv_zero_one_le_norm_jet ξ z
  have hε : 0 ≤ ε := (norm_nonneg _).trans hξε
  calc _ ≤ A * ε * (‖jet ξ z‖ + ‖jet ξ z‖) := by gcongr
    _ = A * 2 * ε * ‖jet ξ z‖ := by ring
    _ = A * 2 * ε * ‖(x : Lp (V × V × V) p stripMeasure) z‖ := by rw [h₂]

/-- **The difference of two connecting trajectories lies in `W^{1,p}`.** If `u` and `v` are
connecting trajectories in the compact set `K` with the same nondegenerate ends and `1 ≤ p < ∞`,
then `v - u` represents an element of `W^{1,p}`, since its jet decays exponentially. -/
theorem exists_ae_eq_jet_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hu : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hv : ω.IsConnectingTrajectory H J K x₀ x₁ v)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ x : W1p V p,
      ((x : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) := by
  obtain ⟨κ, hκ, B, hB⟩ := hu.exists_pos_norm_jet_sub_le_exp hv hH hHper hJ hJper hK hJt hL
    hx₀ hnd₀ hx₁ hnd₁
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨hj, hmem, -⟩ := exists_mem_W1p_norm_le hpt
    ((hv.contDiff_nat 2).sub (hu.contDiff_nat 2))
    (fun s t ↦ congrArg₂ (· - ·) (hv.periodic s t) (hu.periodic s t))
    ((memLp_exp_neg_mul_abs hκ p hp).const_mul B) hB
  exact ⟨⟨_, hmem⟩, hj.coeFn_toLp⟩

/-- **Uniformly close trajectories are close in `W^{1,q}`.** Let `u` be a connecting trajectory in
the compact set `K` between nondegenerate one-periodic orbits, and suppose that, for some
`2 < q < ∞`, the linearized operator `D_u : W^{1,q} → L^q` has closed range and a finite-dimensional
kernel. If `v` is a connecting trajectory with the same ends and `‖v - u‖ ≤ ε` is small, then
`v - u` represents an element of `W^{1,q}` of norm at most `C ε`, where `C` depends only on `u`. -/
theorem exists_pos_forall_exists_ae_eq_jet_and_norm_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞) (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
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
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → ∀ ε ≤ δ,
      (∀ z, ‖v z - u z‖ ≤ ε) → ∃ x : W1p V q,
        ((x : Lp (V × V × V) q stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) ∧
          ‖x‖ ≤ C * ε := by
  -- The operator and the supremum control the `W^{1,q}` norm, as the range of `D_u` is closed.
  obtain ⟨c, hc0, hc⟩ :=
    exists_forall_norm_le_mul_norm_add_norm_continuousValue_of_isClosed_range hq hqt hcl
  obtain ⟨δ, hδ, A, hA, hquad⟩ := h.exists_pos_forall_norm_floerSobolevOperator_le_mul (p := q)
    hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  refine ⟨min δ (1 / (2 * (c * A + 1))), lt_min hδ (by positivity), 2 * c, by positivity,
    fun v hv ε hε hvu ↦ ?_⟩
  obtain ⟨x, hxj⟩ := h.exists_ae_eq_jet_sub hqt hv hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  refine ⟨x, hxj, ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hvu 0)
  have hD := hquad v hv ε (hε.trans (min_le_left _ _)) hvu x hxj
  have hcv : ‖continuousValue q x‖ ≤ ε := by
    refine (BoundedContinuousFunction.norm_le hε0).2 fun z ↦ ?_
    rw [coe_continuousValue_eq_of_ae_eq_jet hq hqt
      ((hv.contDiff_nat 1).continuous.sub (h.contDiff_nat 1).continuous)
      (fun s t ↦ congrArg₂ (· - ·) (hv.periodic s t) (h.periodic s t)) x hxj]
    exact hvu z
  -- For small `ε` the quadratic term is absorbed.
  have hsmall : c * A * ε ≤ 1 / 2 :=
    mul_le_half_of_le_div (by positivity) zero_le_one (hε.trans (min_le_right _ _))
  have h₁ := (hc x).trans (mul_le_mul_of_nonneg_left (add_le_add hD hcv) hc0)
  have h₂ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
  linarith

/-- **Uniqueness of rigid trajectories on the slice.** Let `u` be a nonstationary connecting
trajectory in the compact set `K` between nondegenerate one-periodic orbits, for a Hamiltonian whose
suspended vector field is globally Lipschitz and structures `J` compatible with `ω` on `K`, whose
linearized operator has one-dimensional kernel. A connecting trajectory `v` with
the same ends that is uniformly close to `u`, and for which `v - u` is `L²`-orthogonal to `∂_s u` on
the strip `ℝ × [0, 1]`, is equal to `u`. -/
theorem exists_pos_forall_eq_of_integral_inner_eq_zero
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hker : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).ker = 1) :
    ∃ ε > 0, ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → (∀ z, ‖v z - u z‖ ≤ ε) →
      ∫ z, ⟪fderiv ℝ u z (1, 0), v z - u z⟫ ∂stripMeasure = 0 → v = u := by
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x hx ↦ (hJc t x hx).tames
  obtain ⟨C, hC, hCx⟩ := h.exists_pos_forall_norm_le_mul_norm_floerSobolevOperator hns hH hHper hJ
    hJper hK hJc hL hx₀ hnd₀ hx₁ hnd₁ hker
  obtain ⟨δ, hδ, A, hA, hquad⟩ := h.exists_pos_forall_norm_floerSobolevOperator_le_mul (p := 2) hH
    hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  refine ⟨min δ (1 / (2 * (C * A + 1))), lt_min hδ (by positivity), fun v hv hvu hslice ↦ ?_⟩
  set ε := min δ (1 / (2 * (C * A + 1)))
  -- `ξ = v - u` defines an element `x` of `W^{1,2}`.
  set ξ : ℝ × ℝ → V := v - u with hξdef
  obtain ⟨x, hxj⟩ := h.exists_ae_eq_jet_sub (p := 2) ENNReal.ofNat_ne_top hv hH hHper hJ hJper hK
    hJt hL hx₀ hnd₀ hx₁ hnd₁
  have hxv : valueL 2 x =ᵐ[stripMeasure] ξ := by
    filter_upwards [coeFn_valueL x, hxj] with z h₁ h₂
    rw [h₁, h₂, StripSobolev.jet_apply]
  -- `D_u ξ` is quadratically small, since `u` and `v` solve the same equation.
  have hsmall := hquad v hv ε (min_le_left _ _) hvu x hxj
  -- So `x` vanishes, by the estimate transversal to translation.
  have hx := hCx x <| by
    refine (integral_congr_ae ?_).trans hslice
    filter_upwards [hxv] with z hz
    rw [hz, hξdef, Pi.sub_apply]
  have hx0 : ‖x‖ = 0 := by
    have hCA : C * A * ε ≤ 1 / 2 :=
      mul_le_half_of_le_div (by positivity) zero_le_one (min_le_right _ _)
    nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_left hsmall hC.le,
      mul_le_mul_of_nonneg_right hCA (norm_nonneg x)]
  have hξ0 : ξ = 0 := by
    refine eq_zero_of_ae_eq_zero
      ((hv.contDiff_nat 1).continuous.sub (h.contDiff_nat 1).continuous)
      (fun s t ↦ congrArg₂ (· - ·) (hv.periodic s t) (h.periodic s t)) ?_
    rw [norm_eq_zero.1 hx0, map_zero] at hxv
    exact hxv.symm.trans (Lp.coeFn_zero V 2 stripMeasure)
  exact sub_eq_zero.1 hξ0

/-- **Rigid connecting trajectories are isolated modulo translation.** Let `u` be a nonstationary
connecting trajectory in the compact set `K` between nondegenerate one-periodic orbits, for a
Hamiltonian whose suspended vector field is globally Lipschitz and structures `J` compatible with
`ω` on `K`, and suppose that the kernel of its linearized operator on `W^{1,2}` has dimension one.
Then every connecting trajectory with the same ends that is uniformly close enough to `u` is a
translate of `u` in the `s` direction. -/
theorem exists_pos_forall_exists_comp_add_eq
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hker : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        u).ker = 1) :
    ∃ ε > 0, ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → (∀ z, ‖v z - u z‖ ≤ ε) →
      ∃ c : ℝ, ∀ z, v (z + (c, 0)) = u z := by
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x hx ↦ (hJc t x hx).tames
  have hu1 := h.contDiff_nat 1
  obtain ⟨ε, hε, huniq⟩ := h.exists_pos_forall_eq_of_integral_inner_eq_zero hns hH hHper hJ hJper
    hK hJc hL hx₀ hnd₀ hx₁ hnd₁ hker
  obtain ⟨M, hM⟩ := h.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨η, hη, hslice⟩ :=
    StripSobolev.exists_pos_forall_exists_integral_inner_comp_add_sub_eq_zero hu1
    hM (memLp_one_iff_integrable.1 (h.memLp_fderiv_apply_one_zero hH hHper hJ hJper hK hJt hL hx₀
      hnd₀ hx₁ hnd₁ one_ne_zero)) (ε := ε / (2 * (M + 1))) (by positivity)
  refine ⟨min η (ε / 2), lt_min hη (half_pos hε), fun v hv hvu ↦ ?_⟩
  obtain ⟨c, hc, hvc⟩ := hslice v (hv.contDiff_nat 1).continuous
    fun z ↦ (hvu z).trans (min_le_left _ _)
  refine ⟨c, fun z ↦ congrFun (huniq _ (hv.comp_add_right c) (fun z ↦ ?_) hvc) z⟩
  -- The translate of `v` is still close to `u`, since `∂_s u` is bounded.
  have hMc : M * |c| ≤ ε / 2 := mul_le_half_of_le_div hM0 hε.le hc
  have hshift := (hu1.differentiable one_ne_zero).norm_comp_add_sub_le hM
    (fun z ↦ (hvu z).trans (min_le_right _ _)) (c, 0) z
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg c), Real.norm_eq_abs] at hshift
  linarith

end SymplecticForm.IsConnectingTrajectory

end TauCeti
