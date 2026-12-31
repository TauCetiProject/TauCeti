/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.ContDiff.Translation
import TauCeti.Analysis.Fredholm.OrthogonalSplitting
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Analysis.Sobolev.Strip.Translation
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath.Deriv
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.MeasureTheory.Integral.Exp.Decay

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

By the same exponential decay, for `1 ≤ p < ∞` every connecting trajectory differs by an element of
`W^{1,p}` from the interpolation `TauCeti.loopInterpolation` between its ends, a map which does not
depend on the trajectory
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_ae_eq_jet_sub_loopInterpolation`). For
`2 < p` this is an equality of continuous maps (`exists_eq_loopInterpolation_add_continuousValue`,
in the same namespace).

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

/-- The hypotheses of the quadratic estimate on the cylinder for a connecting trajectory: the data
`(J_t, 0, H_t)`, as data on the cylinder, are of class `C²` and `C³` and take all their values on
`{0} × [0, 1]`, and `∂_t u` is bounded. -/
private theorem floerData_bounds (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    ContDiff ℝ 2 (uncurry fun (w : ℝ × ℝ) y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) ∧
      ContDiff ℝ 3 (uncurry fun w : ℝ × ℝ ↦ H w.2) ∧
      (∀ z : ℝ × ℝ, ∃ z' ∈ {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1,
        (fun y ↦ (J z'.2 y).toLinearMap.toContinuousLinearMap) =
            (fun y ↦ (J z.2 y).toLinearMap.toContinuousLinearMap) ∧
          (fun _ : V ↦ (0 : ℝ)) = (fun _ ↦ 0) ∧ H z'.2 = H z.2) ∧
      ∃ D, ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ D := by
  obtain ⟨D, hD⟩ := h.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  exact ⟨hJ.comp (contDiff_fst.snd.prodMk contDiff_snd),
    hH.comp (contDiff_fst.snd.prodMk contDiff_snd),
    fun z ↦ ⟨(0, Int.fract z.2), ⟨rfl, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      by simp only [hJper.apply_fract], rfl, hHper.apply_fract z.2⟩,
    D, fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hD z)⟩

/-- **The linearized operator is quadratically small on differences of trajectories.** Let
`1 ≤ p ≤ ∞`. If `v` is a connecting trajectory with the same ends as `u` and `‖v - u‖ ≤ ε` is small,
then the element `x` of `W^{1,p}` represented by `v - u` satisfies `‖D_u x‖ ≤ A ε ‖x‖`, where `A`
depends only on `u`. -/
theorem exists_pos_forall_norm_floerSobolevOperator_le_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    ∃ δ > 0, ∃ A, 0 ≤ A ∧ ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → ∀ ε ≤ δ,
      (∀ z, ‖v z - u z‖ ≤ ε) → ∀ x : W1p V p,
        ((x : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) →
          ‖ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun w ↦ H w.2) u x‖ ≤ A * ε * ‖x‖ := by
  obtain ⟨hJ', hH', hJQ, D, hD⟩ := h.floerData_bounds hH hHper hJ hJper hK hJt
  obtain ⟨δ, hδ, A, hA, hquad⟩ := SymplecticForm.exists_pos_forall_norm_floerSobolevOperator_le_mul
    (p := p) hJ' contDiff_const hH' (isCompact_singleton.prod isCompact_Icc) hJQ hK
    (h.contDiff_nat 1) h.mem hD h.floerOperator_eq_zero
  exact ⟨δ, hδ, A, hA, fun v hv ↦ hquad v (hv.contDiff_nat 1) hv.floerOperator_eq_zero⟩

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

/-- **Connecting trajectories are `W^{1,p}` perturbations of one reference map.** Let `1 ≤ p < ∞`.
If `u` is a connecting trajectory in the compact set `K` between nondegenerate one-periodic orbits
`x₀` and `x₁`, then its difference from the interpolation `TauCeti.loopInterpolation x₀ x₁`
represents an element of `W^{1,p}`, since `u` converges exponentially to its ends. -/
theorem exists_ae_eq_jet_sub_loopInterpolation {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hH : ContDiff ℝ 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ x : W1p V p, ((x : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure]
      jet (u - loopInterpolation x₀ x₁) := by
  obtain ⟨κ, hκ, B, R, hdu⟩ := h.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hH hHper hJ hJper
    hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  have hw2 : ContDiff ℝ 2 (loopInterpolation x₀ x₁) :=
    (contDiff_loopInterpolation_of_hasDerivAt (n := 1) (ω.contDiff_hamiltonianVectorField_uncurry
      (hH.of_le (by norm_num))) hx₀ hx₁).of_le (by norm_num)
  -- The interpolation `w` is stationary for `|s| ≥ 2`.
  set w := loopInterpolation x₀ x₁ with hw
  have hdw (s : ℝ) : ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -2 → ‖w (s, t) - x₀ t‖ + ‖fderiv ℝ w (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x₀ t))‖ ≤ 0 * Real.exp (-(κ * |s|))) ∧
      (2 ≤ s → ‖w (s, t) - x₁ t‖ + ‖fderiv ℝ w (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x₁ t))‖ ≤ 0 * Real.exp (-(κ * |s|))) := fun t _ ↦ by
    have hfd (hs : s ∉ Icc (0 : ℝ) 1) := fderiv_loopInterpolation_of_notMem_Icc
      (X := fun t ↦ ω.hamiltonianVectorField (H t)) (z := (s, t)) (hx₀ t) (hx₁ t) hs
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [hw, hfd fun h ↦ by linarith [h.1], loopInterpolation_of_nonpos _ _ (by linarith)]
      simp
    · rw [hw, hfd fun h ↦ by linarith [h.2], loopInterpolation_of_one_le _ _ (by linarith)]
      simp
  obtain ⟨B', hB'⟩ := StripSobolev.exists_forall_norm_jet_sub_le_exp (hw2.of_le one_le_two)
    (h.contDiff_nat 1) hdw hdu
  have hper (s t : ℝ) : (u - w) (s, t + 1) = (u - w) (s, t) :=
    congrArg₂ (· - ·) (h.periodic s t)
      (periodic_loopInterpolation h.left_periodic h.right_periodic s t)
  rw [min_self] at hB'
  obtain ⟨hj, hmem, -⟩ := exists_mem_W1p_norm_le hpt ((h.contDiff_nat 2).sub hw2) hper
    ((memLp_exp_neg_mul_abs hκ p (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').const_mul B') hB'
  exact ⟨⟨_, hmem⟩, hj.coeFn_toLp⟩

/-- **Connecting trajectories as continuous perturbations of one reference map.** Let `2 < p < ∞`. A
connecting trajectory in the compact set `K` between nondegenerate one-periodic orbits `x₀` and `x₁`
is the sum of the interpolation `TauCeti.loopInterpolation x₀ x₁` and the continuous representative
of an element of `W^{1,p}`. -/
theorem exists_eq_loopInterpolation_add_continuousValue {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ∞) (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hH : ContDiff ℝ 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ∃ x : W1p V p, ∀ z, u z = loopInterpolation x₀ x₁ z + continuousValue p x z := by
  obtain ⟨x, hx⟩ := h.exists_ae_eq_jet_sub_loopInterpolation hpt hH hHper hJ hJper hK hJt hL hx₀
    hnd₀ hx₁ hnd₁
  have hw : Continuous (loopInterpolation x₀ x₁) :=
    (contDiff_loopInterpolation_of_hasDerivAt (n := 1) (ω.contDiff_hamiltonianVectorField_uncurry
      (hH.of_le (by norm_num))) hx₀ hx₁).continuous
  refine ⟨x, fun z ↦ ?_⟩
  rw [coe_continuousValue_eq_of_ae_eq_jet hp hpt ((h.contDiff_nat 1).continuous.sub hw)
    (fun s t ↦ congrArg₂ (· - ·) (h.periodic s t)
      (periodic_loopInterpolation h.left_periodic h.right_periodic s t)) x hx]
  simp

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
  obtain ⟨hJ', hH', hJQ, D, hD⟩ := h.floerData_bounds hH hHper hJ hJper hK hJt
  obtain ⟨δ, hδ, C, hC, hnear⟩ := exists_pos_forall_norm_le_mul_of_ae_eq_jet_sub hJ' contDiff_const
    hH' (isCompact_singleton.prod isCompact_Icc) hJQ hK (h.contDiff_nat 1) h.mem hD
    h.floerOperator_eq_zero hq hqt h.periodic hcl
  refine ⟨δ, hδ, C, hC, fun v hv ε hε hvu ↦ ?_⟩
  obtain ⟨x, hxj⟩ := h.exists_ae_eq_jet_sub hqt hv hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
  exact ⟨x, hxj, hnear v (hv.contDiff_nat 1) hv.periodic hv.floerOperator_eq_zero ε hε hvu x hxj⟩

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
    hHper hJ hJper hK hJt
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
