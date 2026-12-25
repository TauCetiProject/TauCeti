/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.JointRegularity
import TauCeti.Analysis.ODE.SecondOrder.ParameterJets

/-!
# Parameter jets of the exponential Jacobi families

Combining the joint smoothness of the exponential Jacobi families with the operator Jacobi ODE
yields exponential parameter-jet bounds for the Jacobi position and velocity families, supplying
the estimates needed for the exponential pullback metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff InnerProductSpace Manifold TauCeti.OperatorNorm Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}

local notation "V" => TangentSpace I p

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))

private theorem radialJacobiFamily_initialJet_le {l r : ℝ} (hlr : l ≤ r)
    {W : Set (ℝ × V)} (hW : IsOpen W) {q : V} (hq : (0, q) ∈ W)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q ↦
      (h.radialJacobiPositionFamily b hlr (0, q),
        h.radialJacobiVelocityFamily b hlr (0, q))) q‖ ≤ 1 := by
  have heq : (fun q ↦ (h.radialJacobiPositionFamily b hlr (0, q),
        h.radialJacobiVelocityFamily b hlr (0, q))) =ᶠ[𝓝 q]
      fun _ ↦ ((0 : V →L[ℝ] V), ContinuousLinearMap.id ℝ V) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hq)] with q' hq'
    -- The continuity API presents this as membership in the time-zero slice's preimage.
    change (0, q') ∈ W at hq'
    rw [h.radialJacobiPositionFamily_eq b hlr (z := (0, q')) (hWseg _ hq'),
      h.radialJacobiVelocityFamily_eq b hlr (hWseg _ hq'),
      radialJacobiPosition_zero, radialJacobiVelocity_zero]
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  by_cases hj : j = 0
  · subst j
    simp only [norm_iteratedFDeriv_zero]
    rw [Prod.norm_def]
    exact max_le (by
      calc ‖(0 : V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
        _ ≤ 1 := zero_le_one) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
  · simp only [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
    exact zero_le_one

/-- Parameter jets of the constructed exponential Jacobi operator and its covariant velocity
are controlled by the parameter jets of actual transported curvature. This is a geometric
application of the operator Jacobi estimate, with joint smoothness, ODE, and constant initial data
derived internally. -/
theorem norm_iteratedFDeriv_radialJacobiFamily_le {l r : ℝ}
    (n : ℕ) {W : Set (ℝ × V)} (hW : IsOpen W)
    {q : V} (hqW : ∀ s ∈ Icc (0 : ℝ) 1, (s, q) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j
        (fun q ↦ h.radialJacobiCurvatureFamily b
          (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (s, q)) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ n
      (fun q ↦
        (h.radialJacobiPositionFamily b
            (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (1, q),
          h.radialJacobiVelocityFamily b
            (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (1, q))) q‖ ≤
      Real.exp ((2 : ℝ) ^ n * max 1 C) := by
  have h0W := hqW 0 ⟨le_rfl, zero_le_one⟩
  have h0 := hWtime _ h0W
  have hR : ContDiffOn ℝ n (h.radialJacobiCurvatureFamily b (h0.1.trans h0.2)) W :=
    (h.contDiffOn_radialJacobiCurvatureFamily b h0 hW hWtime hWseg).of_le (by simp)
  have hJ : ContDiffOn ℝ (n + 1) (h.radialJacobiPositionFamily b (h0.1.trans h0.2)) W :=
    (h.contDiffOn_radialJacobiPositionFamily b h0 hWtime hWseg).of_le (by simp)
  have hV : ContDiffOn ℝ (n + 1) (h.radialJacobiVelocityFamily b (h0.1.trans h0.2)) W :=
    (h.contDiffOn_radialJacobiVelocityFamily b h0 hW hWtime hWseg).of_le (by simp)
  have hode := fun z hz ↦ h.radialJacobiFamily_timeFDeriv b h0
    (hWtime z hz)
    ((hJ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    ((hV.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
  have hb := TauCeti.norm_iteratedFDeriv_le_exp_of_operatorJacobiODE n
    (a := 0) (b := 1) (t₀ := 0) (D := 1) ⟨le_rfl, zero_le_one⟩ hW hqW hR hJ hV
    (fun z hz ↦ (hode z hz).1) (fun z hz ↦ (hode z hz).2)
    (fun j _ ↦ h.radialJacobiFamily_initialJet_le b (h0.1.trans h0.2) hW h0W hWseg j) hbound
    ⟨zero_le_one, le_rfl⟩
  simpa only [one_mul, sub_zero, abs_one, mul_one] using hb

/-- The radial-coframe reading of the differential of the exponential map has exponentially
bounded parameter jets when the concrete Jacobi coefficient jets are controlled. -/
theorem norm_iteratedFDeriv_radialJacobiPositionFamily_le {l r : ℝ}
    (n : ℕ) {W : Set (ℝ × V)} (hW : IsOpen W)
    {q : V} (hqW : ∀ s ∈ Icc (0 : ℝ) 1, (s, q) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j
        (fun q ↦ h.radialJacobiCurvatureFamily b
          (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (s, q)) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ n
      (fun q ↦ h.radialJacobiPositionFamily b
        (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (1, q)) q‖ ≤
      Real.exp ((2 : ℝ) ^ n * max 1 C) := by
  have h0 := hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)
  have h1W := hqW 1 ⟨zero_le_one, le_rfl⟩
  have hJ := h.contDiffOn_radialJacobiPositionFamily b h0 hWtime hWseg
  have hV := h.contDiffOn_radialJacobiVelocityFamily b h0 hW hWtime hWseg
  have hb := h.norm_iteratedFDeriv_radialJacobiFamily_le b n hW hqW hWtime hWseg hbound
  rw [iteratedFDeriv_prodMk (hJ.contDiffAt_timeSlice hW h1W)
    (hV.contDiffAt_timeSlice hW h1W) (by simp),
    ContinuousMultilinearMap.opNorm_prod] at hb
  exact (le_max_left _ _).trans hb

end TauCeti.Manifold.IsNormalDomain
