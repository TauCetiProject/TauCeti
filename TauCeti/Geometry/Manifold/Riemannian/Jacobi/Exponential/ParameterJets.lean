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

private theorem radialJacobiFamily_initialJet_le {l r : ℝ} (hlr : l ≤ r) (q : V) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q ↦
      (h.radialJacobiPositionFamily b hlr (0, q),
        h.radialJacobiVelocityFamily b hlr (0, q))) q‖ ≤ 1 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = fun q ↦ (h.radialJacobiPositionFamily b hlr (0, q),
    h.radialJacobiVelocityFamily b hlr (0, q)) := ⟨_, rfl⟩
  rw [← hg]
  -- At time zero the position vanishes and the velocity is the identity or zero.
  have hval (q : V) : g q = if ∀ s ∈ Icc l r, s • q ∈ U then
      ((0 : V →L[ℝ] V), ContinuousLinearMap.id ℝ V) else 0 := by
    simp only [hg]
    split_ifs with hseg
    · rw [h.radialJacobiPositionFamily_eq b hlr (z := (0, q)) hseg,
        h.radialJacobiVelocityFamily_eq b hlr (z := (0, q)) hseg,
        radialJacobiPosition_zero, radialJacobiVelocity_zero]
    · have hseg' : ∃ s, l ≤ s ∧ s ≤ r ∧ s • q ∉ U := by simpa [and_assoc] using hseg
      rw [h.radialJacobiPositionFamily_eq_zero b hlr (z := (0, q)) hseg',
        h.radialJacobiVelocityFamily_eq_zero b hlr (z := (0, q)) hseg', Prod.mk_zero_zero]
  have hnorm (q : V) : ‖g q‖ ≤ 1 := by
    rw [hval]
    split_ifs
    · rw [Prod.norm_def]
      exact max_le (by simp) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
    · simp
  -- A function with two values has zero derivative wherever it is differentiable.
  have hderiv : fderiv ℝ g = 0 := by
    funext x
    by_cases hd : DifferentiableAt ℝ g x
    · have hconst : g =ᶠ[𝓝 x] fun _ ↦ g x := by
        have hne : ∀ᶠ y in 𝓝 x, ∀ c ∈ ({((0 : V →L[ℝ] V), ContinuousLinearMap.id ℝ V), 0} :
            Set _), g x ≠ c → g y ≠ c :=
          (Set.toFinite _).eventually_all.2 fun c _ ↦ by
            by_cases hc : g x = c
            · exact .of_forall fun _ h ↦ absurd hc h
            · exact (hd.continuousAt.eventually_ne hc).mono fun _ h _ ↦ h
        have hmem (y : V) : g y ∈ ({((0 : V →L[ℝ] V), ContinuousLinearMap.id ℝ V), 0} : Set _) := by
          rw [hval]
          split_ifs <;> simp
        exact hne.mono fun y hy ↦ by_contra fun hyx ↦ hy (g y) (hmem y) (Ne.symm hyx) rfl
      rw [hconst.fderiv_eq, fderiv_const_apply, Pi.zero_apply]
    · exact fderiv_zero_of_not_differentiableAt hd
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hnorm q
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, hderiv, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact zero_le_one

/-- Parameter jets of the constructed exponential Jacobi operator and its covariant velocity
are controlled by the parameter jets of actual transported curvature. If the ray-parameter jets of
the transported curvature at `q` through order `n` have norm at most `C` for every time in
`[0, 1]`, then the order `n` jet of the position and velocity pair at time one has norm at most
`exp (2 ^ n * max 1 C)`. -/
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
  have h0 := hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)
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
    (fun j _ ↦ h.radialJacobiFamily_initialJet_le b (h0.1.trans h0.2) q j) hbound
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
