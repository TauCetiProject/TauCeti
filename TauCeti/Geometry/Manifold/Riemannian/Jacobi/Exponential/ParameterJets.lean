/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.JointRegularity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.ODE.SecondOrder.ParameterJets

/-!
# Parameter jets of the exponential Jacobi families

Combining the joint smoothness of the exponential Jacobi families with the operator Jacobi ODE
yields exponential parameter-jet bounds for the Jacobi position and velocity families, supplying
the estimates needed for the exponential pullback metric. Bounds on curvature, its first covariant
derivative and the exponential differential also control the first parameter derivative of the
Jacobi coefficient.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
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
  -- At time zero the position vanishes and the velocity is the identity or zero.
  let c : (V →L[ℝ] V) × (V →L[ℝ] V) := (0, ContinuousLinearMap.id ℝ V)
  let g (q : V) := (h.radialJacobiPositionFamily b hlr (0, q),
    h.radialJacobiVelocityFamily b hlr (0, q))
  have hg (q : V) : g q = c ∨ g q = 0 := by
    by_cases hseg : ∀ s ∈ Icc l r, s • q ∈ U
    · left
      simp only [g, c]
      rw [h.radialJacobiPositionFamily_eq b hlr (z := (0, q)) hseg,
        h.radialJacobiVelocityFamily_eq b hlr (z := (0, q)) hseg,
        radialJacobiPosition_zero, radialJacobiVelocity_zero]
    · right
      have hseg' : ∃ s, l ≤ s ∧ s ≤ r ∧ s • q ∉ U := by simpa [and_assoc] using hseg
      simp only [g]
      rw [h.radialJacobiPositionFamily_eq_zero b hlr (z := (0, q)) hseg',
        h.radialJacobiVelocityFamily_eq_zero b hlr (z := (0, q)) hseg', Prod.mk_zero_zero]
  have hfin : (range g).Finite :=
    (Set.toFinite {c, 0}).subset (range_subset_iff.2 hg)
  have hc : ‖c‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le (ContinuousLinearMap.opNorm_zero.trans_le zero_le_one)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
  have hle : ‖iteratedFDeriv ℝ j g q‖ ≤ ‖g q‖ := hfin.isDiscrete.norm_iteratedFDeriv_le j q
  refine hle.trans ?_
  rcases hg q with hq | hq
  · rwa [hq]
  · rw [hq, Prod.norm_def]
    exact max_le (ContinuousLinearMap.opNorm_zero.trans_le zero_le_one)
      (ContinuousLinearMap.opNorm_zero.trans_le zero_le_one)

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

local notation "∇" => leviCivitaConnection I M

/-- The Jacobi coefficient consists of the transported curvature components with the same
initial velocity in both of its radial slots. -/
theorem inner_radialJacobiCurvature_eq_radialCurvatureComponent (x a u : V)
    {l r : ℝ} (h0 : 0 ∈ Icc l r) (hs : ∀ t ∈ Icc l r, t • x ∈ U)
    {t : ℝ} (ht : t ∈ Icc l r) :
    ⟪h.radialJacobiCurvature b x (h0.1.trans h0.2) hs t u, a⟫_ℝ =
      h.radialCurvatureComponent b a u x x (t • x) := by
  let P := h.radialParallelIsometry b x hs h0 ht
  rw [radialJacobiCurvature_apply, h.radialFrameCoordinates_eq_symm b x hs h0 ht,
    P.symm.inner_map_eq_flip, ← h.radialParallelLinearMap_radial b x hs h0 ht,
    radialCurvatureComponent_apply, real_inner_comm]
  simp only [P, LinearIsometryEquiv.symm_symm, h.radialParallelIsometry_apply,
    ← h.radialParallelEndpoint_smul b x hs h0 ht]

private theorem hasDerivAt_radialJacobiCurvatureComponent {t : ℝ} {x : V} (hx : t • x ∈ U)
    (a u w : V) :
    HasDerivAt (fun s : ℝ ↦ h.radialCurvatureComponent b a u (x + s • w) (x + s • w)
      (t • (x + s • w)))
      (fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
        h.radialCurvatureComponent b a u x w (t • x) +
        h.radialCurvatureComponent b a u w x (t • x)) 0 := by
  let F (v z : V) (s : ℝ) := h.radialCurvatureComponent b a u v z (t • (x + s • w))
  have hpath : HasDerivAt (fun s : ℝ ↦ t • (x + s • w)) (t • w) 0 :=
    (by simpa using (hasFDerivAt_id (𝕜 := ℝ) x).hasDerivAt_add_smul_zero w :
      HasDerivAt (fun s : ℝ ↦ x + s • w) w 0).const_smul t
  have hzero : t • (x + (0 : ℝ) • w) = t • x := by simp
  have hF (v z : V) : HasDerivAt (F v z)
      (fderiv ℝ (h.radialCurvatureComponent b a u v z) (t • x) (t • w)) 0 := by
    have hf := (h.contDiffOn_radialCurvatureComponent b a u v z).contDiffAt (h.isOpen.mem_nhds hx)
    have hg := hf.differentiableAt (by simp) |>.hasFDerivAt
    exact hg.comp_hasDerivAt_of_eq 0 hpath hzero.symm
  have hlinear (v z : V) : HasDerivAt (fun s : ℝ ↦ s * F v z s) (F v z 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul (hF v z)
  have hquadratic : HasDerivAt (fun s : ℝ ↦ s * (s * F w w s)) 0 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul (hlinear w w)
  convert (((hF x x).add (hlinear x w)).add (hlinear w x)).add hquadratic using 1
  · ext s
    simp only [F, Pi.add_apply, radialCurvatureComponent_add_v, radialCurvatureComponent_add_z,
      radialCurvatureComponent_smul_v, radialCurvatureComponent_smul_z]
    ring
  · simp only [F, zero_smul, add_zero]

private theorem hasDerivAt_inner_radialJacobiCurvatureFamily
    {l r : ℝ} (h0 : 0 ∈ Icc l r) {t : ℝ} (ht : t ∈ Icc l r)
    {x : V} (hs : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc l r, s • y ∈ U) (a u w : V) :
    HasDerivAt (fun s : ℝ ↦
      ⟪h.radialJacobiCurvatureFamily b (h0.1.trans h0.2) (t, x + s • w) u, a⟫_ℝ)
      (fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
        h.radialCurvatureComponent b a u x w (t • x) +
        h.radialCurvatureComponent b a u w x (t • x)) 0 := by
  have hx : t • x ∈ U := mem_of_mem_nhds hs t ht
  apply (h.hasDerivAt_radialJacobiCurvatureComponent b hx a u w).congr_of_eventuallyEq
  have hf : Tendsto (fun s : ℝ ↦ x + s • w) (𝓝 0) (𝓝 x) := by
    have hh : Tendsto (fun s : ℝ ↦ x + s • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa only [zero_smul, add_zero] using hh
  filter_upwards [hf.eventually hs] with s hs'
  rw [h.radialJacobiCurvatureFamily_eq b (h0.1.trans h0.2) hs',
    h.inner_radialJacobiCurvature_eq_radialCurvatureComponent b _ _ _ h0 hs' ht]

private theorem inner_fderiv_radialJacobiCurvatureFamily_apply
    {l r : ℝ} (h0 : 0 ∈ Icc l r) {t : ℝ} (ht : t ∈ Icc l r)
    {x : V} (hs : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc l r, s • y ∈ U)
    (hd : DifferentiableAt ℝ (fun y ↦ h.radialJacobiCurvatureFamily b (h0.1.trans h0.2) (t, y)) x)
    (a u w : V) :
    ⟪fderiv ℝ (fun y ↦ h.radialJacobiCurvatureFamily b (h0.1.trans h0.2) (t, y)) x w u, a⟫_ℝ =
      fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
        h.radialCurvatureComponent b a u x w (t • x) +
        h.radialCurvatureComponent b a u w x (t • x) := by
  let F := fun y : V ↦ h.radialJacobiCurvatureFamily b (h0.1.trans h0.2) (t, y)
  let L : (V →L[ℝ] V) →L[ℝ] ℝ := (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ V u)
  have hL : HasFDerivAt (L ∘ F) (L.comp (fderiv ℝ F x)) x :=
    L.hasFDerivAt.comp x hd.hasFDerivAt
  have heq := hL.apply_eq_of_hasDerivAt_add_smul (v := w)
    (h.hasDerivAt_inner_radialJacobiCurvatureFamily b h0 ht hs a u w)
    (by simp [L, F, real_inner_comm a])
  simpa only [L, F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, real_inner_comm a] using heq

private theorem abs_radialJacobiVariation_le {x : V} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : t • x ∈ U) (a u w : V)
    {K A D : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (s • x)) ≤ K)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : V,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (s • x) w‖ ≤ A * ‖w‖)
    (hD : ∀ d a₁ a₂ a₃ : TangentSpace I (riemannianExp I M p (t • x)),
      ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p (t • x)) d a₁ a₂ a₃‖ ≤
        D * ‖d‖ * ‖a₁‖ * ‖a₂‖ * ‖a₃‖) :
    |fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
      h.radialCurvatureComponent b a u x w (t • x) +
      h.radialCurvatureComponent b a u w x (t • x)| ≤
      ((D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖) * ‖w‖ * ‖u‖ * ‖a‖ := by
  by_cases hw : w = 0
  · simp [hw]
  let : Nontrivial V := nontrivial_of_ne _ _ hw
  have hD₀ := ∇.nonneg_of_norm_derivCurvatureTensor_le (p := p) ∇ hD
  have hA₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA t ht w)) (norm_pos_iff.mpr hw)
  have hKt : ∀ s ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (s • (t • x))) ≤ K := fun s hs ↦ by
    rw [smul_smul]
    exact hK (s * t) (unitInterval.mul_mem hs ht)
  have hAt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (s • (t • x)) (t • w)‖ ≤ A * ‖t • w‖ :=
    fun s hs ↦ by
    exact (congrArg (fun q : V ↦ ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) q (t • w)‖)
      (smul_smul s t x)).trans_le (hA (s * t) (unitInterval.mul_mem hs ht) (t • w))
  have hsmul (v : V) : ‖t • v‖ ≤ ‖v‖ :=
    norm_smul_le_of_norm_le_one ((Real.norm_of_nonneg ht.1).trans_le ht.2) v
  have hb₁ := h.abs_fderiv_radialCurvatureComponent_le b hx (t • w) a u x x hKt hAt hD
  have hb₂ := h.abs_radialCurvatureComponent_le b hx (hK t ht) a u x w
  have hb₃ := h.abs_radialCurvatureComponent_le b hx (hK t ht) a u w x
  calc
    _ ≤ (D * A + 2 * K ^ 2 * A * ‖t • x‖) * ‖t • w‖ * ‖a‖ * ‖u‖ * ‖x‖ * ‖x‖ +
        K * ‖a‖ * ‖u‖ * ‖x‖ * ‖w‖ + K * ‖a‖ * ‖u‖ * ‖w‖ * ‖x‖ :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb₁ hb₂)) hb₃)
    _ ≤ (D * A + 2 * K ^ 2 * A * ‖x‖) * ‖w‖ * ‖a‖ * ‖u‖ * ‖x‖ * ‖x‖ +
        K * ‖a‖ * ‖u‖ * ‖x‖ * ‖w‖ + K * ‖a‖ * ‖u‖ * ‖w‖ * ‖x‖ := by gcongr <;> apply hsmul
    _ = _ := by ring

/-- Bounds on curvature, its first covariant derivative, and the exponential differential
along the ray control the derivative of the Jacobi coefficient with respect to initial
velocity. The two velocity slots contribute the term linear in `‖x‖`. -/
theorem norm_fderiv_radialJacobiCurvatureFamily_le {l r : ℝ}
    (h0 : 0 ∈ Icc l r) {x : V} {t : ℝ} (htlr : t ∈ Icc l r) (ht : t ∈ Icc (0 : ℝ) 1)
    (hseg : ∀ s ∈ Icc l r, s • x ∈ U)
    {K A D : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (s • x)) ≤ K)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : V,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (s • x) w‖ ≤ A * ‖w‖)
    (hD : ∀ d a₁ a₂ a₃ : TangentSpace I (riemannianExp I M p (t • x)),
      ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p (t • x)) d a₁ a₂ a₃‖ ≤
        D * ‖d‖ * ‖a₁‖ * ‖a₂‖ * ‖a₃‖) :
    @Norm.norm _ ContinuousLinearMap.hasOpNorm
      (fderiv ℝ (fun y : V ↦ h.radialJacobiCurvatureFamily b (h0.1.trans h0.2) (t, y)) x) ≤
      (D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖ := by
  let F := fun y : V ↦ h.radialJacobiCurvatureFamily b (h0.1.trans h0.2) (t, y)
  let B := (D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hx : x = 0 := Subsingleton.elim _ _
    simp only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w ↦ by simp [Subsingleton.elim w 0]
  obtain ⟨z, hz⟩ := exists_ne (0 : V)
  have hx : t • x ∈ U := hseg t htlr
  have hD₀ := ∇.nonneg_of_norm_derivCurvatureTensor_le (p := p) ∇ hD
  have hA₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA t ht z)) (norm_pos_iff.mpr hz)
  have hK₀ : 0 ≤ K := (∇.riemannCurvatureNorm_nonneg _).trans (hK t ht)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  -- The operator in the norm is the fixed-time slice of the Jacobi coefficient.
  change @Norm.norm _ ContinuousLinearMap.hasOpNorm (fderiv ℝ F x) ≤ B
  by_cases hd : DifferentiableAt ℝ F x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact hB
  have hseg' : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc l r, s • y ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦
      (continuous_snd.smul continuous_fst).continuousAt.preimage_mem_nhds
        (h.isOpen.mem_nhds (hseg s hs))
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_of_norm_inner_le (mul_nonneg hB (norm_nonneg w))
    fun u a ↦ ?_
  rw [real_inner_comm, Real.norm_eq_abs,
    h.inner_fderiv_radialJacobiCurvatureFamily_apply b h0 htlr hseg' hd a u w]
  exact h.abs_radialJacobiVariation_le b ht hx a u w hK hA hD

end TauCeti.Manifold.IsNormalDomain
