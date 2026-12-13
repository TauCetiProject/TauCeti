/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.JointRegularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
public import TauCeti.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.InnerProductSpace.BilinearForm.Gram

/-!
# Jet estimates for the radial parallel coframe and its metric

Bounds on derivatives of the radial Jacobi curvature coefficient control the coframe at unit
time and the jets of the exponential pullback metric. The metric estimate uses the Gram form
of the coframe with respect to the initial inner product.

For order zero, the radial Jacobi curvature operator is bounded by the full Riemann curvature
norm at each point of the ray times the squared norm of its initial velocity. A curvature
bound along the unit ray therefore controls the operator norm of the pullback metric. The
normal-domain parameter neighbourhood supplies a common interval for the Jacobi estimates.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set ContinuousLinearMap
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

/-- If the coframe jets at `x ∈ U` through order `n` have norm at most `C`, then the
order-`n` metric jet has norm at most `2 ^ n * (C * C)`. -/
theorem norm_iteratedFDeriv_riemannianExpPullbackMetric_le_of_radialExponentialCoframe
    {x : V} (hx : x ∈ U) (n : ℕ) {C : ℝ}
    (hC : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (h.radialExponentialCoframe b) x‖ ≤ C) :
    -- Select the canonical target instances before elaborating the nested operator norm.
    letI := OperatorNorm.bilinearGroup (X := V)
    letI := OperatorNorm.bilinearSpace (X := V)
    @Norm.norm _ ContinuousMultilinearMap.hasOpNorm'
      (iteratedFDeriv ℝ n (riemannianExpPullbackMetric I M p) x) ≤ 2 ^ n * (C * C) := by
  let f := h.radialExponentialCoframe b
  let G := TauCeti.innerProductGramForm (W := V) (X := V)
  have hgerm : riemannianExpPullbackMetric I M p =ᶠ[𝓝 x] fun y ↦ G (f y) (f y) := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    dsimp only [G, f]
    rw [h.riemannianExpPullbackMetric_eq_bilinearComp_radialExponentialCoframe b hy]
    simp
  rw [(hgerm.iteratedFDeriv ℝ n).eq_of_nhds]
  have hf := (h.contDiffOn_radialExponentialCoframe b).contDiffAt (h.isOpen.mem_nhds hx)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 n.zero_le)
  have hprod := G.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt hf hf (n := n)
    (by exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)
  refine hprod.trans ?_
  calc
    @Norm.norm _ ContinuousLinearMap.hasOpNorm G *
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n - i) f x‖)
      ≤ 1 * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * C) := by
        gcongr with i hi
        · exact TauCeti.norm_innerProductGramForm_le
        · exact hC i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        · exact hC (n - i) (Nat.sub_le n i)
    _ = 2 ^ n * (C * C) := by
      rw [one_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      push_cast [← Nat.cast_sum, Nat.sum_range_choose]
      ring

/-- On a valid open family of normal segments, if the ray-parameter jets of the Jacobi
curvature coefficient at `x` through order `n` have norm at most `C` for every time in
`[0, 1]`, then the order-`n` coframe jet has norm at most `exp (2 ^ n * max 1 C)`. -/
theorem norm_iteratedFDeriv_radialExponentialCoframe_le {l r : ℝ} (hlr : l < r)
    (n : ℕ) {W : Set (ℝ × V)} (hW : IsOpen W)
    {x : V} (hxW : ∀ s ∈ Icc (0 : ℝ) 1, (s, x) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun q ↦ h.radialJacobiCurvatureFamily b hlr.le (s, q)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (h.radialExponentialCoframe b) x‖ ≤
      Real.exp (2 ^ n * max 1 C) := by
  have h0 := hWtime _ (hxW 0 (left_mem_Icc.mpr zero_le_one))
  have hx1 := hxW 1 (right_mem_Icc.mpr zero_le_one)
  have hsame : (fun y ↦ h.radialJacobiPositionFamily b hlr.le (1, y)) =ᶠ[𝓝 x]
      h.radialExponentialCoframe b := by
    have hc : Continuous (fun y : V ↦ ((1 : ℝ), y)) := continuous_const.prodMk continuous_id
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hW.mem_nhds hx1)] with y hy
    have hyW : ((1 : ℝ), y) ∈ W := hy
    have hseg : ∀ s ∈ Icc l r, s • y ∈ U := hWseg _ hyW
    simpa only [one_smul] using
      h.radialJacobiPositionFamily_eq_smul_radialExponentialCoframe b h0 hseg (hWtime _ hyW)
  rw [← (hsame.iteratedFDeriv ℝ n).eq_of_nhds]
  have hR := h.contDiffOn_radialJacobiCurvatureFamily b h0 hW hWtime hWseg
  have hJ := h.contDiffOn_radialJacobiPositionFamily b h0 hWtime hWseg
  have hV := h.contDiffOn_radialJacobiVelocityFamily b h0 hW hWtime hWseg
  exact h.norm_iteratedFDeriv_radialJacobiPositionFamily_le b hlr n hW hxW hWtime hWseg
    (hR.of_le (by exact_mod_cast le_top)) (hJ.of_le (by simp)) (hV.of_le (by simp)) hbound

/-- A bound `C` on the ray-parameter jets of the Jacobi curvature coefficient through order
`n` yields a bound for the order-`n` jet of the metric in exponential coordinates. The bound
depends only on `n` and `C`, so it is uniform over normal domains satisfying the same estimates. -/
theorem norm_iteratedFDeriv_riemannianExpPullbackMetric_le_of_radialJacobiCurvatureFamily
    {l r : ℝ} (hlr : l < r) (n : ℕ) {W : Set (ℝ × V)} (hW : IsOpen W)
    {x : V} (hxW : ∀ s ∈ Icc (0 : ℝ) 1, (s, x) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun q ↦ h.radialJacobiCurvatureFamily b hlr.le (s, q)) x‖ ≤ C) :
    -- As in the coframe estimate, nested operator-norm inference needs the target instances first.
    letI := OperatorNorm.bilinearGroup (X := V)
    letI := OperatorNorm.bilinearSpace (X := V)
    @Norm.norm _ ContinuousMultilinearMap.hasOpNorm'
      (iteratedFDeriv ℝ n (riemannianExpPullbackMetric I M p) x) ≤
      2 ^ n * (Real.exp (2 ^ n * max 1 C) ^ 2) := by
  have hx1 := hxW 1 (right_mem_Icc.mpr zero_le_one)
  have hx : x ∈ U := by simpa only [one_smul] using hWseg (1, x) hx1 1 (hWtime _ hx1)
  rw [sq]
  apply h.norm_iteratedFDeriv_riemannianExpPullbackMetric_le_of_radialExponentialCoframe b hx n
  intro j hj
  refine (h.norm_iteratedFDeriv_radialExponentialCoframe_le b hlr j hW hxW hWtime hWseg
    (fun k hk ↦ hbound k (hk.trans hj))).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hj) (le_trans zero_le_one (le_max_left _ _)))

/-- The Riemann curvature bound along the unit ray controls the operator norm of the
exponential pullback metric. Only the curvature on that ray enters the estimate. -/
theorem norm_riemannianExpPullbackMetric_le_of_riemannCurvatureNorm_le
    (h : IsNormalDomain I M p U) {x : V} (hx : x ∈ U) {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • x)) ≤ C) :
    ‖riemannianExpPullbackMetric I M p x‖ ≤ Real.exp (max 1 (C * ‖x‖ ^ 2)) ^ 2 := by
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨l, r, hlr, W, hW, hxW, htime, hseg⟩ :=
    h.isOpen.exists_open_radialParameterSet (h.smul_mem_Icc hx)
  have hzero := htime _ (hxW 0 (left_mem_Icc.mpr zero_le_one))
  have hsx := hseg _ (hxW 0 (left_mem_Icc.mpr zero_le_one))
  have hcoef (j : ℕ) (hj : j ≤ 0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ j (fun q ↦ h.radialJacobiCurvatureFamily b hlr.le (s, q)) x‖ ≤
        C * ‖x‖ ^ 2 := by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [hj0, norm_iteratedFDeriv_zero,
      h.radialJacobiCurvatureFamily_eq b hlr.le (z := (s, x)) hsx]
    exact (h.norm_radialJacobiCurvature_le b hlr hzero hsx (htime _ (hxW s hs))).trans
      (mul_le_mul_of_nonneg_right (hC s hs) (sq_nonneg _))
  simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul] using
    h.norm_iteratedFDeriv_riemannianExpPullbackMetric_le_of_radialJacobiCurvatureFamily
      b hlr 0 hW hxW htime hseg hcoef

end TauCeti.Manifold.IsNormalDomain
