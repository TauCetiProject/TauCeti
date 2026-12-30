/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.EveryDegree
public import TauCeti.Geometry.Manifold.Morse.IsometricChart
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Morse.IsometricChart.Orientation
import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.GroundState

/-!
# Witten integrals of cut-off ground states

Let `f` be a Morse function on a compact oriented Riemannian manifold `M`, with a Morse–Smale
adapted pseudo-gradient, and let `p` be a critical point of index `k` near which the metric is
Euclidean in a Morse chart. This file cuts off the local ground state of the Witten Laplacian `Δ_t`
at `p` (`TauCeti.IsLocalRiemannianIsometry.exists_wittenLaplacian_expSMulEquiv_neg_eq_zero`) and
integrates the resulting `k`-form `ψ_t = e^{-t g} β` over the unstable manifolds of the critical
points of index `k`, against the weight `e^{t f}` of the Witten integration map
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_quasimode`):

* `Δ_t ψ_t` vanishes where `g < c`, for some `c > 0` independent of `t ≥ 0`, so `ψ_t` is an
  approximate eigenform of `Δ_t` with an error of order `e^{-c t}`;
* the integral of `e^{t f} ψ_t` over `W^u(q)` vanishes for `q ≠ p`, since the support of `β` is
  close to `p` and does not meet `W^u(q)`;
* the integral of `e^{t f} ψ_t` over `W^u(p)`, multiplied by `e^{-t f(p)}`, does not decay
  exponentially: for every `η > 0` its absolute value is at least a constant times `e^{-η t}`.

For the last point, the integrand has the form `e^{-t E} G` in the parameters of `W^u(p)`, for
continuous functions `E` and `G` such that `E` vanishes at the parameter `0` of `p`, and `G` has a
constant sign and does not vanish there. Laplace's method would give the precise order `t^{-k/2}` of
the integral, but the soft bound suffices to compare it with exponentially small errors.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_quasimode`: the cut-off ground state at `p`
  and its integrals over the unstable manifolds.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- **A soft lower bound for Laplace integrals.** Let `G ≥ 0` be continuous with compact support and
`G 0 > 0`, and `e` continuous with `e 0 = 0`. For every `η > 0` the integral of `e^{-t e} G` is at
least a positive constant times `e^{-η t}`, for `t ≥ 0`. -/
private theorem exists_pos_forall_mul_exp_neg_le_integral {W : Type*} [NormedAddCommGroup W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W)
    [μ.IsAddHaarMeasure] {G e : W → ℝ} (hG : Continuous G) (hGc : HasCompactSupport G)
    (hG0 : ∀ c, 0 ≤ G c) (hG1 : 0 < G 0) (he : Continuous e) (he0 : e 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t →
      a * Real.exp (-(η * t)) ≤ ∫ c, Real.exp (-(t * e c)) * G c ∂μ := by
  -- A continuous function `0 ≤ H ≤ G` supported where `e ≤ η`.
  set χ : W → ℝ := fun c ↦ max 0 (1 - max 0 (e c / η))
  have hχ : Continuous χ := by fun_prop
  have hχ0 (c : W) : 0 ≤ χ c := le_max_left _ _
  have hχ1 (c : W) : χ c ≤ 1 := max_le zero_le_one (by linarith [le_max_left 0 (e c / η)])
  have hHc : HasCompactSupport fun c ↦ χ c * G c := hGc.mul_left
  refine ⟨∫ c, χ c * G c ∂μ, ?_, fun t ht ↦ ?_⟩
  · refine (hχ.mul hG).integral_pos_of_hasCompactSupport_nonneg_ne_zero hHc
      (fun c ↦ mul_nonneg (hχ0 c) (hG0 c)) (x := 0) ?_
    simp [χ, he0, hG1.ne']
  · rw [← integral_mul_const]
    refine integral_mono (((hχ.mul hG).integrable_of_hasCompactSupport hHc).mul_const _)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) hGc.mul_left) fun c ↦ ?_
    dsimp only
    rcases le_or_gt (e c) η with h | h
    · rw [mul_comm]
      refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) ?_
        (mul_nonneg (hχ0 c) (hG0 c)) (Real.exp_pos _).le
      exact mul_le_of_le_one_left (hG0 c) (hχ1 c)
    · have h1 : 1 ≤ e c / η := (one_le_div hη).2 h.le
      have : χ c = 0 := max_eq_left (by linarith [le_max_right 0 (e c / η)])
      rw [this, zero_mul, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (hG0 c)

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- A Morse function decreases at least quadratically along the parametrization of an unstable
manifold, near the critical point. -/
private theorem eventually_apply_unstableParam_le {f : M → ℝ} {x : M}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) {φ : MorseChart E f x}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) :
    ∀ᶠ c in 𝓝 0, f (hX.unstableParam φ c) ≤ f x - 2⁻¹ * ‖c‖ ^ 2 := by
  filter_upwards [hX.eventually_unstableParam_eq hφ] with c hc
  rw [hc.2, φ.eq_quadratic _ (φ.toChart.map_target hc.1), φ.toChart.right_inv hc.1, sub_eq_add_neg,
    ← mul_neg]
  gcongr
  set S := -∑ i, φ.weight i * φ.coord (φ.negativeExtend c) i ^ 2
  have hterm (i) : 0 ≤ -(φ.weight i * φ.coord (φ.negativeExtend c) i ^ 2) := by
    by_cases hi : φ.weight i < 0
    · nlinarith [sq_nonneg (φ.coord (φ.negativeExtend c) i)]
    · simp [φ.coord_negativeExtend_of_not_weight_neg c hi]
  have hS : S = ∑ i, -(φ.weight i * φ.coord (φ.negativeExtend c) i ^ 2) :=
    Finset.sum_neg_distrib _ |>.symm
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun i _ ↦ hterm i
  have hle : ‖c‖ ≤ √S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ by
    refine Real.abs_le_sqrt ?_
    have hi := Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i.val)
    have hw : φ.weight i = -1 := (φ.weight_eq_neg_one_or_eq_one i).resolve_right fun h ↦ by
      have := i.property
      linarith
    rw [← hS, φ.coord_negativeExtend_of_weight_neg, hw] at hi
    linarith
  have := pow_le_pow_left₀ (norm_nonneg c) hle 2
  rw [Real.sq_sqrt hS0] at this
  linarith

variable {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {k l : ℕ}
  {hX : IsAdaptedPseudoGradient (⇑f) X} [NeZero (finrank ℝ E)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [CompactSpace M] in
/-- The local ground state at the centre of an isometric Morse chart, in the form used for the
parametrization of its unstable manifold. -/
private theorem exists_groundState (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (hkl : k + l = finrank ℝ E) {x : M} (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k)
    {φ : MorseChart E f x} (hφ : IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E) (φ.euclideanChart φ.euclideanCoord))
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ (g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : SmoothForm 𝓘(ℝ, E) M ℝ k), ∃ N ∈ 𝓝 x,
      g x = 0 ∧ (∀ y ∈ N, y ≠ x → 0 < g y) ∧
      (∀ t, 0 ≤ t → ∀ y ∈ N, (wittenLaplacian o f t hkl (expSMulEquiv k g (-t) β)).val y = 0) ∧
      ∀ (u : W → M) (w : Basis (Fin k) ℝ W) (c : ℝ), MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, E) u 0 →
        u 0 = x → 0 < c → (∀ᶠ y in 𝓝 0, f (u y) ≤ f x - c * ‖y‖ ^ 2) →
        mpullback 𝓘(ℝ, W) 𝓘(ℝ, E) u β.val 0 w ≠ 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) = finrank ℝ E) :=
    ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  have hb (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : b.toBasis.equivFunL y = y.ofLp := by
    ext i
    simp [b]
  obtain ⟨U, φ', h0, hφ₁, hφ₂, ho, hf, -, hφ0⟩ := hφ.exists_isOrientationPreservingAt
    (φ.isOpenEmbedding_euclideanChart _) o b.toBasis.orientation b (g := f) (a := φ.weight)
    (f₀ := f x) (φ.zero_mem_euclideanChartDomain _) fun y ↦ by
      rw [φ.eq_quadratic_euclideanChart, sub_zero, hb]
  rw [φ.euclideanChart_zero] at hφ0
  have hcard : (Finset.univ.filter fun i ↦ φ.weight i < 0).card = k := by
    rw [← hk, ← φ.ncard_weight_neg, ← Set.ncard_coe_finset]
    simp
  have h := hφ₁.exists_wittenLaplacian_expSMulEquiv_neg_eq_zero hφ₂ o _ ho b h0 hf (fun i ↦ by
    rcases φ.weight_eq_neg_one_or_eq_one i with h | h <;> simp [h]) hcard hkl W
  rwa [hφ0] at h

omit [NeZero (finrank ℝ E)] in
/-- A local solution of the Witten Laplace equation can be cut off near `x`, inside a given
neighbourhood `N'`, so that the equation holds wherever `g` is less than some constant. -/
private theorem exists_cutoff_wittenLaplacian_eq_zero {m : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin m)) (hkl : k + l = m) {x : M}
    {g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {β : SmoothForm 𝓘(ℝ, E) M ℝ k} {N N' : Set M} (hN : N ∈ 𝓝 x)
    (hN' : N' ∈ 𝓝 x) (hgN : ∀ y ∈ N, y ≠ x → 0 < g y)
    (hΔ : ∀ t, 0 ≤ t → ∀ y ∈ N, (wittenLaplacian o f t hkl (expSMulEquiv k g (-t) β)).val y = 0) :
    ∃ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (c : ℝ), 0 < c ∧ (∀ y, 0 ≤ ρ y) ∧ ρ x = 1 ∧
      (∀ y, ρ y ≠ 0 → y ∈ N') ∧ ∀ t, 0 ≤ t → ∀ y, g y < c →
        (wittenLaplacian o f t hkl
          (expSMulEquiv k g (-t) (SmoothForm.funSMulₗ ρ β))).val y = 0 := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1
    (inter_mem hN hN')
  let ρ' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  obtain ⟨V, hV1, hVo, hxV⟩ := eventually_nhds_iff.1
    (ρ.eventuallyEq_one.and (eventually_mem_nhds_iff.2 hN))
  -- On the rest of the support of the cutoff, `g` is bounded below.
  obtain ⟨c, hc, hcg⟩ := ((isClosed_tsupport ρ).isCompact.diff hVo).exists_forall_le'
    (f := g) g.contMDiff.continuous.continuousOn (a := 0) fun y hy ↦
      hgN y (hρ hy.1).1 fun he ↦ hy.2 (he ▸ hxV)
  refine ⟨ρ', c, hc, fun _ ↦ ρ.nonneg, ρ.eq_one, fun y hy ↦ (hρ (subset_tsupport _ hy)).2,
    fun t ht y hy ↦ ?_⟩
  by_cases hyρ : y ∈ tsupport ρ
  · -- Near `y` the cutoff is `1`.
    have hyV : y ∈ V := by
      by_contra hyV
      exact absurd (hcg y ⟨hyρ, hyV⟩) (not_le.2 hy)
    rw [wittenLaplacian_apply_eq_of_eventually_eq o f t hkl (β := expSMulEquiv k g (-t) β)]
    · exact hΔ t ht y (mem_of_mem_nhds (hV1 y hyV).2)
    · filter_upwards [hVo.mem_nhds hyV] with z hz
      have : ρ' z = 1 := (hV1 z hz).1
      simp [coe_expSMulEquiv, SmoothForm.coe_funSMulₗ, this]
  · rw [wittenLaplacian_apply_eq_of_eventually_eq o f t hkl (β := 0)]
    · simp
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hyρ] with z hz
      have : ρ' z = 0 := hz
      simp [coe_expSMulEquiv, SmoothForm.coe_funSMulₗ, this]

omit [NeZero (finrank ℝ E)] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- The integral of `e^{t f} e^{-t g} ρ β` over the unstable manifold of a critical point `x` decays
at most like `e^{-η t} e^{t f(x)}`, for every `η > 0`, if `g` vanishes at `x` and the cutoff `ρ` is
supported where the pullback of `β` has a constant sign. -/
private theorem exists_pos_forall_mul_exp_neg_le_abs_unstableIntegral {x : M}
    {φ : MorseChart E f x} (hu : ContMDiff 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) ∞
      (hX.unstableParam φ)) (hu0 : hX.unstableParam φ 0 = x)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k) (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ))
    {g ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hg : g x = 0) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ρ x = 1)
    {β : SmoothForm 𝓘(ℝ, E) M ℝ k} {F : ({i // φ.weight i < 0} → ℝ) → ℝ} (hF : Continuous F)
    (hFβ : ∀ c, mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ) β.val c b =
      F c) (hF0 : F 0 ≠ 0)
    (hρF : ∀ c, ρ (hX.unstableParam φ c) ≠ 0 → c ∈ Metric.ball 0 1 ∩ {c | 0 < F 0 * F c})
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t → a * Real.exp (-(η * t)) ≤ Real.exp (-(t * f x)) *
      |hX.unstableIntegral o hk
        (expSMulEquiv k f t (expSMulEquiv k g (-t) (SmoothForm.funSMulₗ ρ β))).val| := by
  set u := hX.unstableParam φ
  set e : ({i // φ.weight i < 0} → ℝ) → ℝ := fun c ↦ f x - f (u c) + g (u c)
  have he : Continuous e := (continuous_const.sub (f.contMDiff.continuous.comp hu.continuous)).add
    (g.contMDiff.continuous.comp hu.continuous)
  have hρu : Continuous fun c ↦ ρ (u c) := ρ.contMDiff.continuous.comp hu.continuous
  obtain ⟨a, ha, hat⟩ := exists_pos_forall_mul_exp_neg_le_integral b.addHaar
    (G := fun c ↦ F 0 * (ρ (u c) * F c)) (e := e)
    (continuous_const.mul (hρu.mul hF))
    (.of_support_subset_isCompact (isCompact_closedBall 0 1) fun c hc ↦
      Metric.ball_subset_closedBall (hρF c fun h0 ↦ hc (by simp [h0])).1)
    (fun c ↦ by
      by_cases hc : ρ (u c) = 0
      · simp [hc]
      · rw [mul_left_comm]
        exact mul_nonneg (hρ0 _) (hρF c hc).2.le)
    (by simpa [hu0, hρ1] using mul_self_pos.2 hF0) he (by simp [e, hu0, hg]) hη
  refine ⟨a / |F 0|, div_pos ha (abs_pos.2 hF0), fun t ht ↦ ?_⟩
  have hval (c) : mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) u
      (expSMulEquiv k f t (expSMulEquiv k g (-t) (SmoothForm.funSMulₗ ρ β))).val c b =
        Real.exp (t * f x) * (Real.exp (-(t * e c)) * (ρ (u c) * F c)) := by
    refine (mpullback_apply u _ c b).trans ?_
    have h1 : β.val (u c) (fun i ↦
        mfderiv 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) u c (b i)) = F c :=
      (mpullback_apply u β.val c b).symm.trans (hFβ c)
    have h2 : Real.exp (t * f x) * Real.exp (-(t * e c)) =
        Real.exp (t * f (u c)) * Real.exp (-t * g (u c)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [e]
      ring
    rw [← mul_assoc, h2, coe_expSMulEquiv, coe_expSMulEquiv, SmoothForm.coe_funSMulₗ, mul_assoc]
    exact congrArg (fun r : ℝ ↦ Real.exp (t * f (u c)) * (Real.exp (-t * g (u c)) *
      (ρ (u c) * r))) h1
  rw [abs_unstableIntegral _ b, integral_congr_ae (.of_forall hval), integral_const_mul, abs_mul,
    Real.abs_exp, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    div_mul_eq_mul_div, div_le_iff₀ (abs_pos.2 hF0), ← abs_mul, ← integral_mul_const]
  refine (hat t ht).trans (le_trans (le_of_eq ?_) (le_abs_self _))
  exact integral_congr_ae (.of_forall fun c ↦ by dsimp only; ring)

/-- **The cut-off ground state at a critical point and its Witten integrals.** Let `f` be a Morse
function on a compact oriented Riemannian manifold with a Morse–Smale adapted pseudo-gradient, and
`p` a critical point of index `k` with an isometric Morse chart. There are smooth functions `g` and
smooth `k`-forms `β` on `M`, and `c > 0`, such that, for the forms `ψ_t = e^{-t g} β`:

* `Δ_t ψ_t` vanishes where `g < c`, for every `t ≥ 0`;
* `β` vanishes on the unstable manifolds of the other critical points of index `k`;
* for every `η > 0` there is `a > 0` such that the integral of `e^{t f} ψ_t` over the unstable
  manifold of `p` has absolute value at least `a e^{-η t} e^{t f(p)}`, for every `t ≥ 0`. -/
theorem IsMorseSmale.exists_quasimode (h : hX.IsMorseSmale) (𝔬 : MorseOrientation (⇑f) X)
    (hf : IsMorse 𝓘(ℝ, E) f) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (hkl : k + l = finrank ℝ E)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k})
    {φ : MorseChart E f p.val.val} (hφ : IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) 𝓘(ℝ, E) (φ.euclideanChart φ.euclideanCoord)) :
    ∃ (g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : SmoothForm 𝓘(ℝ, E) M ℝ k) (c : ℝ), 0 < c ∧
      (∀ t, 0 ≤ t → ∀ x, g x < c →
        (wittenLaplacian o f t hkl (expSMulEquiv k g (-t) β)).val x = 0) ∧
      (∀ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k}, q ≠ p →
        ∀ y ∈ hX.flow.unstableSet q.val.val, β.val y = 0) ∧
      ∀ η, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t →
        a * Real.exp (-(η * t)) ≤ Real.exp (-(t * f p.val.val)) *
          |hX.unstableIntegral (𝔬.orientation p) p.property
            (expSMulEquiv k f t (expSMulEquiv k g (-t) β)).val| := by
  set u := hX.unstableParam (𝔬.chart p)
  have hφ𝔬 := 𝔬.coord_mfderiv_chart p
  have hemb := hX.isSmoothEmbedding_unstableParam hφ𝔬 hf
  have hu : ContMDiff _ 𝓘(ℝ, E) ∞ u := hemb.isImmersion.contMDiff
  have hu0 : u 0 = p.val.val := hX.unstableParam_zero hφ𝔬
  obtain ⟨g, β, N, hN, hg0, hgN, hΔ, hpos⟩ := exists_groundState o hkl p.property hφ
    ({i // (𝔬.chart p).weight i < 0} → ℝ)
  let b := finBasisOfFinrankEq ℝ ({i // (𝔬.chart p).weight i < 0} → ℝ)
    ((𝔬.chart p).finrank_negativeWeight_fun.trans p.property)
  -- The coefficient `F` of the pullback of the ground state does not vanish near `0`.
  set F : ({i // (𝔬.chart p).weight i < 0} → ℝ) → ℝ := fun c ↦
    mpullback 𝓘(ℝ, {i // (𝔬.chart p).weight i < 0} → ℝ) 𝓘(ℝ, E) u β.val c b
  have hF : Continuous F :=
    (β.isSmoothForm.of_le (by simp)).continuous_mpullback_apply (hu.of_le (by simp)) b
  have hF0 : F 0 ≠ 0 := hpos u b 2⁻¹ (hu.mdifferentiable (by simp) 0) hu0 (by positivity)
    (hX.eventually_apply_unstableParam_le hφ𝔬)
  -- Points of `W^u(p)` near `p` have small parameters.
  obtain ⟨O, hO, hOF⟩ : ∃ O ∈ 𝓝 p.val.val, u ⁻¹' O ⊆ Metric.ball 0 1 ∩ {c | 0 < F 0 * F c} := by
    have hcomap := hemb.isEmbedding.isInducing.nhds_eq_comap 0
    rw [show hX.unstableParam (𝔬.chart p) 0 = p.val.val from hu0] at hcomap
    refine mem_comap.1 ((congrArg (_ ∈ ·) hcomap).mp ?_)
    refine inter_mem (Metric.ball_mem_nhds 0 one_pos)
      ((isOpen_lt continuous_const (continuous_const.mul hF)).mem_nhds ?_)
    exact mul_self_pos.2 hF0
  -- Cut off near `p`, away from the other unstable manifolds of index `k`.
  obtain ⟨ρ, c, hc, hρ0, hρ1, hρ, hΔρ⟩ := exists_cutoff_wittenLaplacian_eq_zero o hkl hN
    (inter_mem hO (h.compl_iUnion_unstableSet_mem_nhds hf p)) hgN hΔ
  refine ⟨g, SmoothForm.funSMulₗ ρ β, c, hc, hΔρ, fun q hq y hy ↦ ?_, fun η hη ↦ ?_⟩
  · have : ρ y = 0 := by_contra fun hy' ↦ (hρ y hy').2 (mem_biUnion (x := q) hq hy)
    simp [SmoothForm.coe_funSMulₗ, this]
  · exact exists_pos_forall_mul_exp_neg_le_abs_unstableIntegral hu hu0 _ _ b hg0 hρ0 hρ1 hF
      (fun _ ↦ rfl) hF0 (fun c hc ↦ hOF (hρ _ hc).1) hη

end IsAdaptedPseudoGradient

end TauCeti
