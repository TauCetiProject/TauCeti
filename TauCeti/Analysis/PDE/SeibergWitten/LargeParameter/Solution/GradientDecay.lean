/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Decay
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.SolutionGradientBound
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.CanonicalLine
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.ExponentialDecay
import TauCeti.Topology.Order.OrderClosed

/-!
# Decay of the gradient of large-parameter solutions away from the zeros

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure, take a
solution `(χ, θ)` of the Seiberg–Witten equations perturbed by `r ω`, with bounded forcing
(`TauCeti.SeibergWitten.IsLargeParameterSolution`), whose component `P χ` on the canonical line is a
section `α` of a Hermitian line `(L, J_L, ∇^L)`
(`TauCeti.SeibergWitten.IsCanonicalLineInclusion`). Let `∇ᵃ = ∇^L + θ ⊗ J_L`, let `β = χ - P χ` and
let `∇ᴾ` be the connection which `∇ + θ ⊗ J` induces on the image of `P` and its complement.

The estimates of `TauCeti.SeibergWitten.exists_forall_isNearVacuumAt_of_forall_le_dist` give, at
distance at least `R` from the zeros of `α`, `|∇ᵃα|² ≤ r ε` and `|∇ᴾβ|² ≤ ε` with
`ε = C (1 / r + exp (-c √r R))`. Far from the zeros the first bound is of constant size and the
second of size `C / r`. This file improves both, by two powers of `r` and by one power of `r`
respectively: at distance at least `R` from the zeros,

`|∇ᵃα|² + |∇ᴾβ|² ≤ C (1 / r² + r exp (-c √r R))`.

So far from the zeros `|∇ᵃα|` is of size `1 / r`, and `α` is almost covariantly constant.

The proof applies an interior decay estimate for subsolutions to `S = |∇ᵃα|² + |∇ᴾβ|²`. Where the
fields are close to the vacuum, `S ≤ (4 / r) Δ S + K (q / r)²`, where `q` bounds the curvature and
`r` times the distance of the fields to the vacuum
(`TauCeti.SeibergWitten.exists_forall_innerCovariantDerivative_add_le_mul_laplaceBeltrami_add`). By
the exponential decay, `q` can be taken of size `1 + r exp (-c √r R)` on the ball of radius `R / 2`.

## Main results

* `TauCeti.SeibergWitten.exists_forall_innerCovariantDerivative_add_le_of_forall_le_dist`: the decay
  of the gradient.
* `TauCeti.SeibergWitten.exists_forall_innerCovariantDerivative_add_le_of_forall_ne_zero`: the
  bound `C / r²` for solutions without zeros.
* `TauCeti.SeibergWitten.le_of_eventually_le_add_mul_exp_neg`: a bound `a + b exp (-k R)` for all
  large `R`, with `k > 0`, gives the bound `a`. It derives the estimates without zeros from those
  at distance `R`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.4).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Module Metric TauCeti.Manifold CovariantDerivative
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

/-! ### Arithmetic of the decay estimate -/

/-- The two halves of the decay estimate. Here `A r` is the global bound for the gradient `S`, and
`e = exp (-c₁ √r R / 2)`. Either `N (1 + r e) ≤ r` and `S` is bounded by the interior decay
estimate with error `(N (1 + r e) / r)²`, or `e` is bounded below. -/
private theorem le_mul_add_of_le_or {S A N r e e₁ e₂ E : ℝ} (hA : 0 ≤ A) (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hrN : 2 * N ≤ r) (he₀ : 0 ≤ e) (he : e ^ 2 = e₁) (hE₁ : e₁ ≤ E) (hE : e ≤ E) (hE₂ : e₂ ≤ E)
    (hS : S ≤ A * r)
    (h : N * (1 + r * e) ≤ r → S ≤ 2 * (A * r) * e₂ + 2 * (N * (1 + r * e) / r) ^ 2) :
    S ≤ (2 * A * N + 2 * A + 4 * N ^ 2) * (1 / r ^ 2 + r * E) := by
  have hr0 : 0 < r := by linarith
  have hE0 : 0 ≤ E := he₀.trans hE
  have hi : 0 ≤ 1 / r ^ 2 := by positivity
  have he₁ : 0 ≤ e₁ := he ▸ sq_nonneg e
  rcases le_or_gt (N * (1 + r * e)) r with hle | hlt
  · have h₁ : (N * (1 + r * e) / r) ^ 2 ≤ 2 * N ^ 2 * (1 / r ^ 2 + r * E) := by
      calc (N * (1 + r * e) / r) ^ 2 = N ^ 2 * (1 / r + e) ^ 2 := by field_simp
        _ ≤ N ^ 2 * (2 * ((1 / r) ^ 2 + e ^ 2)) := by gcongr; exact add_sq_le
        _ = 2 * N ^ 2 * (1 / r ^ 2 + 1 * e₁) := by rw [he, one_div_pow]; ring
        _ ≤ 2 * N ^ 2 * (1 / r ^ 2 + r * E) := by gcongr
    have h₂ : A * r * e₂ ≤ A * (1 / r ^ 2 + r * E) := by
      rw [mul_assoc]
      gcongr
      exact (mul_le_mul_of_nonneg_left hE₂ hr0.le).trans (le_add_of_nonneg_left hi)
    have h₃ : 0 ≤ 2 * A * N * (1 / r ^ 2 + r * E) := by positivity
    linarith [h hle]
  · -- Now `1 ≤ 2 N e`, so the global bound suffices.
    have h₁ : 1 ≤ 2 * N * e := by
      refine le_of_mul_le_mul_left ?_ hr0
      nlinarith
    calc S ≤ A * r * 1 := by linarith
      _ ≤ A * r * (2 * N * E) := by gcongr; exact h₁.trans (by gcongr)
      _ = 2 * A * N * (r * E) := by ring
      _ ≤ (2 * A * N + 2 * A + 4 * N ^ 2) * (1 / r ^ 2 + r * E) := by
        gcongr
        · nlinarith [sq_nonneg N]
        · exact le_add_of_nonneg_left hi

/-- **Letting the distance go to infinity.** If `s ≤ a + b exp (-k R)` for all large `R`, where
`k > 0`, then `s ≤ a`. -/
theorem le_of_eventually_le_add_mul_exp_neg {s a b k : ℝ} (hk : 0 < k)
    (h : ∀ᶠ R in atTop, s ≤ a + b * Real.exp (-(k * R))) : s ≤ a := by
  have he : Tendsto (fun R ↦ b * Real.exp (-(k * R))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hk)).const_mul b
  exact Filter.Tendsto.le_of_eventually_le_add he h

/-- Taubes's gradient bound `a + r b ≤ C r w₊ + C`, for `a, b ≥ 0` and `w₊ ≤ 1`, gives
`a + b ≤ 2 C r`. -/
private theorem add_le_two_mul_of_add_mul_le {a b s r C : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hb : 0 ≤ b) (h : a + r * b ≤ C * r * max (1 - s ^ 2) 0 + C) : a + b ≤ 2 * C * r := by
  have hw : max (1 - s ^ 2) 0 ≤ 1 := max_le (by linarith [sq_nonneg s]) zero_le_one
  have h₁ : C * r * max (1 - s ^ 2) 0 ≤ C * r * 1 := by gcongr
  nlinarith [le_mul_of_one_le_left hb hr, mul_le_mul_of_nonneg_left hr hC]

/-- **Decay of a function with the coercive inequality of the gradient.** On a closed Riemannian
manifold let `S ≤ A r` be a `C²` function with `S ≤ (4 / r) Δ S + (N (1 + r e) / r)²` on the ball of
radius `R / 2` about `z`, where `e = exp (-c₁ √r R / 2)`, unless `N (1 + r e) > r`. Then
`S ≤ C (1 / r² + r exp (-c √r R))` at `z`, for constants `C` and `c` which depend on `A`, `N` and
`c₁`, but not on `r`, `S`, `z` or `R`. -/
private theorem exists_forall_le_of_le_mul_laplaceBeltrami_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
    [I.Boundaryless] [IsRiemannianManifold I M] {A N c₁ : ℝ} (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hc₁ : 0 < c₁) :
    ∃ C > 0, ∃ c' > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ (S : M → ℝ) (z : M) (R : ℝ), ContMDiff I 𝓘(ℝ) 2 S →
      (∀ y, S y ≤ A * r) → (N * (1 + r * Real.exp (-(c₁ / 2 * √r * R))) ≤ r →
        ∀ y ∈ closedBall z (R / 2), S y ≤ 4 / r * laplaceBeltrami I S y +
          (N * (1 + r * Real.exp (-(c₁ / 2 * √r * R))) / r) ^ 2) →
      S z ≤ C * (1 / r ^ 2 + r * Real.exp (-(c' * √r * R))) := by
  obtain ⟨c₂, hc₂, h₀, hh₀, hdecay⟩ :=
    exists_forall_le_mul_exp_neg_add_of_le_sq_mul_laplaceBeltrami I M
  refine ⟨2 * A * N + 2 * A + 4 * N ^ 2, by positivity, min (c₁ / 2) (c₂ / 4), by positivity,
    max 1 (max (2 * N) ((2 / h₀) ^ 2)), le_max_left _ _, fun r hr S z R hSs hS hcoer ↦ ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨hr1, hrN, hrh⟩ := hr
  have hr0 : 0 < r := by linarith
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  rcases lt_or_ge R 0 with hR0 | hR0
  · -- For `R < 0` the exponential is at least `1`.
    have hE : 1 ≤ Real.exp (-(min (c₁ / 2) (c₂ / 4) * √r * R)) := by
      rw [Real.one_le_exp_iff, ← mul_neg]
      have : 0 < -R := by linarith
      positivity
    calc S z ≤ A * (r * 1) := by simpa using hS z
      _ ≤ (2 * A * N + 2 * A + 4 * N ^ 2) * (1 / r ^ 2 + r * _) := by
        gcongr
        · nlinarith [sq_nonneg N]
        · exact (mul_le_mul_of_nonneg_left hE hr0.le).trans (le_add_of_nonneg_left (by positivity))
  have hmono {a : ℝ} (ha : min (c₁ / 2) (c₂ / 4) ≤ a) :
      Real.exp (-(a * √r * R)) ≤ Real.exp (-(min (c₁ / 2) (c₂ / 4) * √r * R)) := by
    rw [Real.exp_le_exp, mul_assoc, mul_assoc]
    gcongr
  refine le_mul_add_of_le_or (e := Real.exp (-(c₁ / 2 * √r * R)))
    (e₂ := Real.exp (-(c₂ / 4 * √r * R))) (by positivity) hN hr1 hrN (Real.exp_pos _).le
    (by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring) (hmono (a := c₁) ?_)
    (hmono (min_le_left _ _)) (hmono (min_le_right _ _)) (hS z) fun hle ↦ ?_
  · exact (min_le_left _ _).trans (by linarith)
  set e := Real.exp (-(c₁ / 2 * √r * R))
  have h := hdecay S z (2 / √r) (R / 2) (A * r) ((N * (1 + r * e) / r) ^ 2) (by positivity) ?_
    (by positivity) (by positivity) (by positivity) (fun y _ ↦ hSs y) (fun y _ ↦ hS y)
    fun y hy _ ↦ ?_
  · rwa [show c₂ * (R / 2) / (2 / √r) = c₂ / 4 * √r * R by field_simp; ring] at h
  · rw [div_le_comm₀ hsr hh₀]
    exact Real.le_sqrt_of_sq_le hrh
  · rw [show (2 / √r) ^ 2 = 4 / r by rw [div_pow, Real.sq_sqrt hr0.le]; norm_num]
    exact hcoer hle y hy

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : M → Type*} [TopologicalSpace (TotalSpace F L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F L] [VectorBundle ℝ F L] [ContMDiffVectorBundle ∞ F L I]
  [IsContMDiffRiemannianBundle I ∞ F L] {covL : _root_.CovariantDerivative I F L}
  [ContMDiffCovariantDerivative covL ∞] {JL : Π x : M, L x →L[ℝ] L x}

/-- The form `dθ` is the difference of the curvatures of `∇^L + θ ⊗ J_L` and of `∇^L`. -/
private theorem abs_mextDerivₗ_apply_le (hL : covL.IsHermitianLine JL) (θ : SmoothForm I M ℝ 1)
    {x : M} {B C : ℝ}
    (hB :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ‖(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x‖ ≤ B)
    (hC : ∀ u w : TangentSpace I x, |covL.lineCurvatureForm JL x ![u, w]| ≤ C * ‖u‖ * ‖w‖)
    (u w : TangentSpace I x) : |(mextDerivₗ I 1 θ).val x ![u, w]| ≤ (B + C) * ‖u‖ * ‖w‖ := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have hd : (mextDerivₗ I 1 θ).val x =
      (covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x -
        covL.lineCurvatureForm JL x := by
    rw [hL.lineCurvatureForm_addOneForm_smulRightOneForm θ, mextDerivₗ_apply, Pi.add_apply,
      add_sub_cancel_left]
  have h₁ : |(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x ![u, w]| ≤
      B * ‖u‖ * ‖w‖ := by
    simpa [Fin.prod_univ_two, mul_assoc] using
      ContinuousAlternatingMap.le_of_opNorm_le hB ![u, w]
  rw [hd, sub_apply]
  calc _ ≤ B * ‖u‖ * ‖w‖ + C * ‖u‖ * ‖w‖ := (abs_sub _ _).trans (add_le_add h₁ (hC u w))
    _ = (B + C) * ‖u‖ * ‖w‖ := by ring

end Line

attribute [local instance] finiteDimensional_of_finrank_four

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]
  [IsContMDiffRiemannianBundle I ∞ F' L]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V} {covL : _root_.CovariantDerivative I F' L}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}

variable [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M]
  [ContMDiffCovariantDerivative cov ∞]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)
  -- The Hermitian line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hν

variable [ContMDiffCovariantDerivative covL ∞]

/-! ### The coercive inequality near the vacuum -/

omit [IsRiemannianManifold I M] in
/-- **Coercivity of the gradient near the vacuum.** At a point at which the estimates of
`TauCeti.SeibergWitten.IsNearVacuumAt` hold with `ε`, where `K (1 + r ε) ≤ r`, the function
`S = |∇ᴾ(P χ)|² + |∇ᴾ(χ - P χ)|²` satisfies `S ≤ (4 / r) Δ S + (K (1 + r ε) / r)²`. -/
private theorem exists_forall_le_mul_laplaceBeltrami_add_of_isNearVacuumAt {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ K ≥ 1, ∃ r₀ > 0, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      let cov' := (cov.addOneForm (smulRightOneForm θ J)).projected P
      let S : M → ℝ := cov'.innerCovariantDerivative (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) +
        cov'.innerCovariantDerivative (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y))
      ∀ x ε, IsNearVacuumAt (cov.addOneForm (smulRightOneForm θ J))
        (covL.addOneForm (smulRightOneForm θ JL)) P JL j χ α r ε x → 0 ≤ ε →
        K * (1 + r * ε) ≤ r →
        S x ≤ 4 / r * laplaceBeltrami I S x + (K * (1 + r * ε) / r) ^ 2 := by
  have hΩ (x : M) := hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o (hτo x) (hΩω x)
  have hΩ₂ (x : M) :=
    SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
      (hΩω x)
  have hδ := hjo.codifferential_kahlerTwoForm ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω)
  obtain ⟨K, hK, r₀, hr₀, hcoer⟩ :=
    exists_forall_innerCovariantDerivative_add_le_mul_laplaceBeltrami_add o hQ hρ h₂ oM hcov hcomp
      hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hδ hΩω (Fact.out : finrank ℝ U = 4).symm hΩ hΩ₂
      hPκ hΛ
  obtain ⟨C, hC, hCL⟩ := SmoothForm.exists_forall_abs_apply_le
    (⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩ : SmoothForm I M ℝ 2)
  refine ⟨K * (1 + C), one_le_mul_of_one_le_of_one_le hK (by linarith), r₀, hr₀,
    fun r hr θ η χ h α hα hαχ ↦ ?_⟩
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  intro cov' S x ε hx hε hKε
  have hr0 : 0 < r := by linarith
  have hrε : 0 ≤ r * ε := by positivity
  have hq : 1 + r * ε ≤ (1 + C) * (1 + r * ε) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hαn : ‖α x‖ = ‖P x (χ x)‖ := by rw [← hαχ, hν.norm_apply]
  rw [mul_assoc] at hKε
  refine (hcoer r hr θ η χ h.contMDiff h.mem_positiveHalfSpinors h.diracOperator_eq_zero
    h.add_hodgeStar_apply_eq h.abs_apply_le h.abs_derivBilinearTensor_le x (fun v ↦ ?_)
    ((1 + C) * (1 + r * ε)) (by linarith) hKε ?_ ?_ fun u w ↦ ?_).trans ?_
  · -- `∇ᴾ_v (P χ)` is the image of `∇ᵃ_v α`, which lies on the line of `α`.
    rw [← hν.apply_covariantDerivative_eq_projected θ hαχ (hP.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp)) (hα.mdifferentiableAt (by simp))]
    simp only [← hαχ, ← hν.apply_comm, hν.inner_apply_apply, hν.norm_apply]
    exact hL.inner_sq_add_inner_apply_sq_eq_norm_sq_mul_norm_sq _ _
  · rw [← hαn]
    exact (mul_le_mul_of_nonneg_left hx.abs_one_sub_norm_sq_le hr0.le).trans (by linarith)
  · refine le_trans (le_of_sq_le_sq ?_ (by linarith)) hq
    calc (r * ‖χ x - P x (χ x)‖) ^ 2 = r * (r * ‖χ x - P x (χ x)‖ ^ 2) := by ring
      _ ≤ r * ε := by gcongr; exact hx.mul_norm_sub_sq_le
      _ ≤ (1 + r * ε) ^ 2 := by nlinarith
  · refine (abs_mextDerivₗ_apply_le hL θ hx.norm_lineCurvatureForm_le (hCL x) u w).trans ?_
    gcongr
    nlinarith
  · rw [show (K * (1 + C) * (1 + r * ε) / r) ^ 2 = K ^ 2 * ((1 + C) * (1 + r * ε) / r) ^ 2 by ring]
    gcongr
    exact le_self_pow₀ hK two_ne_zero

/-! ### Decay of the gradient -/

/-- **Decay of the gradient of a solution away from the zeros** (Taubes). On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C, c > 0` and `r₀`
such that for `r ≥ r₀`, for every solution `(χ, θ)` with forcing bounded by `Λ` and the section `α`
of the Hermitian line `L` with `ν α = P χ`,

`|∇ᵃα|² + |∇ᴾ(χ - P χ)|² ≤ C (1 / r² + r exp (-c √r R))`

in the Hilbert–Schmidt norms, at every point `z` at distance at least `R` from the zeros of `α`. The
constants do not depend on `r`, on the solution, on `z` or on `R`. -/
theorem exists_forall_innerCovariantDerivative_add_le_of_forall_le_dist {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ c' > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1}
      {η : SmoothForm I M ℝ 2} {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      ∀ z R, (∀ y, α y = 0 → R ≤ dist z y) →
        (covL.addOneForm (smulRightOneForm θ JL)).innerCovariantDerivative α α z +
            ((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
              (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y)) z ≤
          C * (1 / r ^ 2 + r * Real.exp (-(c' * √r * R))) := by
  obtain ⟨K, hK, r₁, -, hcoer⟩ := exists_forall_le_mul_laplaceBeltrami_add_of_isNearVacuumAt o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨C₁, hC₁, c₁, hc₁, r₂, hr₂, hvac⟩ := exists_forall_isNearVacuumAt_of_forall_le_dist o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨C₂, hC₂, r₃, -, hproj⟩ := exists_forall_projected_estimates o hQ hρ h₂ hcov hcomp hcd
    hJs hJp hτo hκc hκJ hjo hω hΩω hP hPadj hPP hPJ hPκ hΛ
  have hN : 1 ≤ K * (1 + C₁) := one_le_mul_of_one_le_of_one_le hK (by linarith)
  obtain ⟨C, hC, c', hc', r₄, -, hdecay⟩ := exists_forall_le_of_le_mul_laplaceBeltrami_add I M
    (by positivity : 0 ≤ 2 * C₂) hN hc₁
  refine ⟨C, hC, c', hc', max (max r₁ r₂) (max r₃ r₄),
    le_max_of_le_left (le_max_of_le_right hr₂), fun r hr θ η χ h α hα hαχ z R hR ↦ ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨⟨hr₁', hr₂'⟩, hr₃', hr₄'⟩ := hr
  have hr1 : 1 ≤ r := hr₂.trans hr₂'
  have hr0 : 0 < r := by linarith
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have := ContMDiffCovariantDerivative.projected (cov := cov.addOneForm (smulRightOneForm θ J)) hP
  have hφ : CMDiff ∞ (T% fun y ↦ P y (χ y)) := hP.clm_bundle_apply h.contMDiff
  have hβ : CMDiff ∞ (T% fun y ↦ χ y - P y (χ y)) := h.contMDiff.sub_section hφ
  rw [hν.innerCovariantDerivative_eq θ hαχ (hP.mdifferentiableAt (by simp))
    (h.contMDiff.mdifferentiableAt (by simp)) (hα.mdifferentiableAt (by simp))]
  replace hcoer := hcoer r hr₁' h hα hαχ
  set cov' := (cov.addOneForm (smulRightOneForm θ J)).projected P
  set S : M → ℝ := cov'.innerCovariantDerivative (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) +
    cov'.innerCovariantDerivative (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y))
  have hSs : ContMDiff I 𝓘(ℝ) 2 S := ((cov'.contMDiff_innerCovariantDerivative hφ hφ).add
    (cov'.contMDiff_innerCovariantDerivative hβ hβ)).of_le (by simp)
  have hS (y : M) : S y ≤ 2 * C₂ * r := by
    obtain ⟨-, -, -, -, hg, -⟩ := hproj r hr₃' h
    exact add_le_two_mul_of_add_mul_le hC₂ hr1 (innerCovariantDerivative_self_nonneg _ _ y)
      (by simpa only [Real.sq_sqrt (innerCovariantDerivative_self_nonneg _ _ y)] using hg y)
  -- The left side is `S z`, since `S` is a sum of functions.
  rw [← Pi.add_apply]
  refine hdecay r hr₄' S z R hSs hS fun hle y hy ↦ ?_
  -- On the ball of radius `R / 2` the zeros are still at distance at least `R / 2`.
  have hy' := hvac r hr₂' h hα hαχ y (R / 2) fun x hx ↦ by
    have := hR x hx
    have := dist_triangle z y x
    have := mem_closedBall'.1 hy
    linarith
  rw [show c₁ * √r * (R / 2) = c₁ / 2 * √r * R by ring] at hy'
  set e := Real.exp (-(c₁ / 2 * √r * R))
  have he : 0 < e := Real.exp_pos _
  have hε : K * (1 + r * (C₁ * (1 / r + e))) ≤ K * (1 + C₁) * (1 + r * e) := by
    have : r * (C₁ * (1 / r + e)) = C₁ * (1 + r * e) := by field_simp
    rw [this, mul_assoc]
    gcongr
    nlinarith [mul_pos hr0 he]
  exact (hcoer y _ hy' (by positivity) (hε.trans hle)).trans (by gcongr)

/-- **The gradient of a solution without zeros.** On a closed symplectic four-manifold with a
compatible metric, for every `Λ ≥ 0` there are constants `C` and `r₀` such that for `r ≥ r₀`, for
every solution `(χ, θ)` with forcing bounded by `Λ` whose canonical component `α` vanishes nowhere,
`|∇ᵃα|² + |∇ᴾ(χ - P χ)|² ≤ C / r²` everywhere, in the Hilbert–Schmidt norms. -/
theorem exists_forall_innerCovariantDerivative_add_le_of_forall_ne_zero {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) → (∀ y, α y ≠ 0) →
      ∀ z, (covL.addOneForm (smulRightOneForm θ JL)).innerCovariantDerivative α α z +
          ((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
            (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y)) z ≤ C / r ^ 2 := by
  obtain ⟨C, hC, c', hc', r₀, hr₀, hdec⟩ :=
    exists_forall_innerCovariantDerivative_add_le_of_forall_le_dist o hQ hρ h₂ hcov hcomp hcd hJs
      hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  refine ⟨C, hC, r₀, hr₀, fun r hr θ η χ h α hα hαχ hne z ↦ ?_⟩
  -- The estimate holds for every `R`; let `R` tend to infinity.
  refine le_of_eventually_le_add_mul_exp_neg (b := C * r) (mul_pos hc' (Real.sqrt_pos.2
    (by linarith))) (.of_forall fun R ↦ ?_)
  exact (hdec r hr h hα hαχ z R fun y hy ↦ absurd hy (hne y)).trans_eq (by ring)

end TauCeti.SeibergWitten
