/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ClosedManifold
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.CoarseAntiSelfDual

/-!
# The refined bound on the anti-self-dual curvature on a closed symplectic four-manifold

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
`j` and the metric they define. Let `χ` be the normalized spinor and `∇ + θ ⊗ J` the connection of a
solution of the Seiberg–Witten equations perturbed by `r ω`, where `∇` is a fixed reference
connection, as in `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.AntiSelfDual`. The form
`F = dθ` is the curvature of the solution up to the fixed curvature of `∇`, which is bounded
independently of `r`. Let `φ = P χ` and `β = χ - P χ` be the components of `χ` on the canonical line
and off it. Taubes's refined bound is

`|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C` on all of `M`,

with `C` independent of `r` and of the solution. The theorem
`TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le` proves it from a
lower and an upper density bound for a measure on `M`. This file removes these two hypotheses on a
symplectic manifold, where the defect energy
`E_r(B) = (r / 4) ∫_B |1 - |χ|²|` has both.

## The argument

1. The bound `r ∫ |1 - |χ|²| ≤ A` gives the coarse bound
   `|F⁻| ≤ (r / (4 √2)) (1 + C / √r) max (1 - |φ|²) 0 + C`
   (`TauCeti.SeibergWitten.`
   `exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_integral_le`).
2. So the closed form `-F`, which is the real curvature form up to the fixed curvature of `∇`,
   satisfies with `|φ|` and `|β|` all of Taubes's coarse estimates
   (`TauCeti.SeibergWitten.IsCoarselyBounded`), and Taubes's monotonicity inequality in Darboux
   charts bounds the defect energy of the balls of radius `σ ≥ c₀ / √r` by a multiple of `σ²`
   (`TauCeti.SeibergWitten.exists_forall_defectMeasure_closedBall_le`).
3. Where `|φ| < 1 / 2`, the growth bound `|φ(x)| ≤ |φ(y)| + Λ √r dist(x, y)` bounds the defect
   energy of the ball of radius `c₀ / √r` below by a multiple of `1 / r`
   (`TauCeti.SeibergWitten.exists_forall_ofReal_div_le_defectMeasure_closedBall`).

## What is assumed

Besides the hypotheses of step 1, the theorem assumes the estimates of a solution which do not
involve `F⁻`: the bound `|χ|² ≤ 1 + Λ / r`, the bound `r |β|² ≤ Λ`, the size of the self-dual part
`F⁺` and of its component along `ω`, and the growth bound for `|φ|`, which is the integrated form of
Taubes's gradient bound `|∇φ| ≤ Λ √r`.

## Main results

* `TauCeti.SeibergWitten.isCoarselyBounded_neg_mextDerivₗ`: the estimates of a solution, in the form
  of Taubes's coarse estimates for the closed form `-dθ`.
* `TauCeti.SeibergWitten.`
  `exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isClosed_kahlerTwoForm`: the
  refined bound on a closed symplectic four-manifold.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Propositions 3.1, 3.2 and 3.4).
-/

public section

noncomputable section

open Bundle CovariantDerivative MeasureTheory Metric Module Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The orthogonal splitting `|χ|² = |P χ|² + |χ - P χ|²` for a field of orthogonal projections. -/
private theorem norm_sq_eq_add_norm_sub_sq {M : Type*} {V : M → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] {P : Π y : M, V y →L[ℝ] V y}
    (hPadj : ∀ x (s t : V x), ⟪P x s, t⟫ = ⟪s, P x t⟫)
    (hPP : ∀ x (s : V x), P x (P x s) = P x s) (χ : Π y : M, V y) (x : M) :
    ‖χ x‖ ^ 2 = ‖P x (χ x)‖ ^ 2 + ‖χ x - P x (χ x)‖ ^ 2 := by
  simpa using (ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x)
    (hPadj x)).norm_sq_eq_add_norm_sq (χ x)

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I ∞ F V]
  {P : Π y : M, V y →L[ℝ] V y} {j : SmoothAlmostComplexStructure I M}
  {o : Manifold.Orientation I M (Fin (2 + 2))}

/-- **The estimates of a solution in the form of Taubes's coarse estimates.** Let `F = dθ`, and let
`φ = P χ` and `β = χ - P χ` be the components of the spinor `χ` for a field `P` of orthogonal
projections. Suppose that the `ω`-component of `F`, `|χ|²`, `|β|²` and `|F⁺|` satisfy the estimates
of a solution at parameter `r > 0` with constant `Λ`, and that `|F⁻|` satisfies the coarse bound
with constant `C`. Then the closed form `-dθ`, which is the real curvature form up to the fixed
curvature of the reference connection, and the functions `|φ|` and `|β|` satisfy
`TauCeti.SeibergWitten.IsCoarselyBounded` with every constant `K ≥ Λ, C`. -/
theorem isCoarselyBounded_neg_mextDerivₗ (hjo : j.IsCompatibleOrientation o)
    (hPadj : ∀ x (s t : V x), ⟪P x s, t⟫ = ⟪s, P x t⟫) (hPP : ∀ x (s : V x), P x (P x s) = P x s)
    {θ : SmoothForm I M ℝ 1} {χ : Π y : M, V y} {r Λ C K : ℝ} (hr : 0 < r) (hΛK : Λ ≤ K)
    (hCK : C ≤ K) (hχ : CMDiff ∞ (T% χ)) (hφ : Continuous fun x ↦ ‖P x (χ x)‖)
    (hω : ∀ x, |alternatingFormInner (TangentSpace I x) 2
      ((j.kahlerTwoForm hjo.inner_apply_apply).val x) ((mextDerivₗ I 1 θ).val x) / 2 +
        r / 8 * (1 - ‖P x (χ x)‖ ^ 2 + ‖χ x - P x (χ x)‖ ^ 2)| ≤ Λ)
    (hχ₁ : ∀ x, ‖χ x‖ ^ 2 ≤ 1 + Λ / r) (hβ : ∀ x, r * ‖χ x - P x (χ x)‖ ^ 2 ≤ Λ)
    (hsd : ∀ x, √(alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart o (mextDerivₗ I 1 θ)).val x)
        ((SmoothForm.selfDualPart o (mextDerivₗ I 1 θ)).val x)) ≤
      r / (4 * √2) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + Λ)
    (hasd : ∀ x, √(alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)
        ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)) ≤
      r / (4 * √2) * (1 + C / √r) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + C) :
    IsCoarselyBounded hjo (-mextDerivₗ I 1 θ) (fun x ↦ ‖P x (χ x)‖)
      (fun x ↦ ‖χ x - P x (χ x)‖) r K := by
  have hsplit := norm_sq_eq_add_norm_sub_sq hPadj hPP χ
  have hχc : Continuous fun x ↦ ‖χ x‖ ^ 2 := ((contMDiff_norm_sq_bundle I ∞ F V).comp hχ).continuous
  refine ⟨?_, hφ, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_neg, neg_eq_zero]
    exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) θ
  · have h : (fun x ↦ ‖χ x - P x (χ x)‖) = fun x ↦ √(‖χ x‖ ^ 2 - ‖P x (χ x)‖ ^ 2) := by
      funext x
      rw [hsplit, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
    rw [h]
    exact (hχc.sub (hφ.pow 2)).sqrt
  · rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, map_neg, norm_norm, norm_norm, ← abs_neg]
    refine (le_of_eq ?_).trans ((hω x).trans hΛK)
    congr 1
    ring
  · rw [norm_norm, norm_norm, ← hsplit]
    exact (hχ₁ x).trans (by gcongr)
  · rw [norm_norm]
    exact (hβ x).trans hΛK
  · simp only [norm_norm, map_neg, SmoothForm.neg_toRoughForm, Pi.neg_apply, LinearMap.neg_apply,
      neg_neg]
    exact (hsd x).trans (by gcongr)
  · simp only [norm_norm, map_neg, SmoothForm.neg_toRoughForm, Pi.neg_apply, LinearMap.neg_apply,
      neg_neg]
    exact (hasd x).trans (by gcongr)

end Pointwise

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J P : Π y : M, V y →L[ℝ] V y}
  {j : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}

/-- **Taubes's refined bound on the anti-self-dual curvature of a closed symplectic four-manifold.**
Let `j` be an almost complex structure on the closed oriented Riemannian four-manifold `M`,
compatible with the metric and the orientation, whose Kähler form `ω` is closed. Let `V`, `∇`, `J`
and `P` be as in
`TauCeti.SeibergWitten.exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le`: a bundle
of Clifford modules with a compatible connection, a parallel complex structure and a field of
orthogonal projections. Then there are constants `C` and `r₀` such that for every `r ≥ r₀` the
following holds. Let `∇' = ∇ + θ ⊗ J`, with `F = dθ`, and let `χ = φ + β`, `φ = P χ`, solve
`D' χ = 0` and `F + ⋆F = (r / 4) σ_χ + ζ`, where `ζ` and `d d* ζ` are bounded by `Λ r`. Suppose that
the vector equation holds up to `Λ |χ|`, that `r ∫ |1 - |χ|²| ≤ A`, and that

* `|⟨ω, F⟩ / 2 + (r / 8) (1 - |φ|² + |β|²)| ≤ Λ`,
* `|χ|² ≤ 1 + Λ / r` and `r |β|² ≤ Λ`,
* `|F⁺| ≤ (r / (4 √2)) max (1 - |φ|²) 0 + Λ`,
* `|φ(x)| ≤ |φ(y)| + Λ √r dist(x, y)`.

Then `|F⁻| ≤ (r / (4 √2)) (1 - |χ|²) + C` on all of `M`. The constants do not depend on `r`, `θ`,
`ζ` and `χ`. No bound on the energy of `χ` in small balls is assumed. -/
theorem exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_isClosed_kahlerTwoForm
    (hjo : j.IsCompatibleOrientation o) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
    (hcov : cov.IsMetricCompatible)
    (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
    (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
      MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
    (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
    (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hJJ : ∀ x (s : V x), J x (J x s) = -s)
    (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    (hPadj : ∀ x (s t : V x), ⟪P x s, t⟫ = ⟪s, P x t⟫) (hPP : ∀ x (s : V x), P x (P x s) = P x s)
    {A Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, r₀ ≤ r →
      ∀ (θ : SmoothForm I M ℝ 1) (ζ : SmoothForm I M ℝ 2) (χ : Π y : M, V y),
      CMDiff ∞ (T% χ) →
      (∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) →
      (∀ x (u w : TangentSpace I x),
        (mextDerivₗ I 1 θ + SmoothForm.hodgeStar o rfl (mextDerivₗ I 1 θ)).val x ![u, w] =
          r / 4 * cliffordTwoForm c J χ x u w + ζ.val x ![u, w]) →
      (∀ x (u w : TangentSpace I x), |ζ.val x ![u, w]| ≤ Λ * r * ‖u‖ * ‖w‖) →
      (∀ x (u w : TangentSpace I x),
        |(mextDerivₗ I 1 (SmoothForm.codifferential o rfl ζ)).val x ![u, w]| ≤
          Λ * r * ‖u‖ * ‖w‖) →
      (haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
       ∀ x, ‖(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) χ x +
          (r / 4 * (‖χ x‖ ^ 2 - 1)) • χ x + (r / 2) • (χ x - P x (χ x))‖ ≤ Λ * ‖χ x‖) →
      r * ∫ x, |1 - ‖χ x‖ ^ 2| ∂riemannianVolume I M ≤ A →
      (∀ x, |alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) ((mextDerivₗ I 1 θ).val x) / 2 +
          r / 8 * (1 - ‖P x (χ x)‖ ^ 2 + ‖χ x - P x (χ x)‖ ^ 2)| ≤ Λ) →
      (∀ x, ‖χ x‖ ^ 2 ≤ 1 + Λ / r) → (∀ x, r * ‖χ x - P x (χ x)‖ ^ 2 ≤ Λ) →
      (∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.selfDualPart o (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.selfDualPart o (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * max (1 - ‖P x (χ x)‖ ^ 2) 0 + Λ) →
      (∀ x y, ‖P x (χ x)‖ ≤ ‖P y (χ y)‖ + Λ * √r * dist x y) →
      ∀ x, √(alternatingFormInner (TangentSpace I x) 2
          ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)
          ((SmoothForm.antiSelfDualPart o (mextDerivₗ I 1 θ)).val x)) ≤
        r / (4 * √2) * (1 - ‖χ x‖ ^ 2) + C := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x ↦ isEmptyElim x⟩
  obtain ⟨C₁, hC₁, r₁, hr₁, hcoarse⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le_of_integral_le o hcov hcomp hcd
      hskew hcl hJskew hJJ hJc hJs hJp hPadj hPP (A := A) hΛ
  -- One constant for all coarse estimates.
  set K := Λ + C₁
  have hK : 0 ≤ K := by positivity
  obtain ⟨c₀, hc₀, c₁, hc₁, r₂, hr₂, hlow⟩ :=
    exists_forall_ofReal_div_le_defectMeasure_closedBall I M (G := ℝ) (G' := ℝ)
      (o.fact_finrank_tangentSpace x₀).out hK (s₀ := 1 / 4) (by norm_num)
  obtain ⟨b, hb, hup⟩ := exists_forall_defectMeasure_closedBall_le (G := ℝ) (G' := ℝ) hjo hω hK
    (abs_nonneg A) hc₀
  obtain ⟨C, hC, r₃, -, hrefined⟩ :=
    exists_forall_sqrt_alternatingFormInner_antiSelfDualPart_le o hcov hcomp hcd hskew hcl hJskew
      hJJ hJc hJs hJp hPadj hPP hc₁ hb.le hc₀ one_pos one_half_pos hΛ
  refine ⟨C, hC, max (max r₁ r₂) (max r₃ Λ), lt_max_of_lt_left (lt_max_of_lt_left hr₁),
    fun r hr θ ζ χ hχ hD hF hζ hdζ hW hint hωF hχ₁ hβ hsd hlip ↦ ?_⟩
  obtain ⟨⟨hr₁', hr₂'⟩, hr₃', hrΛ⟩ := by simpa only [max_le_iff] using hr
  have hr1 : 1 ≤ r := hr₂.trans hr₂'
  have hr0 : 0 < r := by linarith
  have hχ₂ (x : M) : ‖χ x‖ ^ 2 ≤ 2 := by
    linarith [hχ₁ x, (div_le_one hr0).2 hrΛ]
  have hφ : Continuous fun x ↦ ‖P x (χ x)‖ := by
    refine (LipschitzWith.of_le_add_mul (Real.toNNReal (Λ * √r)) fun x y ↦ ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hlip x y
  have hcb := isCoarselyBounded_neg_mextDerivₗ hjo hPadj hPP hr0 (by linarith : Λ ≤ K)
    (by linarith : C₁ ≤ K) hχ hφ hωF hχ₁ hβ hsd
    (hcoarse r hr₁' θ ζ χ hχ hD hF hζ hdζ hχ₂ hW hint)
  refine hrefined r hr₃' θ ζ χ (defectMeasure (riemannianVolume I M) r (fun x ↦ ‖P x (χ x)‖)
    fun x ↦ ‖χ x - P x (χ x)‖) hχ hD hF hζ hdζ hχ₂ hW (fun x hx ↦ ?_) fun x σ hσ _ ↦ ?_
  · refine hlow r hr₂' _ _ x ?_ (fun y ↦ ?_) hcb.mul_norm_sq_le
    · rw [norm_norm]
      nlinarith [norm_nonneg (P x (χ x))]
    · rw [norm_norm, norm_norm]
      refine (hlip y x).trans ?_
      gcongr
      linarith
  · refine hup r hr1 _ _ _ hcb ?_ x σ hσ
    have hd (y : M) : 1 - ‖P y (χ y)‖ ^ 2 - ‖χ y - P y (χ y)‖ ^ 2 = 1 - ‖χ y‖ ^ 2 := by
      rw [norm_sq_eq_add_norm_sub_sq hPadj hPP χ y]
      ring
    refine (defectMeasure_le_ofReal_of_mul_setIntegral_abs_le hr0.le ?_ (A := A) ?_).trans
      (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self A, abs_nonneg A]))
    · exact (((continuous_const.sub (hcb.continuous_left.norm.pow 2)).sub
        (hcb.continuous_right.norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
    · simpa only [norm_norm, hd, setIntegral_univ] using hint

end Global

end TauCeti.SeibergWitten
