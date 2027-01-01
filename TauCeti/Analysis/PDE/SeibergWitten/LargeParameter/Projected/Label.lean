/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.AreaBound
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ProductRule

/-!
# The projected Seiberg–Witten equations on a label: energy bound and rigidity

On a symplectic four-manifold `(M, ω)` Taubes writes a solution of the Seiberg–Witten equations
with parameter `r` on the twist `s_ω ⊗ E` of the canonical `Spinᶜ` structure as `√r χ` with
`χ = u₀ ⊗ α + β`, where `u₀` is the canonical spinor, `α` a section of the line `E`, the label, and
`β` a section of the complement `K⁻¹ E` of `u₀ ⊗ E`. This file proves that at large `r` the energy
of a solution is bounded by the area of the label, and that a label of nonpositive area has only the
vacuum solution `β = 0`, `|α| = 1`, `∇_a α = 0`, in the abstract setting of vector bundles with
connections.

**The setting.** `S`, `L` and `V` are bundles over a Riemannian manifold `M` with connections `∇^S`,
`∇^L` and `∇`, with `∇` metric, and `T_x : S x × L x → V x` is a smooth parallel family of bilinear
maps, written `s ⊗ z`: this is the identification of the half-spinors of `s_ω ⊗ E` with `S ⊗ E`.
It satisfies `|s ⊗ z| ≤ |s| |z|`, and `u` is a section of `S` with `|u ⊗ z| = |z|`.

**The inequality for `β`.** Suppose that `χ = u ⊗ α + β`, with `β` orthogonal to `u ⊗ L`, solves

`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`

and that `(∇*∇u) ⊗ α + R (u ⊗ α) = 0`, as when `u` is the canonical spinor and `R` the curvature
term of the canonical connection. By the Leibniz rule
`∇*∇(u ⊗ α) = (∇*∇u) ⊗ α - 2 ∑ᵢ ∇_{eᵢ} u ⊗ ∇_{eᵢ} α + u ⊗ ∇*∇α`
(`CovariantDerivative.roughLaplacian_of_bilinear`), whose last term is orthogonal to `β`, the
equation paired with `β` is

`⟪∇*∇β, β⟫ + (r / 4) (|α|² + |β|² + 1) |β|² + ⟪R β, β⟫ = 2 ∑ᵢ ⟪∇_{eᵢ} u ⊗ ∇_{eᵢ} α, β⟫`

with no term in `α` alone. So `-Δ|β|² / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|²` is at most
`(2 n c₀ + K) |β| (|∇α| + |β|)`, for bounds `|∇u| ≤ c₀` and `|R| ≤ K` and `n = dim M`. For the
trivial line see `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.TrivialLine`.

**The energy bound and rigidity.** With the bound `|∂bar α| ≤ |∇β|` and the contracted curvature
equation, the inequality bounds `∫ |∇α|² + (r / 2) ∫ (1 - |α|²)²` and
`r (∫ |∇β|² + (r / 8) ∫ |β|²)` by multiples of the area of `L`
(`TauCeti.SeibergWitten.integral_innerCovariantDerivative_add_le_of_norm_covariantDBar_le`). When
the area is nonpositive, the energy vanishes, and the solution is the vacuum.

## Main results

* `TauCeti.SeibergWitten.inner_roughLaplacian_add_eq_two_mul_sum_of_bilinear`: the vector
  equation paired with `β`.
* `TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_of_bilinear`: the
  inequality for `|β|²`.
* `TauCeti.SeibergWitten.integral_innerCovariantDerivative_add_le_of_bilinear`: the energy bounds
  on a Hermitian line of area at most `A`.
* `TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_bilinear`: rigidity on a Hermitian line
  of nonpositive area.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle CovariantDerivative MeasureTheory Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {S : M → Type*} [TopologicalSpace (TotalSpace F₁ S)]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, NormedSpace ℝ (S x)]
  [FiberBundle F₁ S] [VectorBundle ℝ F₁ S]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {covS : _root_.CovariantDerivative I F₁ S} [ContMDiffCovariantDerivative covS ∞]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {r c₀ c K K₁ 𝒜 : ℝ}

section Inequality

variable {L : M → Type*} [TopologicalSpace (TotalSpace F₂ L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, NormedSpace ℝ (L x)]
  [FiberBundle F₂ L] [VectorBundle ℝ F₂ L]
  {covL : _root_.CovariantDerivative I F₂ L} [ContMDiffCovariantDerivative covL ∞]
  {T : Π x : M, S x →ₗ[ℝ] L x →ₗ[ℝ] V x}
  (hT : ∀ {s : Π x : M, S x} {t : Π x : M, L x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
    CMDiff ∞ (T% fun y ↦ T y (s y) (t y)))
  (hTcov : ∀ {s : Π x : M, S x} {t : Π x : M, L x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
    ∀ x v, cov (fun y ↦ T y (s y) (t y)) x v = T x (covS s x v) (t x) + T x (s x) (covL t x v))
  {u : Π x : M, S x} {α : Π x : M, L x} {β : Π x : M, V x}

include hT hTcov in
/-- **The vector equation on a twist, paired with `β`.** Let `T`, written `s ⊗ z`, be a smooth
parallel family of bilinear maps `S x × L x → V x`, and let `u`, `α`, `β` be smooth sections of
`S`, `L` and `V` with `|u ⊗ z| = |z|` and `u ⊗ z ⟂ β` at `x` for every `z`. If
`(∇*∇u) ⊗ α + R (u ⊗ α) = 0` and `χ = u ⊗ α + β` solves Taubes's vector equation
`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0` at `x`, then for every orthonormal basis `eᵢ`
of `T_x M`

`⟪∇*∇β, β⟫ + (r / 4) (|α|² + |β|² + 1) |β|² + ⟪R β, β⟫ = 2 ∑ᵢ ⟪∇_{eᵢ} u ⊗ ∇_{eᵢ} α, β⟫`.

The rough Laplacians are built with the Levi-Civita connection. -/
theorem inner_roughLaplacian_add_eq_two_mul_sum_of_bilinear
    (hu : CMDiff ∞ (T% u)) (hα : CMDiff ∞ (T% α)) (hβ : CMDiff ∞ (T% β)) {x : M}
    {R : V x →L[ℝ] V x} (hTu : ‖T x (u x) (α x)‖ = ‖α x‖) (huβ : ∀ z, ⟪T x (u x) z, β x⟫ = 0)
    (hcan : T x (covS.roughLaplacian (leviCivitaConnection I M) u x) (α x) +
      R (T x (u x) (α x)) = 0)
    (heq : cov.roughLaplacian (leviCivitaConnection I M) (fun y ↦ T y (u y) (α y) + β y) x +
        (r / 4 * (‖T x (u x) (α x) + β x‖ ^ 2 - 1)) • (T x (u x) (α x) + β x) +
          (r / 2) • β x + R (T x (u x) (α x) + β x) = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ⟪cov.roughLaplacian (leviCivitaConnection I M) β x, β x⟫ +
        r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 + ⟪R (β x), β x⟫ =
      2 * ∑ i, ⟪T x (covS u x (b i)) (covL α x (b i)), β x⟫ := by
  have hnorm : ‖T x (u x) (α x) + β x‖ ^ 2 = ‖α x‖ ^ 2 + ‖β x‖ ^ 2 := by
    rw [norm_add_sq_real, huβ, hTu]
    ring
  have hsum : (fun y ↦ T y (u y) (α y) + β y) = (fun y ↦ T y (u y) (α y)) + β := rfl
  have hpair := congrArg (⟪·, β x⟫) heq
  rw [hsum, roughLaplacian_add _ _ (hT hu hα) hβ,
    roughLaplacian_of_bilinear covS covL cov _ hT hTcov hu hα x b, hnorm] at hpair
  have hA := congrArg (⟪·, β x⟫) hcan
  simp only [map_add, inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left, huβ,
    sum_inner, real_inner_self_eq_norm_sq] at hpair hA
  linear_combination hpair - hA

include hT hTcov in
/-- **The Weitzenböck inequality for `β` on a twist.** In the setting of
`TauCeti.SeibergWitten.inner_roughLaplacian_add_eq_two_mul_sum_of_bilinear`, with `∇` metric
and `|s ⊗ z| ≤ |s| |z|` at `x`, suppose that `|∇u| ≤ c₀` and `|R| ≤ K` at `x`. Then

`-Δ|β|² / 2 + |∇β|²_HS + (r / 4) (|α|² + |β|² + 1) |β|² ≤ (2 n c₀ + K) |β| (|∇α| + |β|)`

at `x`, with `n = dim M`, where `|∇β|²_HS` is the squared Hilbert–Schmidt norm and `|∇α|` the
operator norm. The right side has no term in `α` alone. -/
theorem neg_laplaceBeltrami_norm_sq_div_two_add_le_of_bilinear
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
    (hcov : cov.IsMetricCompatible)
    (hu : CMDiff ∞ (T% u)) (hα : CMDiff ∞ (T% α)) (hβ : CMDiff ∞ (T% β)) {x : M}
    {R : V x →L[ℝ] V x} (hTn : ∀ s z, ‖T x s z‖ ≤ ‖s‖ * ‖z‖)
    (hTu : ‖T x (u x) (α x)‖ = ‖α x‖) (huβ : ∀ z, ⟪T x (u x) z, β x⟫ = 0)
    (hc₀ : ‖covS u x‖ ≤ c₀) (hR : ‖R‖ ≤ K)
    (hcan : T x (covS.roughLaplacian (leviCivitaConnection I M) u x) (α x) +
      R (T x (u x) (α x)) = 0)
    (heq : cov.roughLaplacian (leviCivitaConnection I M) (fun y ↦ T y (u y) (α y) + β y) x +
        (r / 4 * (‖T x (u x) (α x) + β x‖ ^ 2 - 1)) • (T x (u x) (α x) + β x) +
          (r / 2) • β x + R (T x (u x) (α x) + β x) = 0) :
    -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + cov.innerCovariantDerivative β β x +
        r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
      (2 * finrank ℝ E * c₀ + K) * ‖β x‖ * (‖covL α x‖ + ‖β x‖) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- `-Δ|β|² / 2 + |∇β|²_HS = ⟪∇*∇β, β⟫`.
  have hΔ := hcov.laplaceBeltrami_norm_sq hβ x b
  have hHS : cov.innerCovariantDerivative β β x = ∑ i, ‖cov β x (b i)‖ ^ 2 := by
    simp only [innerCovariantDerivative_eq_sum _ β β x b, real_inner_self_eq_norm_sq]
  have hA := inner_roughLaplacian_add_eq_two_mul_sum_of_bilinear hT hTcov hu hα hβ hTu huβ
    hcan heq b
  have hc₀' : 0 ≤ c₀ := (covS u x).opNorm_nonneg.trans hc₀
  have hα₀ : 0 ≤ ‖covL α x‖ := (covL α x).opNorm_nonneg
  have hterm (i : Fin (finrank ℝ (TangentSpace I x))) :
      ⟪T x (covS u x (b i)) (covL α x (b i)), β x⟫ ≤ c₀ * ‖covL α x‖ * ‖β x‖ := by
    have h₁ : ‖covS u x (b i)‖ ≤ c₀ :=
      ((covS u x).unit_le_opNorm _ (b.orthonormal.1 i).le).trans hc₀
    have h₂ : ‖covL α x (b i)‖ ≤ ‖covL α x‖ :=
      (covL α x).unit_le_opNorm _ (b.orthonormal.1 i).le
    exact (real_inner_le_norm _ _).trans (by gcongr; exact (hTn _ _).trans (by gcongr))
  have hsum : ∑ i, ⟪T x (covS u x (b i)) (covL α x (b i)), β x⟫ ≤
      finrank ℝ E * (c₀ * ‖covL α x‖ * ‖β x‖) := by
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    simp
  -- The zeroth-order term: `-⟪R β, β⟫ ≤ K |β|²`.
  have hRβ : -⟪R (β x), β x⟫ ≤ K * ‖β x‖ ^ 2 := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [sq, ← mul_assoc]
    gcongr
    exact R.le_of_opNorm_le hR _
  have hK : 0 ≤ K := (norm_nonneg _).trans hR
  nlinarith [mul_nonneg (mul_nonneg hK (norm_nonneg (β x))) hα₀,
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)
      hc₀') (norm_nonneg (β x))) (norm_nonneg (β x))]

end Inequality

section Rigidity

variable [I.Boundaryless] [CompactSpace M]
  [FiniteDimensional ℝ F₂]
  {L : M → Type*} [TopologicalSpace (TotalSpace F₂ L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F₂ L] [VectorBundle ℝ F₂ L] [ContMDiffVectorBundle ∞ F₂ L I]
  [IsContMDiffRiemannianBundle I ∞ F₂ L]
  {covL : _root_.CovariantDerivative I F₂ L} [ContMDiffCovariantDerivative covL ∞]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The energy of a solution of the projected Seiberg–Witten equations is bounded by the area of
its label.** Let `(M, g, j)` be a compact Riemannian four-manifold with an orthogonal almost complex
structure, compatible with the orientation `o`, whose Kähler form `ω` is closed. Let `(L, J', ∇^L)`
be a Hermitian line with real curvature `F = i F_{∇^L}` and `⟨[F], [ω]⟩ ≤ A`, let `∇` be a metric
connection on `V`, and `T`, written `s ⊗ z`, a smooth parallel family of bilinear maps
`S x × L x → V x` with `|s ⊗ z| ≤ |s| |z|`. Let `u` be a smooth section of `S` with
`|u ⊗ z| = |z|`, `|∇u| ≤ c₀`, and `R` a field of endomorphisms of `V` with `|R| ≤ K`.

Let `α` and `β` be smooth sections of `L` and `V` with `β ⟂ u ⊗ L`, write `χ = u ⊗ α + β`, and
suppose that

* `(∇*∇u) ⊗ α + R (u ⊗ α) = 0`;
* `|α|² ≤ 1 + K₁ / r`;
* `∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`;
* `|∂bar α| ≤ |∇β|`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

and that `r` is large against `c ≥ 2 dim(M) c₀ + K, dim(M)` and `K₁`. Then

* `∫ |∇α|² + (r / 2) ∫ (1 - |α|²)² ≤ 2 A`;
* `∫ |∇β|² + (r / 8) ∫ |β|² ≤ (8 c² / r) A`;
* `r ∫ |1 - |α|² - |β|²| ≤ 4 A + 2 K₁ Vol(M)`,

with Hilbert–Schmidt norms of `∇α` and `∇β` and the operator norm of `∂bar α`. -/
theorem integral_innerCovariantDerivative_add_le_of_bilinear [MeasurableSpace M] [BorelSpace M]
    {T : Π x : M, S x →ₗ[ℝ] L x →ₗ[ℝ] V x}
    (hT : ∀ {s : Π x : M, S x} {t : Π x : M, L x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
      CMDiff ∞ (T% fun y ↦ T y (s y) (t y)))
    (hTcov : ∀ {s : Π x : M, S x} {t : Π x : M, L x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
      ∀ x v, cov (fun y ↦ T y (s y) (t y)) x v = T x (covS s x v) (t x) + T x (s x) (covL t x v))
    {J' : Π x : M, L x →L[ℝ] L x} (hL : covL.IsHermitianLine J') {G : SmoothForm I M ℝ 2}
    (hG : G.val = -covL.lineCurvatureForm J')
    (o : Manifold.Orientation I M (Fin (2 + 2))) {j : SmoothAlmostComplexStructure I M}
    (hjo : j.IsCompatibleOrientation o)
    (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
    (hcov : cov.IsMetricCompatible) {R : Π x : M, V x →L[ℝ] V x}
    {u : Π x : M, S x} {α : Π x : M, L x} {β : Π x : M, V x}
    (hu : CMDiff ∞ (T% u)) (hα : CMDiff ∞ (T% α)) (hβ : CMDiff ∞ (T% β))
    (hTn : ∀ x s z, ‖T x s z‖ ≤ ‖s‖ * ‖z‖) (hTu : ∀ x z, ‖T x (u x) z‖ = ‖z‖)
    (huβ : ∀ x z, ⟪T x (u x) z, β x⟫ = 0)
    (hc₀ : ∀ x, ‖covS u x‖ ≤ c₀) (hR : ∀ x, ‖R x‖ ≤ K)
    (hc : 2 * finrank ℝ E * c₀ + K ≤ c) (hcE : finrank ℝ E ≤ c)
    (hK₁ : 0 ≤ K₁) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K₁) ≤ r)
    (hcan : ∀ x, T x (covS.roughLaplacian (leviCivitaConnection I M) u x) (α x) +
      R x (T x (u x) (α x)) = 0)
    (hsup : ∀ x, ‖α x‖ ^ 2 ≤ 1 + K₁ / r)
    (heq : ∀ x, cov.roughLaplacian (leviCivitaConnection I M) (fun y ↦ T y (u y) (α y) + β y) x +
        (r / 4 * (‖T x (u x) (α x) + β x‖ ^ 2 - 1)) • (T x (u x) (α x) + β x) +
          (r / 2) • β x + R x (T x (u x) (α x) + β x) = 0)
    (hdirac : ∀ x, ‖covL.covariantDBar J' j α x‖ ≤ √(cov.innerCovariantDerivative β β x))
    (hcurv : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (G.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2))
    (hpair : poincarePairing I M o (deRhamCohomology.mk I 2 ⟨G, (mem_closedForms I G).2 (by
        rw [hG, mextDeriv_neg, hL.mextDeriv_lineCurvatureForm, neg_zero])⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨j.kahlerTwoForm hjo.inner_apply_apply,
        (mem_compactlySupportedClosedForms I).2
          ⟨(mem_compactlySupportedForms I).2 (HasCompactSupport.of_compactSpace _),
            (mem_closedForms I _).2 ((SmoothForm.isClosed_def _).1 hω)⟩⟩) ≤ 𝒜) :
    ∫ x, covL.innerCovariantDerivative α α x ∂riemannianVolume I M +
        r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤ 2 * 𝒜 ∧
      ∫ x, cov.innerCovariantDerivative β β x ∂riemannianVolume I M +
        r / 8 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M ≤ 8 * c ^ 2 / r * 𝒜 ∧
      r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂riemannianVolume I M ≤
        4 * 𝒜 + 2 * K₁ * riemannianTotalVolume I M := by
  have hW (y : M) := (neg_laplaceBeltrami_norm_sq_div_two_add_le_of_bilinear hT hTcov hcov
    hu hα hβ (hTn y) (hTu y _) (huβ y) (hc₀ y) (hR y) (hcan y) (heq y)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by positivity))
  simpa only [Real.sq_sqrt (innerCovariantDerivative_self_nonneg _ β _)] using
    integral_innerCovariantDerivative_add_le_of_norm_covariantDBar_le (β := β) hL hG o hjo
      hω hcE hK₁ hrK hα
      (by simpa only [real_inner_self_eq_norm_sq] using
        (ContMDiff.inner_bundle hβ hβ).of_le (by simp))
      (contMDiff_innerCovariantDerivative cov hβ hβ).continuous.sqrt hsup
      (fun y ↦ by rw [Real.sq_sqrt (innerCovariantDerivative_self_nonneg _ β y)]; exact hW y)
      hdirac hcurv hpair

/-- **Rigidity of the projected Seiberg–Witten equations on a label of nonpositive area.** Let
`(M, g, j)` be a compact Riemannian four-manifold with an orthogonal almost complex structure,
compatible with the orientation `o`, whose Kähler form `ω` is closed. Let `(L, J', ∇^L)` be a
Hermitian line with real curvature `F = i F_{∇^L}` and `⟨[F], [ω]⟩ ≤ 0`, let `∇` be a metric
connection on `V`, and `T`, written `s ⊗ z`, a smooth parallel family of bilinear maps
`S x × L x → V x` with `|s ⊗ z| ≤ |s| |z|`. Let `u` be a smooth section of `S` with
`|u ⊗ z| = |z|`, `|∇u| ≤ c₀`, and `R` a field of endomorphisms of `V` with `|R| ≤ K`.

Let `α` and `β` be smooth sections of `L` and `V` with `β ⟂ u ⊗ L`, write `χ = u ⊗ α + β`, and
suppose that

* `(∇*∇u) ⊗ α + R (u ⊗ α) = 0`;
* `|α|² ≤ 1 + K₁ / r`;
* `∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`;
* `|∂bar α| ≤ |∇β|`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

with the operator norm of `∂bar α` and the Hilbert–Schmidt norm of `∇β`, and that `r` is large
against `c ≥ 2 dim(M) c₀ + K, dim(M)` and `K₁`. Then `β = 0`, `|α| = 1` and `∇α = 0` everywhere. -/
theorem eq_zero_and_norm_eq_one_of_bilinear
    {T : Π x : M, S x →ₗ[ℝ] L x →ₗ[ℝ] V x}
    (hT : ∀ {s : Π x : M, S x} {t : Π x : M, L x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
      CMDiff ∞ (T% fun y ↦ T y (s y) (t y)))
    (hTcov : ∀ {s : Π x : M, S x} {t : Π x : M, L x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
      ∀ x v, cov (fun y ↦ T y (s y) (t y)) x v = T x (covS s x v) (t x) + T x (s x) (covL t x v))
    {J' : Π x : M, L x →L[ℝ] L x} (hL : covL.IsHermitianLine J') {G : SmoothForm I M ℝ 2}
    (hG : G.val = -covL.lineCurvatureForm J')
    (o : Manifold.Orientation I M (Fin (2 + 2))) {j : SmoothAlmostComplexStructure I M}
    (hjo : j.IsCompatibleOrientation o)
    (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
    (hcov : cov.IsMetricCompatible) {R : Π x : M, V x →L[ℝ] V x}
    {u : Π x : M, S x} {α : Π x : M, L x} {β : Π x : M, V x}
    (hu : CMDiff ∞ (T% u)) (hα : CMDiff ∞ (T% α)) (hβ : CMDiff ∞ (T% β))
    (hTn : ∀ x s z, ‖T x s z‖ ≤ ‖s‖ * ‖z‖) (hTu : ∀ x z, ‖T x (u x) z‖ = ‖z‖)
    (huβ : ∀ x z, ⟪T x (u x) z, β x⟫ = 0)
    (hc₀ : ∀ x, ‖covS u x‖ ≤ c₀) (hR : ∀ x, ‖R x‖ ≤ K)
    (hc : 2 * finrank ℝ E * c₀ + K ≤ c) (hcE : finrank ℝ E ≤ c)
    (hK₁ : 0 ≤ K₁) (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K₁) ≤ r)
    (hcan : ∀ x, T x (covS.roughLaplacian (leviCivitaConnection I M) u x) (α x) +
      R x (T x (u x) (α x)) = 0)
    (hsup : ∀ x, ‖α x‖ ^ 2 ≤ 1 + K₁ / r)
    (heq : ∀ x, cov.roughLaplacian (leviCivitaConnection I M) (fun y ↦ T y (u y) (α y) + β y) x +
        (r / 4 * (‖T x (u x) (α x) + β x‖ ^ 2 - 1)) • (T x (u x) (α x) + β x) +
          (r / 2) • β x + R x (T x (u x) (α x) + β x) = 0)
    (hdirac : ∀ x, ‖covL.covariantDBar J' j α x‖ ≤ √(cov.innerCovariantDerivative β β x))
    (hcurv : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (G.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2))
    (hpair : poincarePairing I M o (deRhamCohomology.mk I 2 ⟨G, (mem_closedForms I G).2 (by
        rw [hG, mextDeriv_neg, hL.mextDeriv_lineCurvatureForm, neg_zero])⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨j.kahlerTwoForm hjo.inner_apply_apply,
        (mem_compactlySupportedClosedForms I).2
          ⟨(mem_compactlySupportedForms I).2 (HasCompactSupport.of_compactSpace _),
            (mem_closedForms I _).2 ((SmoothForm.isClosed_def _).1 hω)⟩⟩) ≤ 0) (x : M) :
    β x = 0 ∧ ‖α x‖ = 1 ∧ covL α x = 0 := by
  borelize M
  have hc₁ : 0 < c := by
    refine lt_of_lt_of_le ?_ hcE
    simp [show finrank ℝ E = 4 by simpa using o.card_eq.symm]
  obtain ⟨h₁, h₂, -⟩ := integral_innerCovariantDerivative_add_le_of_bilinear hT hTcov hL hG o hjo hω
    hcov hu hα hβ hTn hTu huβ hc₀ hR hc hcE hK₁ hrK hcan hsup heq hdirac hcurv hpair
  exact eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos
    (lt_of_lt_of_le (by positivity) hrK) hα hβ (by simpa using h₁) (by simpa using h₂) x

end Rigidity

end TauCeti.SeibergWitten
