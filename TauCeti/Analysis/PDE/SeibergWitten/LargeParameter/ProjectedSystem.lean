/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Taubes's projected Ginzburg–Landau system at large parameter

On a symplectic four-manifold Taubes writes the normalized spinor of a solution of the
large-parameter Seiberg–Witten equations as `χ = φ + β`, with `φ = P χ` on the canonical line of
the positive spinors and `β = χ - P χ` on its orthogonal complement, for the field `P` of
orthogonal projections onto the canonical line. The Dirac and curvature equations give an
equation of Ginzburg–Landau type for the whole spinor,

`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0`,   `|ρ| ≤ K |χ|`

(`TauCeti.SeibergWitten.norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero`). The
almost Kähler metric need not be Kähler, so `P` is not parallel. In the projected connection
`∇ᴾ = ∇ + (∇P)(1 - 2P)` (`CovariantDerivative.projected`), which preserves the canonical line and
its complement, this file splits the equation into Taubes's coupled system

`∇ᴾ*∇ᴾφ = (r / 4) (1 - |φ|² - |β|²) φ + 𝔞`,   `∇ᴾ*∇ᴾβ + (r / 4) (1 + |φ|² + |β|²) β = 𝔟`,

with remainders of lower order controlled by the other component:

`|𝔞| ≤ c (|∇ᴾβ| + |φ| + |β|)`,   `|𝔟| ≤ c (|∇ᴾφ| + |φ| + |β|)`

(`TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`,
`TauCeti.SeibergWitten.norm_roughLaplacian_projected_add_smul_le_complement`). Here `|∇ᴾσ|` is the
Hilbert–Schmidt norm (`CovariantDerivative.innerCovariantDerivative`), `n` is the dimension of the
manifold, and `c = 2 n c₁ + 2 n c₁² + c₂ + K` for bounds `|∇P| ≤ c₁` and `|∇*∇P| ≤ c₂`, so `c` does
not depend on `r` or on the solution. These are the equations and the bounds of order zero of
the differentiated Weitzenböck inequalities
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`),
for the projected connection on both components.

**The derivation.** On a section of the canonical line `∇ᴾ*∇ᴾφ = P (∇*∇φ) - ∑ᵢ P (∇ᵢP)(∇ᵢP) φ`,
and on a section of the complement `∇ᴾ*∇ᴾβ = (1 - P)(∇*∇β) - ∑ᵢ (1 - P)(∇ᵢP)(∇ᵢP) β`
(`CovariantDerivative.roughLaplacian_projected_of_apply_eq_self`,
`CovariantDerivative.roughLaplacian_projected_of_apply_eq_zero`). Projecting the equation onto the
canonical line leaves `P (∇*∇β)` beside `P (∇*∇φ)`; since `P β = 0`, the Leibniz rule
`∇*∇(P β) = (∇*∇P) β - 2 ∑ᵢ (∇ᵢP)(∇ᵢβ) + P (∇*∇β)` (`CovariantDerivative.roughLaplacian_clm_apply`)
makes it first order in `β`, and `∇ᵢβ = ∇ᴾᵢβ - (∇ᵢP) β` puts it in terms of `∇ᴾβ`. The projection
onto the complement is symmetric. The two components are orthogonal, so `|χ|² = |φ|² + |β|²`, and
the term `(r / 2) β` combines with the potential into `(r / 4) (1 + |χ|²) β`.

## Main results

* `TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`: the equation of the
  canonical component and the bound on `𝔞`.
* `TauCeti.SeibergWitten.norm_roughLaplacian_projected_add_smul_le_complement`: the equation of the
  complementary component and the bound on `𝔟`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, *The Seiberg–Witten equations and the Weinstein conjecture*, Geom. Topol. 11
  (2007), 2117–2202, Section 2.
-/

public section

open Bundle CovariantDerivative Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {P : Π x : M, V x →L[ℝ] V x} {φ β ρ : Π x : M, V x} {r K c₁ c₂ : ℝ}

omit [TopologicalSpace M] in
/-- A self-adjoint idempotent endomorphism of a real inner product space has norm at most one.
Mathlib's `IsStarProjection.norm_le` needs the space to be complete. -/
private theorem norm_apply_le_of_inner_apply {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {Q : W →L[ℝ] W} (hadj : ∀ a b, ⟪Q a, b⟫ = ⟪a, Q b⟫)
    (hQQ : ∀ a, Q (Q a) = Q a) (w : W) : ‖Q w‖ ≤ ‖w‖ := by
  have h : ‖Q w‖ ^ 2 ≤ ‖w‖ * ‖Q w‖ := by
    rw [← real_inner_self_eq_norm_sq, hadj, hQQ]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (Q w)).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact norm_nonneg w
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- The covariant derivative of `P` along a unit vector `eᵢ` has norm at most that of `∇P`. -/
private theorem norm_hom_apply_apply_le (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i : ι) (w : V x) :
    ‖cov.hom cov P x (b i) w‖ ≤ ‖cov.hom cov P x‖ * ‖w‖ := by
  calc _ ≤ ‖cov.hom cov P x (b i)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖cov.hom cov P x‖ * ‖b i‖ * ‖w‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [b.orthonormal.1 i, mul_one]

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- The covariant derivatives of `P` along the vectors `eᵢ` of an orthonormal basis, applied to
vectors `wᵢ` of norm at most `B` and summed, have norm at most `n |∇P| B`. -/
private theorem norm_sum_hom_apply_le (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {w : ι → V x} {B : ℝ}
    (hw : ∀ i, ‖w i‖ ≤ B) :
    ‖∑ i, cov.hom cov P x (b i) (w i)‖ ≤ Fintype.card ι * (‖cov.hom cov P x‖ * B) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ ‖cov.hom cov P x‖ * B) fun i _ ↦ ?_).trans ?_)
  · exact (norm_hom_apply_apply_le x b i (w i)).trans
      (mul_le_mul_of_nonneg_left (hw i) (ContinuousLinearMap.opNorm_nonneg _))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫ = ⟪u, P x v⟫) (hPP : ∀ x u, P x (P x u) = P x u)
  (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ c₂)
  (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β))
  (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0)
  (hK : 0 ≤ K) (hρ : ∀ x, ‖ρ x‖ ≤ K * ‖φ x + β x‖)
  (heq : ∀ x, cov.roughLaplacian covT (φ + β) x +
    (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
include hP hPadj hPP hφ hβ hPφ hPβ heq

omit [TopologicalSpace M] [T2Space M] hP hPP hφ hβ heq in
/-- The two components are orthogonal, so `|φ + β|² = |φ|² + |β|²`. -/
private theorem norm_add_sq_eq (x : M) : ‖φ x + β x‖ ^ 2 = ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 := by
  have horth : ⟪φ x, β x⟫ = 0 := by rw [← hPφ x, hPadj, hPβ x, inner_zero_right]
  rw [norm_add_sq_real, horth]
  ring

/-- **The remainder of the canonical equation**, explicitly:
`∇ᴾ*∇ᴾφ - (r / 4) (1 - |φ|² - |β|²) φ = (∇*∇P) β - 2 ∑ᵢ (∇ᵢP)(∇ᴾᵢβ) + 2 ∑ᵢ (∇ᵢP)(∇ᵢP) β - P ρ
- ∑ᵢ P (∇ᵢP)(∇ᵢP) φ`. -/
private theorem roughLaplacian_projected_sub_smul_eq (x : M) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    letI b := stdOrthonormalBasis ℝ (TangentSpace I x)
    (cov.projected P).roughLaplacian covT φ x - (r / 4 * (1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2)) • φ x =
      (cov.hom cov).roughLaplacian covT P x (β x) -
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.projected P β x (b i)) +
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) - P x (ρ x) -
        ∑ i, P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x))) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- The equation projected onto the canonical line.
  have hPeq := congrArg (P x) (heq x)
  rw [roughLaplacian_add cov covT hφ hβ, norm_add_sq_eq hPadj hPφ hPβ] at hPeq
  simp only [map_add, map_smul, hPφ, hPβ, smul_zero, add_zero, map_zero] at hPeq
  -- `P (∇*∇β)` is first order in `β`, since `P β = 0`, and `∇ᵢβ = ∇ᴾᵢβ - (∇ᵢP) β`.
  have hβi (i : Fin (finrank ℝ (TangentSpace I x))) :
      cov β x (b i) = cov.projected P β x (b i) - cov.hom cov P x (b i) (β x) := by
    rw [projected_apply, hPβ x, map_zero, smul_zero, sub_zero]
    abel
  have hclm := roughLaplacian_clm_apply covT cov cov hP hβ x b
  rw [show (fun y ↦ P y (β y)) = 0 from funext hPβ, roughLaplacian_zero] at hclm
  simp only [hβi, map_sub, Finset.sum_sub_distrib] at hclm
  rw [cov.roughLaplacian_projected_of_apply_eq_self covT hP hPP hφ hPφ x b]
  linear_combination (norm := module) hPeq + hclm

/-- **The remainder of the complementary equation**, explicitly:
`∇ᴾ*∇ᴾβ + (r / 4) (1 + |φ|² + |β|²) β = -(∇*∇P) φ + 2 ∑ᵢ (∇ᵢP)(∇ᴾᵢφ) + 2 ∑ᵢ (∇ᵢP)(∇ᵢP) φ
- (1 - P) ρ - ∑ᵢ (1 - P)(∇ᵢP)(∇ᵢP) β`. -/
private theorem roughLaplacian_projected_add_smul_eq (x : M) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    letI b := stdOrthonormalBasis ℝ (TangentSpace I x)
    (cov.projected P).roughLaplacian covT β x + (r / 4 * (1 + ‖φ x‖ ^ 2 + ‖β x‖ ^ 2)) • β x =
      -(cov.hom cov).roughLaplacian covT P x (φ x) +
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.projected P φ x (b i)) +
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x)) -
        (ρ x - P x (ρ x)) -
        ∑ i, (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) -
          P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)))) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- The equation, and its projection onto the canonical line.
  have heqx := heq x
  rw [roughLaplacian_add cov covT hφ hβ, norm_add_sq_eq hPadj hPφ hPβ] at heqx
  have hPeq := congrArg (P x) heqx
  simp only [map_add, map_smul, hPφ, hPβ, smul_zero, add_zero, map_zero] at hPeq
  -- `(1 - P)(∇*∇φ)` is first order in `φ`, since `P φ = φ`, and `∇ᵢφ = ∇ᴾᵢφ + (∇ᵢP) φ`.
  have hφi (i : Fin (finrank ℝ (TangentSpace I x))) :
      cov φ x (b i) = cov.projected P φ x (b i) + cov.hom cov P x (b i) (φ x) := by
    rw [projected_apply, hPφ x]
    module
  have hclm := roughLaplacian_clm_apply covT cov cov hP hφ x b
  rw [show (fun y ↦ P y (φ y)) = φ from funext hPφ] at hclm
  simp only [hφi, map_add, Finset.sum_add_distrib] at hclm
  rw [cov.roughLaplacian_projected_of_apply_eq_zero covT hP hPP hβ hPβ x b]
  linear_combination (norm := module) heqx - hPeq - hclm

include hP₁ hP₂ hK hρ

/-- **The equation of the canonical component.** Let `χ = φ + β` solve
`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0` with `|ρ| ≤ K |χ|`, where `P φ = φ` and
`P β = 0` for a smooth field `P` of orthogonal projections with `|∇P| ≤ c₁` and
`|∇*∇P| ≤ c₂`. Then, for the projected connection `∇ᴾ`, the remainder
`𝔞 = ∇ᴾ*∇ᴾφ - (r / 4) (1 - |φ|² - |β|²) φ` satisfies `|𝔞| ≤ c (|∇ᴾβ| + |φ| + |β|)`, with
`c = 2 n c₁ + 2 n c₁² + c₂ + K`, `n = dim M`, and the Hilbert–Schmidt norm of `∇ᴾβ`. -/
theorem norm_roughLaplacian_projected_sub_smul_le_canonical (x : M) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).roughLaplacian covT φ x - (r / 4 * (1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2)) • φ x‖ ≤
      (2 * finrank ℝ E * c₁ + 2 * finrank ℝ E * c₁ ^ 2 + c₂ + K) *
        (√((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set S := √((cov.projected P).innerCovariantDerivative β β x)
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ x)
  have hc₂ : 0 ≤ c₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₂ x)
  have hn : (Fintype.card (Fin (finrank ℝ (TangentSpace I x))) : ℝ) = finrank ℝ E := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace]
  -- Each term of the remainder is bounded through `|∇P| ≤ c₁`, `|∇*∇P| ≤ c₂` and `|ρ| ≤ K |χ|`.
  have hh (v : V x) {B : ℝ} (hv : ‖v‖ ≤ B) (i) : ‖cov.hom cov P x (b i) v‖ ≤ c₁ * B :=
    (norm_hom_apply_apply_le x b i v).trans (mul_le_mul (hP₁ x) hv (norm_nonneg _) hc₁)
  have h₁ := norm_sum_hom_apply_le (cov := cov) (P := P) x b (B := S) fun i ↦
    (cov.projected P).norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative β x b i
  have h₂ := norm_sum_hom_apply_le (cov := cov) (P := P) x b (B := c₁ * ‖β x‖) (hh (β x) le_rfl)
  have h₃ := norm_sum_hom_apply_le (cov := cov) (P := P) x b (B := c₁ * ‖φ x‖) (hh (φ x) le_rfl)
  have h₃' : ‖∑ i, P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x)))‖ ≤
      Fintype.card (Fin (finrank ℝ (TangentSpace I x))) * (‖cov.hom cov P x‖ * (c₁ * ‖φ x‖)) := by
    rw [← map_sum]
    exact (norm_apply_le_of_inner_apply (hPadj x) (hPP x) _).trans h₃
  have h₄ : ‖(cov.hom cov).roughLaplacian covT P x (β x)‖ ≤ c₂ * ‖β x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hP₂ x)
  have h₅ : ‖P x (ρ x)‖ ≤ K * (‖φ x‖ + ‖β x‖) :=
    (norm_apply_le_of_inner_apply (hPadj x) (hPP x) _).trans
      ((hρ x).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK))
  rw [roughLaplacian_projected_sub_smul_eq covT hP hPadj hPP hφ hβ hPφ hPβ heq]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le
    le_rfl (le_of_eq (norm_smul (2 : ℝ) _))) (le_of_eq (norm_smul (2 : ℝ) _))) le_rfl)
    le_rfl).trans ?_
  rw [Real.norm_two]
  rw [hn] at h₁ h₂ h₃'
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (hP₁ x) (mul_nonneg hn0 hS),
    mul_le_mul_of_nonneg_left (hP₁ x) (mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (β x))),
    mul_le_mul_of_nonneg_left (hP₁ x) (mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (φ x))),
    mul_nonneg (mul_nonneg hn0 hc₁) hS, mul_nonneg (mul_nonneg hn0 (sq_nonneg c₁))
    (norm_nonneg (φ x)), mul_nonneg (mul_nonneg hn0 (sq_nonneg c₁)) (norm_nonneg (β x)),
    mul_nonneg hc₂ hS, mul_nonneg hc₂ (norm_nonneg (φ x)), mul_nonneg hK hS,
    mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (φ x)),
    mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (β x)),
    mul_nonneg (mul_nonneg hn0 (sq_nonneg c₁)) hS]

/-- **The equation of the complementary component.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`, the remainder
`𝔟 = ∇ᴾ*∇ᴾβ + (r / 4) (1 + |φ|² + |β|²) β` satisfies `|𝔟| ≤ c (|∇ᴾφ| + |φ| + |β|)`, with
`c = 2 n c₁ + 2 n c₁² + c₂ + K`, `n = dim M`, and the Hilbert–Schmidt norm of `∇ᴾφ`. -/
theorem norm_roughLaplacian_projected_add_smul_le_complement (x : M) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).roughLaplacian covT β x + (r / 4 * (1 + ‖φ x‖ ^ 2 + ‖β x‖ ^ 2)) • β x‖ ≤
      (2 * finrank ℝ E * c₁ + 2 * finrank ℝ E * c₁ ^ 2 + c₂ + K) *
        (√((cov.projected P).innerCovariantDerivative φ φ x) + ‖φ x‖ + ‖β x‖) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set S := √((cov.projected P).innerCovariantDerivative φ φ x)
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ x)
  have hc₂ : 0 ≤ c₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hP₂ x)
  have hn : (Fintype.card (Fin (finrank ℝ (TangentSpace I x))) : ℝ) = finrank ℝ E := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace]
  -- `1 - P` is also a self-adjoint idempotent.
  have hQ (w : V x) : ‖w - P x w‖ ≤ ‖w‖ := by
    simpa using norm_apply_le_of_inner_apply (Q := ContinuousLinearMap.id ℝ (V x) - P x)
      (fun a b ↦ by simp [inner_sub_left, inner_sub_right, hPadj]) (fun a ↦ by simp [hPP]) w
  have hh (v : V x) {B : ℝ} (hv : ‖v‖ ≤ B) (i) : ‖cov.hom cov P x (b i) v‖ ≤ c₁ * B :=
    (norm_hom_apply_apply_le x b i v).trans (mul_le_mul (hP₁ x) hv (norm_nonneg _) hc₁)
  have h₁ := norm_sum_hom_apply_le (cov := cov) (P := P) x b (B := S) fun i ↦
    (cov.projected P).norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative φ x b i
  have h₂ := norm_sum_hom_apply_le (cov := cov) (P := P) x b (B := c₁ * ‖φ x‖) (hh (φ x) le_rfl)
  have h₃ := norm_sum_hom_apply_le (cov := cov) (P := P) x b (B := c₁ * ‖β x‖) (hh (β x) le_rfl)
  have h₃' : ‖∑ i, (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) -
      P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x))))‖ ≤
      Fintype.card (Fin (finrank ℝ (TangentSpace I x))) * (‖cov.hom cov P x‖ * (c₁ * ‖β x‖)) := by
    rw [Finset.sum_sub_distrib, ← map_sum]
    exact (hQ _).trans h₃
  have h₄ : ‖(cov.hom cov).roughLaplacian covT P x (φ x)‖ ≤ c₂ * ‖φ x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hP₂ x)
  have h₅ : ‖ρ x - P x (ρ x)‖ ≤ K * (‖φ x‖ + ‖β x‖) :=
    (hQ _).trans ((hρ x).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK))
  rw [roughLaplacian_projected_add_smul_eq covT hP hPadj hPP hφ hβ hPφ hPβ heq]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (le_of_eq (norm_neg _)) (le_of_eq (norm_smul (2 : ℝ) _))) (le_of_eq (norm_smul (2 : ℝ) _)))
    le_rfl) le_rfl).trans ?_
  rw [Real.norm_two]
  rw [hn] at h₁ h₂ h₃'
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (hP₁ x) (mul_nonneg hn0 hS),
    mul_le_mul_of_nonneg_left (hP₁ x) (mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (β x))),
    mul_le_mul_of_nonneg_left (hP₁ x) (mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (φ x))),
    mul_nonneg (mul_nonneg hn0 hc₁) hS, mul_nonneg (mul_nonneg hn0 (sq_nonneg c₁))
    (norm_nonneg (φ x)), mul_nonneg (mul_nonneg hn0 (sq_nonneg c₁)) (norm_nonneg (β x)),
    mul_nonneg hc₂ hS, mul_nonneg hc₂ (norm_nonneg (β x)), mul_nonneg hK hS,
    mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (φ x)),
    mul_nonneg (mul_nonneg hn0 hc₁) (norm_nonneg (β x)),
    mul_nonneg (mul_nonneg hn0 (sq_nonneg c₁)) hS]

end TauCeti.SeibergWitten
