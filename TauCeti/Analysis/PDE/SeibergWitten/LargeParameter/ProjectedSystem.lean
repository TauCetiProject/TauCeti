/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SplitConnection
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The projected Weitzenböck system at large parameter

On a symplectic four-manifold Taubes writes the normalized spinor of a solution of the
large-parameter Seiberg–Witten equations as `χ = φ + β`, where `φ = α u₀` lies in the canonical
line of the positive spinors and `β` in its orthogonal complement. The Weitzenböck formula for the
Dirac equation, combined with the curvature equation, gives an equation for the whole spinor,

`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0`,   `|ρ| ≤ K |χ|`,

(`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.VectorEquation`). The canonical line is the
image of a field `P` of self-adjoint idempotents, which is not parallel unless the metric is
Kähler. This file projects the equation onto the two summands, with the connection
`∇ˢ = P ∇ P + (1 - P) ∇ (1 - P)` that preserves them
(`CovariantDerivative.splitConnection`), and obtains Taubes's coupled system of Ginzburg–Landau
type

`∇ˢ*∇ˢφ = (r / 4) (1 - |φ|² - |β|²) φ + 𝔞`,   `∇ˢ*∇ˢβ + (r / 4) (1 + |φ|² + |β|²) β = 𝔟`,

with explicit remainders `𝔞` and `𝔟`
(`TauCeti.SeibergWitten.roughLaplacian_splitConnection_eq_canonical`,
`TauCeti.SeibergWitten.roughLaplacian_splitConnection_add_eq_complement`). In an orthonormal basis
`eᵢ`, with `Dᵢ = ∇_{eᵢ} P`,

`𝔞 = -P ρ + (∇*∇P) β - 2 ∑ᵢ Dᵢ (∇ˢ_{eᵢ} β - Dᵢ β) - ∑ᵢ P Dᵢ Dᵢ φ`,
`𝔟 = -(1 - P) ρ - (∇*∇P) φ + 2 ∑ᵢ Dᵢ (∇ˢ_{eᵢ} φ + Dᵢ φ) - ∑ᵢ (1 - P) Dᵢ Dᵢ β`.

The cross terms are of lower order because the derivative of `P² = P` exchanges the image and
the kernel of `P` (`CovariantDerivative.apply_hom_apply_apply_eq_zero`): the part of `∇φ` off the
canonical line is `(∇P) φ`, and the part of `∇β` on it is `-(∇P) β`. Consequently, if `|∇P| ≤ c₁`
and `|∇*∇P| ≤ c₂`, then

`|𝔞| ≤ c (|∇ˢβ| + |φ| + |β|)`,   `|𝔟| ≤ c (|∇ˢφ| + |φ| + |β|)`,   `c = K + c₂ + 2 n (c₁ + c₁²)`,

for `n = dim M`, with the Hilbert–Schmidt norms `|∇ˢφ|`, `|∇ˢβ|`
(`TauCeti.SeibergWitten.norm_roughLaplacian_splitConnection_sub_le_canonical`,
`TauCeti.SeibergWitten.norm_roughLaplacian_splitConnection_add_le_complement`). These are the
zeroth-order hypotheses on `𝔞` and `𝔟` of Taubes's gradient bound
`|∇α|² + r |∇β|² ≤ C' r w₊ + C'` for the projected system
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`),
applied with both connections equal to `∇ˢ`, which is metric when `∇` is
(`CovariantDerivative.IsMetricCompatible.splitConnection`).

## Main results

All in the namespace `TauCeti.SeibergWitten`:

* `roughLaplacian_splitConnection_eq_canonical`: the projected equation for `φ`.
* `roughLaplacian_splitConnection_add_eq_complement`: the projected equation for `β`.
* `norm_roughLaplacian_splitConnection_sub_le_canonical`: the bound on `𝔞`.
* `norm_roughLaplacian_splitConnection_add_le_complement`: the bound on `𝔟`.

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
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} {P : Π x : M, V x →L[ℝ] V x}
  {φ β ρ : Π x : M, V x} {r K c₁ c₂ : ℝ}

local notation "∇ᵀ" => leviCivitaConnection I M

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A bound `|∇P| ≤ c₁` at `x` bounds `∇_{eᵢ} P` on a unit vector `eᵢ`. -/
private theorem norm_hom_apply_le {x : M} (hP₁ : ‖cov.hom cov P x‖ ≤ c₁) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i : ι) (w : V x) :
    ‖cov.hom cov P x (b i) w‖ ≤ c₁ * ‖w‖ := by
  refine ((cov.hom cov P x).le_opNorm₂ (b i) w).trans ?_
  rw [b.orthonormal.1 i, mul_one]
  gcongr

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A sum over the standard orthonormal basis of `T_x M` of terms of norm at most `A` has norm
at most `n A`, with `n = dim M`. -/
private theorem norm_sum_stdOrthonormalBasis_le (x : M) {W : Type*} [SeminormedAddCommGroup W]
    {f : Fin (finrank ℝ (TangentSpace I x)) → W} {A : ℝ} (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖∑ i, f i‖ ≤ finrank ℝ E * A :=
  (norm_sum_le_of_le _ fun i _ ↦ hf i).trans_eq (by simp [TauCeti.finrank_tangentSpace])

/-- A continuous linear map which is idempotent and self-adjoint is a symmetric projection. -/
private theorem isSymmetricProjection_of_apply {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {T : W →L[ℝ] W} (hTT : ∀ w, T (T w) = T w)
    (hT : ∀ a b, ⟪T a, b⟫ = ⟪a, T b⟫) : (T : W →ₗ[ℝ] W).IsSymmetricProjection :=
  ⟨LinearMap.ext hTT, hT⟩

/-- The triangle inequality for the shape of the remainder of the canonical component. -/
private theorem norm_neg_add_sub_two_smul_sub_le {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] (a b c d : W) :
    ‖-a + b - (2 : ℝ) • c - d‖ ≤ ‖a‖ + ‖b‖ + 2 * ‖c‖ + ‖d‖ := by
  have h₁ := norm_sub_le (-a + b - (2 : ℝ) • c) d
  have h₂ := norm_sub_le (-a + b) ((2 : ℝ) • c)
  have h₃ := norm_add_le (-a) b
  rw [norm_smul, Real.norm_two] at h₂
  rw [norm_neg] at h₃
  linarith

/-- The triangle inequality for the shape of the remainder of the complementary component. -/
private theorem norm_neg_sub_add_two_smul_sub_le {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] (a b c d : W) :
    ‖-a - b + (2 : ℝ) • c - d‖ ≤ ‖a‖ + ‖b‖ + 2 * ‖c‖ + ‖d‖ := by
  have h := norm_neg_add_sub_two_smul_sub_le a (-b) (-c) d
  rwa [norm_neg, norm_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h

/-- The arithmetic combining the bounds on the four terms of the remainders. -/
private theorem remainder_arith_le {K c₁ c₂ n G X Z : ℝ} (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hn : 0 ≤ n) (hG : 0 ≤ G) (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    K * (X + Z) + c₂ * X + 2 * (n * (c₁ * (G + c₁ * X))) + n * (c₁ * (c₁ * Z)) ≤
      (K + c₂ + 2 * n * (c₁ + c₁ ^ 2)) * (G + X + Z) := by
  nlinarith [mul_nonneg hK hG, mul_nonneg hc₂ hG, mul_nonneg hc₂ hZ,
    mul_nonneg (mul_nonneg hn (mul_nonneg hc₁ hc₁)) hG,
    mul_nonneg (mul_nonneg hn (mul_nonneg hc₁ hc₁)) hX,
    mul_nonneg (mul_nonneg hn (mul_nonneg hc₁ hc₁)) hZ,
    mul_nonneg (mul_nonneg hn hc₁) hX, mul_nonneg (mul_nonneg hn hc₁) hZ]

omit [TopologicalSpace M] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The two components are orthogonal at `x`, so `|φ + β|² = |φ|² + |β|²`. -/
private theorem norm_add_sq {x : M} (hPadj : ∀ a b : V x, ⟪P x a, b⟫ = ⟪a, P x b⟫)
    (hPφ : P x (φ x) = φ x) (hPβ : P x (β x) = 0) :
    ‖φ x + β x‖ ^ 2 = ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 := by
  have horth : ⟪φ x, β x⟫ = 0 := by rw [← hPφ, hPadj, hPβ, inner_zero_right]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

variable [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative (cov.splitConnection P) ∞]

variable (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y (w : V y), P y (P y w) = P y w)
  (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β))
  (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0) (x : M)
  (hPadj : ∀ a b : V x, ⟪P x a, b⟫ = ⟪a, P x b⟫)
  (heq : cov.roughLaplacian (leviCivitaConnection I M) (φ + β) x +
    (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
include hP hPP hPadj hφ hβ hPφ hPβ heq

/-- **The projected equation for the canonical component.** Let `P` be a smooth field of
idempotents, self-adjoint at `x`, with `P φ = φ` and `P β = 0`. If `χ = φ + β` satisfies
`∇*∇χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + ρ = 0` at `x`, then, for the split connection `∇ˢ` of
`P` and in every orthonormal basis `eᵢ` of `T_x M`, with `Dᵢ = ∇_{eᵢ} P`,

`∇ˢ*∇ˢφ = (r / 4) (1 - |φ|² - |β|²) φ - P ρ + (∇*∇P) β - 2 ∑ᵢ Dᵢ (∇ˢ_{eᵢ} β - Dᵢ β)`
`  - ∑ᵢ P Dᵢ Dᵢ φ` at `x`. -/
theorem roughLaplacian_splitConnection_eq_canonical {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov.splitConnection P).roughLaplacian (∇ᵀ) φ x =
      (r / 4 * (1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2)) • φ x +
        (-P x (ρ x) + (cov.hom cov).roughLaplacian (∇ᵀ) P x (β x) -
          (2 : ℝ) • ∑ i, cov.hom cov P x (b i)
            (cov.splitConnection P β x (b i) - cov.hom cov P x (b i) (β x)) -
          ∑ i, P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x)))) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x :=
    hP.mdifferentiableAt hn
  -- `∇ˢ*∇ˢφ = P (∇*∇φ - ∑ᵢ Dᵢ (∇_{eᵢ} φ))`.
  rw [cov.roughLaplacian_splitConnection_of_apply_eq_self _ hP hPP hφ hPφ x b]
  -- `P (∇*∇β) = 2 ∑ᵢ Dᵢ (∇_{eᵢ} β) - (∇*∇P) β`, since `∇*∇(P β) = 0`.
  have hβL := roughLaplacian_clm_apply (∇ᵀ) cov cov hP hβ x b
  rw [show (fun y ↦ P y (β y)) = 0 from funext hPβ, roughLaplacian_zero] at hβL
  -- `∇_{eᵢ} β = ∇ˢ_{eᵢ} β - Dᵢ β`.
  have hβi (i : ι) := cov.splitConnection_apply_sub_hom_apply_of_apply_eq_zero hPd hPP
    (hβ.mdifferentiableAt hn) hPβ (b i)
  -- `P Dᵢ (∇_{eᵢ} φ) = P Dᵢ Dᵢ φ`, since `∇_{eᵢ} φ = P ∇_{eᵢ} φ + Dᵢ φ` and `P Dᵢ P = 0`.
  have hφi (i : ι) : P x (cov.hom cov P x (b i) (cov φ x (b i))) =
      P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x))) := by
    rw [← cov.splitConnection_apply_add_hom_apply_of_apply_eq_self hPd hPP
      (hφ.mdifferentiableAt hn) hPφ (b i),
      cov.splitConnection_apply_of_apply_eq_self hPd hPP (hφ.mdifferentiableAt hn) hPφ, map_add,
      map_add, cov.apply_hom_apply_apply_eq_zero hPd hPP, zero_add]
  -- The equation, with `∇*∇(φ + β) = ∇*∇φ + ∇*∇β` and `|φ + β|² = |φ|² + |β|²`.
  have heqx := heq
  rw [roughLaplacian_add _ _ hφ hβ, norm_add_sq hPadj (hPφ x) (hPβ x)] at heqx
  have hPeq := congrArg (P x) heqx
  simp only [map_add, map_smul, map_zero, hPφ, hPβ, smul_zero, add_zero] at hPeq
  simp only [map_sub, map_sum, hφi, hβi]
  linear_combination (norm := module) hPeq + hβL

/-- **The projected equation for the complementary component.** Under the hypotheses of
`TauCeti.SeibergWitten.roughLaplacian_splitConnection_eq_canonical`, with `Q = 1 - P`,

`∇ˢ*∇ˢβ + (r / 4) (1 + |φ|² + |β|²) β = -Q ρ - (∇*∇P) φ + 2 ∑ᵢ Dᵢ (∇ˢ_{eᵢ} φ + Dᵢ φ)`
`  - ∑ᵢ Q Dᵢ Dᵢ β` at `x`. -/
theorem roughLaplacian_splitConnection_add_eq_complement {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov.splitConnection P).roughLaplacian (∇ᵀ) β x +
        (r / 4 * (1 + ‖φ x‖ ^ 2 + ‖β x‖ ^ 2)) • β x =
      -(ρ x - P x (ρ x)) - (cov.hom cov).roughLaplacian (∇ᵀ) P x (φ x) +
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i)
          (cov.splitConnection P φ x (b i) + cov.hom cov P x (b i) (φ x)) -
        ∑ i, (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) -
          P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)))) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hPd : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x :=
    hP.mdifferentiableAt hn
  -- `∇ˢ*∇ˢβ = (1 - P) (∇*∇β + ∑ᵢ Dᵢ (∇_{eᵢ} β))`.
  rw [cov.roughLaplacian_splitConnection_of_apply_eq_zero _ hP hPP hβ hPβ x b]
  -- `(1 - P) (∇*∇φ) = (∇*∇P) φ - 2 ∑ᵢ Dᵢ (∇_{eᵢ} φ)`, since `∇*∇(P φ) = ∇*∇φ`.
  have hφL := roughLaplacian_clm_apply (∇ᵀ) cov cov hP hφ x b
  rw [show (fun y ↦ P y (φ y)) = φ from funext hPφ] at hφL
  -- `∇_{eᵢ} φ = ∇ˢ_{eᵢ} φ + Dᵢ φ`.
  have hφi (i : ι) := cov.splitConnection_apply_add_hom_apply_of_apply_eq_self hPd hPP
    (hφ.mdifferentiableAt hn) hPφ (b i)
  -- `(1 - P) Dᵢ (∇_{eᵢ} β) = -(1 - P) Dᵢ Dᵢ β`, since `∇_{eᵢ} β = (1 - P) ∇_{eᵢ} β - Dᵢ β` and
  -- `(1 - P) Dᵢ (1 - P) = 0`.
  have hβi (i : ι) : cov.hom cov P x (b i) (cov β x (b i)) -
      P x (cov.hom cov P x (b i) (cov β x (b i))) =
      -(cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) -
        P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)))) := by
    have hker := cov.apply_hom_apply_eq_self_of_apply_eq_zero hPd hPP (b i)
      (cov.apply_splitConnection_apply_of_apply_eq_zero hPd hPP (hβ.mdifferentiableAt hn) hPβ
        (b i))
    rw [← cov.splitConnection_apply_sub_hom_apply_of_apply_eq_zero hPd hPP
      (hβ.mdifferentiableAt hn) hPβ (b i), map_sub, map_sub, hker]
    abel
  -- The equation, with `∇*∇(φ + β) = ∇*∇φ + ∇*∇β` and `|φ + β|² = |φ|² + |β|²`.
  have heqx := heq
  rw [roughLaplacian_add _ _ hφ hβ, norm_add_sq hPadj (hPφ x) (hPβ x)] at heqx
  have hPeq := congrArg (P x) heqx
  simp only [map_add, map_smul, map_zero, hPφ, hPβ, smul_zero, add_zero] at hPeq
  have hsum : ∑ i, cov.hom cov P x (b i) (cov β x (b i)) -
      P x (∑ i, cov.hom cov P x (b i) (cov β x (b i))) =
      -∑ i, (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) -
        P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)))) := by
    rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hβi i
  simp only [hφi]
  simp only [map_add]
  linear_combination (norm := module) heqx - hPeq - hφL + hsum

variable (hP₁ : ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hK : 0 ≤ K) (hρ : ‖ρ x‖ ≤ K * ‖φ x + β x‖)
include hP₁ hP₂ hK hρ

/-- **The remainder of the projected equation for the canonical component is of lower order.**
Under the hypotheses of `TauCeti.SeibergWitten.roughLaplacian_splitConnection_eq_canonical`, if
`|ρ| ≤ K |φ + β|`, `|∇P| ≤ c₁` and `|∇*∇P| ≤ c₂` at `x`, then

`|∇ˢ*∇ˢφ - (r / 4) (1 - |φ|² - |β|²) φ| ≤ c (|∇ˢβ| + |φ| + |β|)`,   `c = K + c₂ + 2 n (c₁ + c₁²)`,

at `x`, with `n = dim M` and the Hilbert–Schmidt norm `|∇ˢβ|`. -/
theorem norm_roughLaplacian_splitConnection_sub_le_canonical :
    ‖(cov.splitConnection P).roughLaplacian (∇ᵀ) φ x -
        (r / 4 * (1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2)) • φ x‖ ≤
      (K + c₂ + 2 * finrank ℝ E * (c₁ + c₁ ^ 2)) *
        (√((cov.splitConnection P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set G := √((cov.splitConnection P).innerCovariantDerivative β β x)
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hc₂ : 0 ≤ c₂ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₂
  have hproj := isSymmetricProjection_of_apply (hPP x) hPadj
  rw [roughLaplacian_splitConnection_eq_canonical hP hPP hφ hβ hPφ hPβ x hPadj heq b,
    add_sub_cancel_left]
  refine (norm_neg_add_sub_two_smul_sub_le _ _ _ _).trans <| le_trans ?_ <|
    (remainder_arith_le hK hc₁ hc₂ (Nat.cast_nonneg (finrank ℝ E))
      (Real.sqrt_nonneg _ : 0 ≤ G) (norm_nonneg (β x)) (norm_nonneg (φ x))).trans_eq (by ring)
  -- Bound the four terms of the remainder.
  gcongr ?_ + ?_ + 2 * ?_ + ?_
  · refine (hproj.norm_apply_le _).trans <| hρ.trans ?_
    gcongr
    exact (norm_add_le _ _).trans_eq (add_comm _ _)
  · exact ((cov.hom cov).roughLaplacian (∇ᵀ) P x).le_of_opNorm_le hP₂ _
  · refine norm_sum_stdOrthonormalBasis_le x fun i ↦ (norm_hom_apply_le hP₁ b i _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_hom_apply_le hP₁ b i _))
    exact (cov.splitConnection P).norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative β x
      b i
  · refine norm_sum_stdOrthonormalBasis_le x fun i ↦ (hproj.norm_apply_le _).trans <|
      (norm_hom_apply_le hP₁ b i _).trans ?_
    gcongr
    exact norm_hom_apply_le hP₁ b i _

/-- **The remainder of the projected equation for the complementary component is of lower
order.** Under the hypotheses of
`TauCeti.SeibergWitten.norm_roughLaplacian_splitConnection_sub_le_canonical`,

`|∇ˢ*∇ˢβ + (r / 4) (1 + |φ|² + |β|²) β| ≤ c (|∇ˢφ| + |φ| + |β|)`,   `c = K + c₂ + 2 n (c₁ + c₁²)`,

at `x`, with `n = dim M` and the Hilbert–Schmidt norm `|∇ˢφ|`. -/
theorem norm_roughLaplacian_splitConnection_add_le_complement :
    ‖(cov.splitConnection P).roughLaplacian (∇ᵀ) β x +
        (r / 4 * (1 + ‖φ x‖ ^ 2 + ‖β x‖ ^ 2)) • β x‖ ≤
      (K + c₂ + 2 * finrank ℝ E * (c₁ + c₁ ^ 2)) *
        (√((cov.splitConnection P).innerCovariantDerivative φ φ x) + ‖φ x‖ + ‖β x‖) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set G := √((cov.splitConnection P).innerCovariantDerivative φ φ x)
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hc₂ : 0 ≤ c₂ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₂
  have hproj := isSymmetricProjection_of_apply (hPP x) hPadj
  rw [roughLaplacian_splitConnection_add_eq_complement hP hPP hφ hβ hPφ hPβ x hPadj heq b]
  refine (norm_neg_sub_add_two_smul_sub_le _ _ _ _).trans <|
    le_trans ?_ <| remainder_arith_le hK hc₁ hc₂ (Nat.cast_nonneg (finrank ℝ E))
      (Real.sqrt_nonneg _ : 0 ≤ G) (norm_nonneg (φ x)) (norm_nonneg (β x))
  -- Bound the four terms of the remainder.
  gcongr ?_ + ?_ + 2 * ?_ + ?_
  · exact (hproj.norm_sub_apply_le _).trans <| hρ.trans <| by gcongr; exact norm_add_le _ _
  · exact ((cov.hom cov).roughLaplacian (∇ᵀ) P x).le_of_opNorm_le hP₂ _
  · refine norm_sum_stdOrthonormalBasis_le x fun i ↦ (norm_hom_apply_le hP₁ b i _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_hom_apply_le hP₁ b i _))
    exact (cov.splitConnection P).norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative φ x
      b i
  · refine norm_sum_stdOrthonormalBasis_le x fun i ↦ (hproj.norm_sub_apply_le _).trans <|
      (norm_hom_apply_le hP₁ b i _).trans ?_
    gcongr
    exact norm_hom_apply_le hP₁ b i _

end TauCeti.SeibergWitten
