/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ScalarOneForm

/-!
# The complementary Weitzenböck inequality relative to the canonical pair

On a symplectic four-manifold Taubes perturbs the Seiberg–Witten equations of the canonical
`Spinᶜ` structure twisted by a line `E` by a large multiple `r` of the symplectic form, with the
perturbation `F_{A₀}⁺ - i r ω / 4` chosen so that the canonical pair `(A₀, √r u₀)` is a solution
when `E` is trivial. A solution is written through its normalized spinor `χ = α u₀ + β`, with `α`
a section of `E` and `β` orthogonal to the canonical line, and the connection `A₀ + 2 a`. In a
local unitary frame of `E`, `α = f + i g` is a complex function and `a = i θ`, so that the spinor
connection is the reference connection `∇ = ∇_{A₀}` twisted by `θ ⊗ J`, with `J` the
multiplication by `i` (`CovariantDerivative.smulRightOneForm`), and `∇_a α = dα + i θ α`.

The Weitzenböck formula and the curvature equation give Taubes's vector equation

`∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0`,   `∇' = ∇ + θ ⊗ J`,

where `R` is the zeroth-order term, built from the curvature of the reference connection
(`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`).
For the canonical pair the same formula gives `∇*∇u₀ + R u₀ = 0`, since `D_{A₀} u₀ = 0`
(`CovariantDerivative.roughLaplacian_add_eq_zero_of_diracOperator_eq_zero`,
`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`). Because the canonical
pair solves the equations, the projection of the vector equation onto the complement of the
canonical line has no term in `α` alone: pairing it with `β`,

`⟪∇'*∇'β, β⟫ + (r / 4) (|α|² + |β|² + 1) |β|² + ⟪R β, β⟫ = 2 ∑ᵢ ⟪(∇_a α)(eᵢ) · ∇_{eᵢ} u₀, β⟫`

(`TauCeti.SeibergWitten.inner_roughLaplacian_add_mul_norm_sq_add_inner_eq_two_mul_sum`), where a
complex number `z` acts by `z · s = Re z s + Im z J s`. The term `α ∇*∇u₀` of `∇'*∇'(α u₀)`
cancels against `α R u₀`, the twist by `θ` combines with `dα` into `∇_a α`
(`CovariantDerivative.exists_roughLaplacian_addOneForm_smulRightOneForm_eq`), and the terms along
`u₀` and `J u₀` are orthogonal to `β`. Hence

`-Δ|β|² / 2 + |∇'β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇_a α| + |β|)`

with `c = 4 n c₀ + K`, `n = dim M`, for bounds `|∇u₀| ≤ c₀` and `|R| ≤ K`
(`TauCeti.SeibergWitten.`
`neg_laplaceBeltrami_norm_sq_div_two_add_le_complement_of_roughLaplacian_add_eq_zero`). This is
the `β` inequality that Taubes's vacuum rigidity at large parameter takes as input
(`TauCeti.SeibergWitten.ae_norm_eq_zero_and_norm_eq_one_of_integral_one_sub_add_nonpos`). The
inequality for an arbitrary zeroth-order term
(`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_complement`) keeps a term
`c |β| |α|`, which the vacuum rigidity argument cannot absorb.

## Main results

* `TauCeti.SeibergWitten.inner_roughLaplacian_add_mul_norm_sq_add_inner_eq_two_mul_sum`: the
  pairing of the vector equation with `β`, when the canonical pair solves the equations.
* `TauCeti.SeibergWitten.`
  `neg_laplaceBeltrami_norm_sq_div_two_add_le_complement_of_roughLaplacian_add_eq_zero`: the
  resulting Weitzenböck inequality for `|β|²`, with no term in `α` alone.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle CovariantDerivative Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

/-- The norm of `a u + c J u + β`, where `u` is a unit vector, `J` a skew-adjoint endomorphism with
`J² = -1` and `β` is orthogonal to `u` and `J u`: `|a u + c J u + β|² = a² + c² + |β|²`. -/
private theorem norm_smul_add_smul_add_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {J : W →L[ℝ] W} {u β : W} (hJJ : ∀ s, J (J s) = -s)
    (hJskew : ∀ s t, ⟪J s, t⟫ = -⟪s, J t⟫) (hu : ‖u‖ = 1) (huβ : ⟪u, β⟫ = 0)
    (hJuβ : ⟪J u, β⟫ = 0) (a c : ℝ) :
    ‖a • u + c • J u + β‖ ^ 2 = a ^ 2 + c ^ 2 + ‖β‖ ^ 2 := by
  have huJu : ⟪u, J u⟫ = 0 := by
    have h := hJskew u u
    rw [real_inner_comm] at h
    linarith
  have hJuJu : ⟪J u, J u⟫ = 1 := by
    rw [hJskew, hJJ, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, hu, one_pow]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, huβ, hJuβ, huJu, hJuJu,
    real_inner_comm u (J u), real_inner_comm u β, real_inner_comm (J u) β]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (θ : SmoothForm I M ℝ 1) {J R : Π x : M, V x →L[ℝ] V x}
  {u β : Π x : M, V x} {f g : M → ℝ} {r : ℝ}

/-- The rough Laplacian of `α u = f u + g J u` for the twisted connection `∇' = ∇ + θ ⊗ J`, paired
with a vector `β x` orthogonal to `u x` and `J u x`, at a point where `J² = -1`, for a parallel
`J`: `⟪∇'*∇'(α u), β⟫ = f ⟪∇*∇u, β⟫ + g ⟪J ∇*∇u, β⟫ - 2 ∑ᵢ ⟪L(eᵢ) · ∇_{eᵢ} u, β⟫`, with
`L = ∇_a α` and `z · s = Re z s + Im z J s`. -/
private theorem inner_roughLaplacian_smul_add_smul_eq
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJpar : cov.hom cov J = 0) (hu : CMDiff ∞ (T% u)) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) {x : M} (hJJ : ∀ s : V x, J x (J x s) = -s)
    (huβ : ⟪u x, β x⟫ = 0) (hJuβ : ⟪J x (u x), β x⟫ = 0) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - θ.val x ![w] * g x,
      mvfderiv I g x w + θ.val x ![w] * f x⟩) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ⟪(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M)
        (f • u + g • (fun y ↦ J y (u y))) x, β x⟫ =
      f x * ⟪cov.roughLaplacian (leviCivitaConnection I M) u x, β x⟫ +
        g x * ⟪J x (cov.roughLaplacian (leviCivitaConnection I M) u x), β x⟫ -
        2 * ∑ i, ⟪(L (b i)).re • cov u x (b i) + (L (b i)).im • J x (cov u x (b i)), β x⟫ := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set LC := leviCivitaConnection I M
  set Ju : Π y : M, V y := fun y ↦ J y (u y)
  have hJu : CMDiff ∞ (T% Ju) := hJs.clm_bundle_apply hu
  -- `J` is parallel, so it commutes with `∇` and with `∇*∇`.
  have hJcov {s : Π y : M, V y} (hs : CMDiff ∞ (T% s)) (v : TangentSpace I x) :
      cov (fun y ↦ J y (s y)) x v = J x (cov s x v) :=
    covariantDerivative_clm_apply_of_hom_eq_zero cov cov ((hJs x).mdifferentiableAt (by simp))
      ((hs x).mdifferentiableAt (by simp)) (congrFun hJpar x) v
  have hΔJu : cov.roughLaplacian LC Ju x = J x (cov.roughLaplacian LC u x) := by
    rw [roughLaplacian_clm_apply LC cov cov hJs hu x b, hJpar,
      roughLaplacian_eq_zero_of_apply_eq_zero (cov.hom cov) LC hJs hJpar]
    simp
  -- The twisted rough Laplacians of `u` and `J u`, up to multiples of `J u` and `J² u`.
  obtain ⟨c₁, hc₁⟩ := exists_roughLaplacian_addOneForm_smulRightOneForm_eq cov LC θ hJs hu
    (hJcov hu) b
  obtain ⟨c₂, hc₂⟩ := exists_roughLaplacian_addOneForm_smulRightOneForm_eq cov LC θ hJs hJu
    (hJcov hJu) b
  -- The covariant derivative of a section along the gradient of a function.
  have hgrad (h : M → ℝ) (s : Π y : M, V y) :
      cov s x (mgradient I h x) = ∑ i, mvfderiv I h x (b i) • cov s x (b i) := by
    conv_lhs => rw [← b.sum_repr' (mgradient I h x)]
    simp [inner_mgradient_right]
  have hJux : Ju x = J x (u x) := rfl
  have hJucov (v : TangentSpace I x) : cov Ju x v = J x (cov u x v) := hJcov hu v
  rw [roughLaplacian_add _ LC (hf.smul_section hu) (hg.smul_section hJu),
    roughLaplacian_smul _ hf hu, roughLaplacian_smul _ hg hJu, hc₁, hc₂, hΔJu]
  simp only [addOneForm_smulRightOneForm_apply, hgrad, map_add, map_sum, hJux, hJucov,
    inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left, RCLike.conj_to_real, huβ,
    hJuβ, hJJ, hL, sum_inner, map_neg, mul_neg, Finset.sum_neg_distrib, mul_zero, neg_zero,
    add_zero, sub_zero]
  -- Collect the four sums over the basis into the sum of the statement.
  have hS : ∑ i, ((mvfderiv I f x (b i) - θ.val x ![b i] * g x) * ⟪cov u x (b i), β x⟫ +
        (mvfderiv I g x (b i) + θ.val x ![b i] * f x) * ⟪J x (cov u x (b i)), β x⟫) =
      ∑ i, mvfderiv I f x (b i) * ⟪cov u x (b i), β x⟫ -
        g x * ∑ i, θ.val x ![b i] * ⟪cov u x (b i), β x⟫ +
        ∑ i, mvfderiv I g x (b i) * ⟪J x (cov u x (b i)), β x⟫ +
        f x * ∑ i, θ.val x ![b i] * ⟪J x (cov u x (b i)), β x⟫ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hS]
  ring

/-- **The vector equation paired with `β`, relative to the canonical pair.** Let `∇` be a smooth
connection with a smooth parallel field `J` of endomorphisms, with `J² = -1` and `J` skew-adjoint
at `x`, let `∇' = ∇ + θ ⊗ J`, and let `R` be a field of endomorphisms commuting with `J` on `u x`.
Let `u` be a smooth section with `‖u x‖ = 1` solving `∇*∇u + R u = 0` at `x`, and let `β` be a
smooth section with `β x` orthogonal to `u x` and `J u x`. If `χ = f u + g J u + β` solves Taubes's
vector equation `∇'*∇'χ + (r / 4) (|χ|² - 1) χ + (r / 2) β + R χ = 0` at `x`, then for every
orthonormal basis `eᵢ` of `T_x M`

`⟪∇'*∇'β, β⟫ + (r / 4) (f² + g² + |β|² + 1) |β|² + ⟪R β, β⟫`
`    = 2 ∑ᵢ ⟪Re L(eᵢ) ∇_{eᵢ} u + Im L(eᵢ) J ∇_{eᵢ} u, β⟫`

at `x`, where `L = df + i dg + i θ (f + i g)` is the covariant derivative `∇_a α` of
`α = f + i g` for the connection `d + i θ`. The rough Laplacians are built with the Levi-Civita
connection. -/
theorem inner_roughLaplacian_add_mul_norm_sq_add_inner_eq_two_mul_sum
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJpar : cov.hom cov J = 0) (hu : CMDiff ∞ (T% u)) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hβ : CMDiff ∞ (T% β)) {x : M}
    (hJJ : ∀ s : V x, J x (J x s) = -s) (hJskew : ∀ s t : V x, ⟪J x s, t⟫ = -⟪s, J x t⟫)
    (hRJ : R x (J x (u x)) = J x (R x (u x))) (hux : ‖u x‖ = 1) (huβ : ⟪u x, β x⟫ = 0)
    (hJuβ : ⟪J x (u x), β x⟫ = 0)
    (hcan : cov.roughLaplacian (leviCivitaConnection I M) u x + R x (u x) = 0)
    (heq :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M)
          (f • u + g • (fun y ↦ J y (u y)) + β) x +
        (r / 4 * (‖f x • u x + g x • J x (u x) + β x‖ ^ 2 - 1)) •
          (f x • u x + g x • J x (u x) + β x) + (r / 2) • β x +
        R x (f x • u x + g x • J x (u x) + β x) = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - θ.val x ![w] * g x,
      mvfderiv I g x w + θ.val x ![w] * f x⟩) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ⟪(cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M) β x,
        β x⟫ + r / 4 * (f x ^ 2 + g x ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 + ⟪R x (β x), β x⟫ =
      2 * ∑ i, ⟪(L (b i)).re • cov u x (b i) + (L (b i)).im • J x (cov u x (b i)), β x⟫ := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have hJu : CMDiff ∞ (T% (fun y ↦ J y (u y))) := hJs.clm_bundle_apply hu
  -- The vector equation paired with `β`; the canonical component contributes through
  -- `inner_roughLaplacian_smul_add_smul_eq`, and `⟪χ, β⟫ = |β|²`.
  have hpair := congrArg (⟪·, β x⟫) heq
  simp only [inner_add_left, inner_smul_left, inner_zero_left, RCLike.conj_to_real, map_add,
    map_smul, hRJ, huβ, hJuβ, mul_zero, zero_add, real_inner_self_eq_norm_sq] at hpair
  rw [roughLaplacian_add _ _ ((hf.smul_section hu).add_section (hg.smul_section hJu)) hβ,
    inner_add_left, inner_roughLaplacian_smul_add_smul_eq θ hJs hJpar hu hf hg hJJ huβ hJuβ b hL,
    norm_smul_add_smul_add_sq (J := J x) hJJ hJskew hux huβ hJuβ] at hpair
  -- The canonical pair: `⟪∇*∇u + R u, β⟫ = 0` and `⟪J (∇*∇u + R u), β⟫ = 0`.
  have hA := congrArg (⟪·, β x⟫) hcan
  have hA' := congrArg (fun s ↦ ⟪J x s, β x⟫) hcan
  simp only [map_add, inner_add_left, inner_zero_left, map_zero] at hA hA'
  linear_combination hpair - f x * hA - g x * hA'

/-- **The complementary Weitzenböck inequality relative to the canonical pair.** In the setting of
`TauCeti.SeibergWitten.inner_roughLaplacian_add_mul_norm_sq_add_inner_eq_two_mul_sum`, with `∇`
metric and `J` skew-adjoint everywhere, suppose that `|∇u| ≤ c₀` and `|R| ≤ K` at `x`. Then

`-Δ|β|² / 2 + |∇'β|²_HS + (r / 4) (f² + g² + |β|² + 1) |β|² ≤ (4 n c₀ + K) |β| (|L| + |β|)`

at `x`, with `n = dim M`, where `|∇'β|²_HS = ⟪∇'β, ∇'β⟫` is the squared Hilbert–Schmidt norm and
`|L|` the operator norm of the covariant derivative `L = ∇_a α` of `α = f + i g`. Unlike
`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_complement`, the right side has
no term in `α` alone. -/
theorem neg_laplaceBeltrami_norm_sq_div_two_add_le_complement_of_roughLaplacian_add_eq_zero
    [IsContMDiffRiemannianBundle I ∞ F V] (hcov : cov.IsMetricCompatible)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJpar : cov.hom cov J = 0) (hJskew : ∀ y (s t : V y), ⟪J y s, t⟫ = -⟪s, J y t⟫)
    (hu : CMDiff ∞ (T% u)) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hβ : CMDiff ∞ (T% β)) {x : M} (hJJ : ∀ s : V x, J x (J x s) = -s)
    (hRJ : R x (J x (u x)) = J x (R x (u x))) (hux : ‖u x‖ = 1) (huβ : ⟪u x, β x⟫ = 0)
    (hJuβ : ⟪J x (u x), β x⟫ = 0) {c₀ K : ℝ} (hc₀ : ‖cov u x‖ ≤ c₀) (hR : ‖R x‖ ≤ K)
    (hcan : cov.roughLaplacian (leviCivitaConnection I M) u x + R x (u x) = 0)
    (heq :
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
      (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian (leviCivitaConnection I M)
          (f • u + g • (fun y ↦ J y (u y)) + β) x +
        (r / 4 * (‖f x • u x + g x • J x (u x) + β x‖ ^ 2 - 1)) •
          (f x • u x + g x • J x (u x) + β x) + (r / 2) • β x +
        R x (f x • u x + g x • J x (u x) + β x) = 0)
    {L : TangentSpace I x →L[ℝ] ℂ}
    (hL : ∀ w, L w = ⟨mvfderiv I f x w - θ.val x ![w] * g x,
      mvfderiv I g x w + θ.val x ![w] * f x⟩) :
    -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 +
        (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative β β x +
        r / 4 * (f x ^ 2 + g x ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
      (4 * finrank ℝ E * c₀ + K) * ‖β x‖ * (‖L‖ + ‖β x‖) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcov' := hcov.addOneForm_smulRightOneForm θ hJskew
  -- `-Δ|β|² / 2 + |∇'β|²_HS = ⟪∇'*∇'β, β⟫`.
  have hΔ := hcov'.laplaceBeltrami_norm_sq hβ x b
  have hHS : (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative β β x =
      ∑ i, ‖cov.addOneForm (smulRightOneForm θ J) β x (b i)‖ ^ 2 := by
    simp only [innerCovariantDerivative_eq_sum _ β β x b, real_inner_self_eq_norm_sq]
  have hA := inner_roughLaplacian_add_mul_norm_sq_add_inner_eq_two_mul_sum θ hJs hJpar hu hf hg
    hβ hJJ (hJskew x) hRJ hux huβ hJuβ hcan heq b hL
  -- Each term of the sum is at most `2 |L| c₀ |β|`, since `J` is an isometry at `x`.
  have hJnorm (v : V x) : ‖J x v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hJskew, hJJ, inner_neg_right, neg_neg]
  have hL₀ : 0 ≤ ‖L‖ := L.opNorm_nonneg
  have hc₀' : 0 ≤ c₀ := (cov u x).opNorm_nonneg.trans hc₀
  have hterm (i : Fin (finrank ℝ (TangentSpace I x))) :
      ⟪(L (b i)).re • cov u x (b i) + (L (b i)).im • J x (cov u x (b i)), β x⟫ ≤
        2 * ‖L‖ * c₀ * ‖β x‖ := by
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hLi : ‖L (b i)‖ ≤ ‖L‖ := by simpa [hbi] using L.le_opNorm (b i)
    have hDi : ‖cov u x (b i)‖ ≤ c₀ :=
      ((cov u x).le_opNorm (b i)).trans (by rw [hbi, mul_one]; exact hc₀)
    have hre : |(L (b i)).re| ≤ ‖L‖ := (Complex.abs_re_le_norm _).trans hLi
    have him : |(L (b i)).im| ≤ ‖L‖ := (Complex.abs_im_le_norm _).trans hLi
    calc _ ≤ ‖(L (b i)).re • cov u x (b i) + (L (b i)).im • J x (cov u x (b i))‖ * ‖β x‖ :=
          real_inner_le_norm _ _
      _ ≤ (|(L (b i)).re| * ‖cov u x (b i)‖ + |(L (b i)).im| * ‖cov u x (b i)‖) * ‖β x‖ := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, hJnorm, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖L‖ * c₀ + ‖L‖ * c₀) * ‖β x‖ := by gcongr
      _ = 2 * ‖L‖ * c₀ * ‖β x‖ := by ring
  have hsum : ∑ i, ⟪(L (b i)).re • cov u x (b i) + (L (b i)).im • J x (cov u x (b i)), β x⟫ ≤
      finrank ℝ E * (2 * ‖L‖ * c₀ * ‖β x‖) := by
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    simp
  -- The zeroth-order term: `-⟪R β, β⟫ ≤ K |β|²`.
  have hRβ : -⟪R x (β x), β x⟫ ≤ K * ‖β x‖ ^ 2 := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    calc ‖R x (β x)‖ * ‖β x‖ ≤ ‖R x‖ * ‖β x‖ * ‖β x‖ := by gcongr; exact (R x).le_opNorm _
      _ ≤ K * ‖β x‖ * ‖β x‖ := by gcongr
      _ = K * ‖β x‖ ^ 2 := by ring
  have hK : 0 ≤ K := (norm_nonneg _).trans hR
  nlinarith [norm_nonneg (β x), mul_nonneg (mul_nonneg hK (norm_nonneg (β x))) hL₀,
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)
      hc₀') (norm_nonneg (β x))) (norm_nonneg (β x))]

end TauCeti.SeibergWitten
