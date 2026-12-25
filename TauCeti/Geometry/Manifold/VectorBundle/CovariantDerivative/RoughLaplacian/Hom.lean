/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Composition
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Extension
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# The rough Laplacian of a homomorphism and Hamilton's maximum principle

Let `∇'` and `∇` be smooth connections on vector bundles `V'` and `V` over a Riemannian manifold,
with `V'` of finite rank, and give `Hom(V', V)` the induced connection
(`CovariantDerivative.hom`). For a smooth homomorphism `A : V' → V` and a smooth section `s` of
`V'`, tracing the Leibniz rule for the second covariant derivative
(`CovariantDerivative.secondCovariantDerivative_clm_apply`) gives

`∇*∇(A s) = (∇*∇A) s - 2 ∑ᵢ (∇_{eᵢ} A)(∇'_{eᵢ} s) + A (∇'*∇' s)`

for every orthonormal basis `eᵢ` of the tangent space
(`CovariantDerivative.roughLaplacian_clm_apply`). The same rule for a composition of
homomorphisms `C : V'' → V'` and `B : V' → V` reads
`∇*∇(B ∘ C) = (∇*∇B) ∘ C - 2 ∑ᵢ (∇_{eᵢ} B) ∘ (∇_{eᵢ} C) + B ∘ (∇*∇C)`
(`CovariantDerivative.roughLaplacian_clm_comp`). So the commutator of the rough Laplacian with a
bundle map is a first-order operator whose coefficients are the first two covariant derivatives of
the map. For normed fibres this bounds it pointwise
(`CovariantDerivative.norm_roughLaplacian_clm_apply_sub_le`):

`|∇*∇(A s) - A (∇'*∇' s)| ≤ |∇*∇A| |s| + 2 n |∇A| |∇'s|`,  `n = dim M`.

For instance, if `A` is a field of projections that is not parallel, the rough Laplacian of a
section of its image need not lie in the image; this estimate controls the defect by `|s|` and
`|∇'s|` alone.

For an endomorphism field `A` of a Riemannian bundle `V` with a metric connection, and a section
`s` with `∇s (x) = 0`, the Laplace–Beltrami operator `Δ = div ∘ grad` of `⟪A s, s⟫` at `x` is

`Δ ⟪A s, s⟫ = -⟪(∇*∇A) s, s⟫ - ⟪A ∇*∇s, s⟫ - ⟪A s, ∇*∇s⟫`

(`CovariantDerivative.IsMetricCompatible.laplaceBeltrami_inner_clm_apply_of_cov_eq_zero`). If
moreover `A x` is symmetric with eigenvector `s x` of eigenvalue `c`, and `⟪A s, s⟫ ≥ c |s|²`
near `x` with equality at `x`, then `Δ (c |s|²) ≤ Δ ⟪A s, s⟫` at `x`, and the two terms in
`∇*∇s` cancel against `c Δ |s|²`. What remains is the sign `⟪(∇*∇A) s, s⟫ ≤ 0` at `x`
(`CovariantDerivative.IsMetricCompatible.inner_roughLaplacian_hom_apply_nonpos`).

For a scalar lower bound varying over the manifold, subtract the bound times the identity.
At contact the shifted quadratic form has a local minimum; its first derivative also vanishes,
giving a comparison for the drifted Laplacians.

This is the key step of **Hamilton's maximum principle for symmetric tensors**. On a compact
boundaryless Riemannian manifold, let `A` be a smooth field of symmetric endomorphisms of the
tangent bundle. The quadratic form `⟪A v, v⟫` attains its minimum `m` on the compact unit tangent
bundle at some unit vector `v ∈ T_x M`, which is then an eigenvector of `A x` for its least
eigenvalue `m`; by `TauCeti.Manifold.exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero`
it extends to a smooth vector field parallel at `x`. Hence, if `⟪(∇*∇A) v, v⟫ > 0` at every such
minimizing unit vector whose value is below `-C`, then `A ≥ -C`, that is
`-C |u|² ≤ ⟪A u, u⟫` for every tangent vector `u`
(`TauCeti.Manifold.forall_le_inner_apply_self_of_inner_roughLaplacian_pos`). The least eigenvalue
of `A` is never differentiated, so crossings of eigenvalues cause no difficulty.

`TauCeti.Manifold.forall_le_apply_self_of_laplaceBeltrami_neg` is the version for a family of
bilinear forms on one fixed vector space, where `Δ` acts on the coefficients. The version here
is intrinsic: the hypothesis is stated with the rough Laplacian of `A` for the connection induced
by the Levi-Civita connection, as it is computed from Weitzenböck formulas. In Taubes's analysis
of the large-parameter Seiberg–Witten equations on a symplectic four-manifold, `A` is the
Hermitian part of the curvature of the connection on the twisting line, viewed as an endomorphism
through the metric, and the lower bound `A ≥ -C` gives the refined bound on the anti-self-dual
curvature (`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le`).

## Main results

* `CovariantDerivative.roughLaplacian_clm_apply`: the Leibniz rule for `∇*∇(A s)`.
* `CovariantDerivative.roughLaplacian_clm_comp`: the Leibniz rule for `∇*∇(B ∘ C)`.
* `CovariantDerivative.IsMetricCompatible.laplaceBeltrami_inner_clm_apply_of_cov_eq_zero`:
  `Δ ⟪A s, s⟫` at a point where `s` is parallel.
* `CovariantDerivative.IsMetricCompatible.inner_roughLaplacian_hom_apply_nonpos`:
  `⟪(∇*∇A) s, s⟫ ≤ 0` where `s` is parallel and minimizes the quadratic form of `A`.
* `CovariantDerivative.IsMetricCompatible.forall_le_inner_apply_self_of_inner_roughLaplacian_pos`:
* `CovariantDerivative.norm_roughLaplacian_clm_apply_sub_le`: the pointwise commutator bound.
  Hamilton's maximum principle `A ≥ -C` for a bundle whose vectors extend to sections parallel
  at their base point.
* `TauCeti.Manifold.forall_le_inner_apply_self_of_inner_roughLaplacian_pos`: Hamilton's maximum
  principle `A ≥ -C` for a field of symmetric endomorphisms of the tangent bundle.

## References

* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 4 (the maximum principle for symmetric tensors).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (induced connections and second covariant derivatives).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Bundle FiberBundle Filter Module
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))

section Algebraic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
  [∀ x, ContinuousSMul ℝ (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (cov' : _root_.CovariantDerivative I F' V') [ContMDiffCovariantDerivative cov' ∞]
  {A : Π x : M, V' x →L[ℝ] V x} {s : Π x : M, V' x}

/-- **Leibniz rule for the rough Laplacian of a homomorphism applied to a section.** For a smooth
homomorphism `A : V' → V`, a smooth section `s` of `V'` and an orthonormal basis `eᵢ` of the
tangent space at `x`,
`∇*∇(A s) = (∇*∇A) s - 2 ∑ᵢ (∇_{eᵢ} A)(∇'_{eᵢ} s) + A (∇'*∇' s)`, where `∇*∇A` is the rough
Laplacian for the induced connection on `Hom(V', V)`. -/
theorem roughLaplacian_clm_apply
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F) (E := fun z ↦ V' z →L[ℝ] V z) y (A y)))
    (hs : CMDiff ∞ (T% s)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.roughLaplacian covT (fun y ↦ A y (s y)) x =
      (cov'.hom cov).roughLaplacian covT A x (s x) -
        (2 : ℝ) • ∑ i, cov'.hom cov A x (b i) (cov' s x (b i)) +
          A x (cov'.roughLaplacian covT s x) := by
  rw [roughLaplacian_eq_sum cov covT _ x b, roughLaplacian_eq_sum (cov'.hom cov) covT _ x b,
    roughLaplacian_eq_sum cov' covT _ x b]
  simp only [secondCovariantDerivative_clm_apply cov covT cov' hA hs, Finset.sum_add_distrib,
    neg_apply, sum_apply, map_neg, map_sum]
  module

variable {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F''] [FiniteDimensional ℝ F'']
  {V'' : M → Type*} [TopologicalSpace (TotalSpace F'' V'')]
  [∀ x, AddCommGroup (V'' x)] [∀ x, Module ℝ (V'' x)]
  [∀ x, TopologicalSpace (V'' x)] [∀ x, IsTopologicalAddGroup (V'' x)]
  [∀ x, ContinuousSMul ℝ (V'' x)] [FiberBundle F'' V''] [VectorBundle ℝ F'' V'']
  [ContMDiffVectorBundle ∞ F'' V'' I]
  (cov'' : _root_.CovariantDerivative I F'' V'') [ContMDiffCovariantDerivative cov'' ∞]
  {B : Π x : M, V' x →L[ℝ] V x} {C : Π x : M, V'' x →L[ℝ] V' x}

/-- **Leibniz rule for the rough Laplacian of a composition of homomorphisms.** For smooth
homomorphisms `C : V'' → V'` and `B : V' → V` and an orthonormal basis `eᵢ` of the tangent space
at `x`, `∇*∇(B ∘ C) = (∇*∇B) ∘ C - 2 ∑ᵢ (∇_{eᵢ} B) ∘ (∇_{eᵢ} C) + B ∘ (∇*∇C)`, each rough
Laplacian taken for the connection induced on the relevant `Hom` bundle. -/
theorem roughLaplacian_clm_comp
    (hB : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F) (E := fun z ↦ V' z →L[ℝ] V z) y (B y)))
    (hC : ContMDiff I (I.prod 𝓘(ℝ, F'' →L[ℝ] F')) ∞
      (fun y ↦ TotalSpace.mk' (F'' →L[ℝ] F') (E := fun z ↦ V'' z →L[ℝ] V' z) y (C y)))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov''.hom cov).roughLaplacian covT (fun y ↦ (B y).comp (C y)) x =
      ((cov'.hom cov).roughLaplacian covT B x).comp (C x) -
        (2 : ℝ) • ∑ i, (cov'.hom cov B x (b i)).comp (cov''.hom cov' C x (b i)) +
          (B x).comp ((cov''.hom cov').roughLaplacian covT C x) := by
  rw [roughLaplacian_eq_sum _ covT _ x b, (cov'.hom cov).roughLaplacian_eq_sum covT B x b,
    (cov''.hom cov').roughLaplacian_eq_sum covT C x b]
  simp only [secondCovariantDerivative_comp cov'' cov' cov covT hC hB x,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    Finset.sum_add_distrib]
  module

end Algebraic

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, NormedAddCommGroup (V' x)] [∀ x, NormedSpace ℝ (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (cov' : _root_.CovariantDerivative I F' V') [ContMDiffCovariantDerivative cov' ∞]
  {A : Π x : M, V' x →L[ℝ] V x} {s : Π x : M, V' x}

/-- **The commutator of the rough Laplacian with a homomorphism.** For a smooth homomorphism
`A : V' → V` and a smooth section `s` of `V'` over a Riemannian manifold of dimension `n`,
`|∇*∇(A s) - A (∇'*∇' s)| ≤ |∇*∇A| |s| + 2 n |∇A| |∇'s|`, with operator norms on the right. -/
theorem norm_roughLaplacian_clm_apply_sub_le
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F) (E := fun z ↦ V' z →L[ℝ] V z) y (A y)))
    (hs : CMDiff ∞ (T% s)) (x : M) :
    ‖cov.roughLaplacian covT (fun y ↦ A y (s y)) x - A x (cov'.roughLaplacian covT s x)‖ ≤
      ‖(cov'.hom cov).roughLaplacian covT A x‖ * ‖s x‖ +
        2 * finrank ℝ E * ‖cov'.hom cov A x‖ * ‖cov' s x‖ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [roughLaplacian_clm_apply covT cov cov' hA hs x b, add_sub_cancel_right]
  -- Each term of the sum has norm at most `|∇A| |∇'s|`, as the `eᵢ` are unit vectors.
  have hterm (i) : ‖cov'.hom cov A x (b i) (cov' s x (b i))‖ ≤
      ‖cov'.hom cov A x‖ * ‖cov' s x‖ := by
    calc _ ≤ ‖cov'.hom cov A x (b i)‖ * ‖cov' s x (b i)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖cov'.hom cov A x‖ * ‖b i‖) * (‖cov' s x‖ * ‖b i‖) := by
          gcongr
          · exact ContinuousLinearMap.le_opNorm _ _
          · exact ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [b.orthonormal.1 i]; ring
  have hsum : ‖∑ i, cov'.hom cov A x (b i) (cov' s x (b i))‖ ≤
      finrank ℝ E * (‖cov'.hom cov A x‖ * ‖cov' s x‖) :=
    TauCeti.norm_sum_fin_finrank_tangentSpace_le x hterm
  calc _ ≤ ‖(cov'.hom cov).roughLaplacian covT A x (s x)‖ +
        ‖(2 : ℝ) • ∑ i, cov'.hom cov A x (b i) (cov' s x (b i))‖ := norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_smul, Real.norm_two]
        have := ContinuousLinearMap.le_opNorm ((cov'.hom cov).roughLaplacian covT A x) (s x)
        nlinarith

end Normed

end CovariantDerivative

private theorem eq_smul_of_unit_minimum {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {A : W →L[ℝ] W} {v : W}
    (hsym : (A : W →ₗ[ℝ] W).IsSymmetric) (hv : ‖v‖ = 1)
    (hmin : ∀ w : W, ‖w‖ = 1 → ⟪A v, v⟫ ≤ ⟪A w, w⟫) :
    A v = ⟪A v, v⟫ • v := by
  have hext : IsMinOn A.reApplyInnerSelf (Metric.sphere 0 ‖v‖) v := fun w hw ↦ by
    have hw1 : ‖w‖ = 1 := by simpa [hv] using hw
    change A.reApplyInnerSelf v ≤ A.reApplyInnerSelf w
    simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real] using hmin w hw1
  simpa [ContinuousLinearMap.reApplyInnerSelf_apply, hv] using
    hsym.isSelfAdjoint.eq_smul_self_of_isLocalExtrOn (Or.inl hext.isLocalMinOn)

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {A : Π x : M, V x →L[ℝ] V x} {s : Π x : M, V x}

/-- **The Laplacian of the quadratic form of an endomorphism field at a parallel point.** For a
metric connection on a Riemannian bundle `V`, a smooth endomorphism field `A` and a smooth section
`s` with `∇s (x) = 0`, the Laplace–Beltrami operator of `⟪A s, s⟫` at `x` is
`-⟪(∇*∇A) s, s⟫ - ⟪A ∇*∇s, s⟫ - ⟪A s, ∇*∇s⟫`, where `∇*∇` is the rough Laplacian built with the
Levi-Civita connection and `A` is differentiated with the induced connection on `Hom(V, V)`. -/
theorem laplaceBeltrami_inner_clm_apply_of_cov_eq_zero (hcov : cov.IsMetricCompatible)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hs : CMDiff ∞ (T% s)) {x : M} (hs₀ : cov s x = 0) :
    TauCeti.Manifold.laplaceBeltrami I (fun y ↦ ⟪A y (s y), s y⟫) x =
      -⟪(cov.hom cov).roughLaplacian (leviCivitaConnection I M) A x (s x), s x⟫ -
        ⟪A x (cov.roughLaplacian (leviCivitaConnection I M) s x), s x⟫ -
        ⟪A x (s x), cov.roughLaplacian (leviCivitaConnection I M) s x⟫ := by
  set LC := leviCivitaConnection I M
  set t : Π y : M, V y := fun y ↦ A y (s y) with ht_def
  have ht : CMDiff ∞ (T% t) := hA.clm_bundle_apply hs
  have hp : CMDiff ∞ (T% (t + s)) := ht.add_section hs
  have hm : CMDiff ∞ (T% (t - s)) := ht.sub_section hs
  -- Polarization: `⟪A s, s⟫ = (‖A s + s‖² - ‖A s - s‖²) / 4`.
  have hpol : (fun y ↦ ⟪A y (s y), s y⟫) =
      (1 / 4 : ℝ) • ((fun y ↦ ‖(t + s) y‖ ^ 2) - fun y ↦ ‖(t - s) y‖ ^ 2) := by
    funext y
    simp only [ht_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_comm (s y) (A y (s y))]
    ring
  have hsq : ∀ {σ : Π y : M, V y}, CMDiff ∞ (T% σ) →
      ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖σ y‖ ^ 2) := fun hσ ↦
    ((TauCeti.contMDiff_norm_sq_bundle I ∞ F V).comp hσ).of_le (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcovt : ∀ i, cov (t + s) x (b i) = cov (t - s) x (b i) := fun i ↦ by
    rw [cov.isCovariantDerivativeOnUniv.add ((ht x).mdifferentiableAt (by simp))
      ((hs x).mdifferentiableAt (by simp)),
      cov.isCovariantDerivativeOnUniv.sub ((ht x).mdifferentiableAt (by simp))
      ((hs x).mdifferentiableAt (by simp)), hs₀]
    simp
  have hRt : cov.roughLaplacian LC t x =
      (cov.hom cov).roughLaplacian LC A x (s x) + A x (cov.roughLaplacian LC s x) := by
    rw [ht_def, roughLaplacian_clm_apply LC cov cov hA hs x b, hs₀]
    simp
  have hd : ContMDiff I 𝓘(ℝ) 2 ((fun y ↦ ‖(t + s) y‖ ^ 2) - fun y ↦ ‖(t - s) y‖ ^ 2) :=
    (hsq hp).sub (hsq hm)
  rw [hpol, TauCeti.Manifold.laplaceBeltrami_smul I _ hd,
    TauCeti.Manifold.laplaceBeltrami_sub I (hsq hp) (hsq hm),
    hcov.laplaceBeltrami_norm_sq hp x b, hcov.laplaceBeltrami_norm_sq hm x b,
    roughLaplacian_add cov LC ht hs, roughLaplacian_sub cov LC ht hs, hRt]
  simp only [hcovt, Pi.add_apply, Pi.sub_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  rw [real_inner_comm (cov.roughLaplacian LC s x) (t x)]
  ring

variable [I.Boundaryless]

/-- **The rough Laplacian of an endomorphism field at a minimizing parallel vector.** On a
boundaryless manifold, let `A` be a smooth endomorphism field of a Riemannian bundle with a metric
connection, and `s` a smooth section with `∇s (x) = 0`. If `A x` is symmetric with eigenvector
`s x` of eigenvalue `c`, and `c ‖s y‖² ≤ ⟪A y (s y), s y⟫` for `y` near `x`, then
`⟪(∇*∇A) (s x), s x⟫ ≤ 0`. This is the pointwise step of Hamilton's maximum principle: the
function `⟪A s, s⟫ - c ‖s‖²` has a local minimum `0` at `x`, and its Laplacian there is
`-⟪(∇*∇A) s, s⟫`. -/
theorem inner_roughLaplacian_hom_apply_nonpos (hcov : cov.IsMetricCompatible)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hs : CMDiff ∞ (T% s)) {x : M} (hs₀ : cov s x = 0)
    (hsym : (A x : V x →ₗ[ℝ] V x).IsSymmetric) {c : ℝ} (heig : A x (s x) = c • s x)
    (hle : ∀ᶠ y in 𝓝 x, c * ‖s y‖ ^ 2 ≤ ⟪A y (s y), s y⟫) :
    ⟪(cov.hom cov).roughLaplacian (leviCivitaConnection I M) A x (s x), s x⟫ ≤ 0 := by
  have hf : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ⟪A y (s y), s y⟫) :=
    ((hA.clm_bundle_apply hs).inner_bundle hs).of_le (by simp)
  have hn : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖s y‖ ^ 2) :=
    ((TauCeti.contMDiff_norm_sq_bundle I ∞ F V).comp hs).of_le (by simp)
  have hcn : ContMDiff I 𝓘(ℝ) 2 (c • fun y ↦ ‖s y‖ ^ 2) :=
    ((contMDiff_const (c := c)).mul hn : ContMDiff I 𝓘(ℝ) 2 fun y ↦ c * ‖s y‖ ^ 2)
  -- `c ‖s‖²` touches `⟪A s, s⟫` from below at `x`.
  have hlap := TauCeti.Manifold.laplaceBeltrami_le_laplaceBeltrami_of_eventuallyLE hcn.contMDiffAt
    hf.contMDiffAt BoundarylessManifold.isInteriorPoint hle (by simp [heig, real_inner_smul_left])
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h0 : ∑ i, ‖(0 : TangentSpace I x →L[ℝ] V x) (b i)‖ ^ 2 = 0 := by simp
  rw [TauCeti.Manifold.laplaceBeltrami_smul I c hn, hcov.laplaceBeltrami_norm_sq hs x b, hs₀, h0,
    hcov.laplaceBeltrami_inner_clm_apply_of_cov_eq_zero hA hs hs₀] at hlap
  set R := cov.roughLaplacian (leviCivitaConnection I M) s x
  -- Since `A x` is symmetric with eigenvector `s x`, both terms in `∇*∇s` are `c ⟪∇*∇s, s⟫`.
  have h1 : ⟪A x R, s x⟫ = c * ⟪R, s x⟫ := by
    have h := hsym R (s x)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [h, heig, real_inner_smul_right]
  rw [h1, heig, real_inner_smul_left, real_inner_comm R (s x)] at hlap
  linarith

/-- **Hamilton's maximum principle for a field of symmetric endomorphisms of a bundle.** On a
compact boundaryless Riemannian manifold, let `V` be a Riemannian bundle with a metric connection
in which every vector `v ∈ V x` is the value at `x` of a smooth section parallel at `x`, and let
`A` be a smooth field of symmetric endomorphisms of `V`. Suppose that at every point `x` and every
unit vector `v ∈ V x` minimizing `⟪A y w, w⟫` over all unit vectors `w ∈ V y` of the bundle, with
`⟪A x v, v⟫ < -C`, the rough Laplacian satisfies `⟪(∇*∇A) v, v⟫ > 0`. Then `A ≥ -C`:
`-C ‖u‖² ≤ ⟪A x u, u⟫` for every `u ∈ V x`.

The tangent bundle with its Levi-Civita connection has the required parallel extensions
(`TauCeti.Manifold.exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero`), which gives
`TauCeti.Manifold.forall_le_inner_apply_self_of_inner_roughLaplacian_pos`. -/
theorem forall_le_inner_apply_self_of_inner_roughLaplacian_pos [CompactSpace M]
    (hcov : cov.IsMetricCompatible)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (A x)))
    (hsym : ∀ x, (A x : V x →ₗ[ℝ] V x).IsSymmetric)
    (hpar : ∀ x (v : V x), ∃ s : Π y : M, V y, CMDiff ∞ (T% s) ∧ s x = v ∧ cov s x = 0)
    {C : ℝ} (h : ∀ x (v : V x), ‖v‖ = 1 →
      (∀ y (w : V y), ‖w‖ = 1 → ⟪A x v, v⟫ ≤ ⟪A y w, w⟫) → ⟪A x v, v⟫ < -C →
      0 < ⟪(cov.hom cov).roughLaplacian (leviCivitaConnection I M) A x v, v⟫)
    (x : M) : ∀ u : V x, -C * ‖u‖ ^ 2 ≤ ⟪A x u, u⟫ := by
  intro u
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
      (V := V)
  by_contra! hlt
  have hu : u ≠ 0 := by rintro rfl; simp at hlt
  -- The quadratic form attains its minimum `m` on the compact unit sphere bundle.
  have hf : Continuous fun q : TotalSpace F V ↦ ⟪A q.proj q.snd, q.snd⟫ := by
    have hid : Continuous fun q : TotalSpace F V ↦ TotalSpace.mk' F q.proj q.snd :=
      continuous_id.congr fun q ↦ (TotalSpace.eta q).symm
    have hAc : Continuous fun q : TotalSpace F V ↦
        TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) q.proj (A q.proj) :=
      hA.continuous.comp (FiberBundle.continuous_proj F V)
    exact (hAc.clm_bundle_apply hid).inner_bundle hid
  have hsmul (y : M) (w : V y) (t : ℝ) :
      ⟪A y (t • w), t • w⟫ = t ^ 2 * ⟪A y w, w⟫ := by
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  obtain ⟨x₀, v₀, hv₀, hmin⟩ := TauCeti.exists_unit_norm_mul_sq_le_bundle hf hsmul hu
  set m := ⟪A x₀ v₀, v₀⟫
  have hmC : m < -C := by nlinarith [hmin x u, (by positivity : 0 < ‖u‖ ^ 2)]
  -- The minimizing unit vector is an eigenvector, and extends to a section parallel at `x₀`.
  have heig : A x₀ v₀ = m • v₀ := by
    have : FiniteDimensional ℝ (V x₀) := VectorBundle.finiteDimensional ℝ F V x₀
    have : CompleteSpace (V x₀) := FiniteDimensional.completeSpace ℝ (V x₀)
    exact eq_smul_of_unit_minimum (hsym x₀) hv₀ fun w hw ↦ by
      simpa [hw] using hmin x₀ w
  obtain ⟨s, hs, hsx, hs₀⟩ := hpar x₀ v₀
  have hle := hcov.inner_roughLaplacian_hom_apply_nonpos hA hs hs₀ (hsym x₀)
    (c := m) (by rw [hsx]; exact heig) (Filter.Eventually.of_forall fun y ↦ hmin y (s y))
  rw [hsx] at hle
  have hpos := h x₀ v₀ hv₀ (fun y w hw ↦ by simpa [hw] using hmin y w) hmC
  linarith

end CovariantDerivative.IsMetricCompatible

namespace TauCeti.Manifold

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M

omit [T2Space M] in
private theorem inner_hom_apply_eq_zero_of_nonneg
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {s : Π y : M, TangentSpace I y} {x : M}
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (B y)) x)
    (hs : MDiffAt (T% s) x) (hs₀ : ∇ s x = 0) (hzero : B x (s x) = 0)
    (hle : ∀ᶠ y in 𝓝 x, 0 ≤ ⟪B y (s y), s y⟫) (w : TangentSpace I x) :
    ⟪(∇.hom ∇) B x w (s x), s x⟫ = 0 := by
  have hmin : IsLocalMin (fun y ↦ ⟪s y, B y (s y)⟫) x := by
    have h₀ : ⟪s x, B x (s x)⟫ = 0 := by simp [hzero]
    filter_upwards [hle] with y hy
    simpa only [h₀, real_inner_comm (B y (s y)) (s y)] using hy
  have hcrit := TauCeti.mem_criticalPoints.mp
    (hmin.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint)
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  rw [real_inner_comm, hcov.inner_hom_apply_eq_mvfderiv_inner (covV := ∇) hB hs hs hs₀ hs₀ w,
    hcrit, zero_apply]

/-- At contact with a smooth scalar lower bound, the drifted Laplacian of a tangent
endomorphism field in the unit contact direction is at least the drifted Laplacian of the
bound. The endomorphism only needs to be symmetric at the contact point. -/
theorem laplaceBeltrami_sub_mvfderiv_le_neg_inner_roughLaplacian_sub_inner_hom_of_contact
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {x : M} (hsym : (A x : TangentSpace I x →ₗ[ℝ] TangentSpace I x).IsSymmetric)
    {v : TangentSpace I x} (hv : ‖v‖ = 1) (heq : ⟪A x v, v⟫ = φ x)
    (hle : ∀ᶠ y in 𝓝 x, ∀ u : TangentSpace I y, φ y * ‖u‖ ^ 2 ≤ ⟪A y u, u⟫)
    (w : TangentSpace I x) :
    laplaceBeltrami I φ x - mvfderiv I φ x w ≤
      -⟪(∇.hom ∇).roughLaplacian ∇ A x v, v⟫ - ⟪(∇.hom ∇) A x w v, v⟫ := by
  have heig : A x v = φ x • v := by
    rw [← heq]
    exact eq_smul_of_unit_minimum hsym hv fun u hu ↦ by
      simpa only [heq, hu, one_pow, mul_one] using hle.self_of_nhds u
  obtain ⟨s, hs, hsx, hs₀⟩ := exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero x v
  let G (y : M) := ContinuousLinearMap.id ℝ (TangentSpace I y)
  let B := A - φ • G
  have hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (G y)) :=
    TauCeti.contMDiff_id_endomorphism
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (B y)) :=
    hA.sub_section (hφ.smul_section hG)
  have hsymB : (B x : TangentSpace I x →ₗ[ℝ] TangentSpace I x).IsSymmetric := fun u z ↦ by
    simp only [B, G, Pi.sub_apply, Pi.smul_apply', ContinuousLinearMap.coe_coe,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    exact congrArg (· - φ x * ⟪u, z⟫) (hsym u z)
  have heigB : B x (s x) = (0 : ℝ) • s x := by simp [B, G, hsx, heig]
  have hleB : ∀ᶠ y in 𝓝 x, (0 : ℝ) * ‖s y‖ ^ 2 ≤ ⟪B y (s y), s y⟫ := by
    filter_upwards [hle] with y hy
    simpa only [B, G, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, zero_mul] using sub_nonneg.mpr (hy (s y))
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hlap := hcov.inner_roughLaplacian_hom_apply_nonpos hB hs hs₀ hsymB heigB hleB
  have hpar : (∇.hom ∇) G = 0 := funext ∇.hom_id
  rw [(∇.hom ∇).roughLaplacian_sub_smul_of_parallel ∇
    (isLeviCivitaConnection_leviCivitaConnection I) hA hG hpar hφ x, hsx] at hlap
  simp only [G, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hlap
  have hd := inner_hom_apply_eq_zero_of_nonneg (hB.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) hs₀ (by simpa only [zero_smul] using heigB)
    (by simpa only [zero_mul] using hleB) w
  rw [hsx] at hd
  dsimp only [B] at hd
  rw [(∇.hom ∇).isCovariantDerivativeOnUniv.sub (hA.mdifferentiableAt (by simp))
    ((hφ.smul_section hG).mdifferentiableAt (by simp)),
    (∇.hom ∇).isCovariantDerivativeOnUniv.leibniz (hG.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp))] at hd
  simp only [hpar, Pi.zero_apply, sub_apply, smul_apply, smul_zero, zero_add, G,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hd
  linarith only [hlap, hd]

/-- **Hamilton's maximum principle for a field of symmetric endomorphisms.** On a compact
boundaryless Riemannian manifold `M`, let `A` be a smooth field of symmetric endomorphisms of the
tangent bundle, and let `∇*∇A` be its rough Laplacian for the connection induced by the
Levi-Civita connection. Suppose that at every point `y` and every unit vector `v ∈ T_y M` which
minimizes `⟪A z w, w⟫` over all unit tangent vectors `w ∈ T_z M` of `M`, with
`⟪A y v, v⟫ < -C`, the rough Laplacian satisfies `⟪(∇*∇A) v, v⟫ > 0`. Then `A ≥ -C`:
`-C ‖v‖² ≤ ⟪A y v, v⟫` for every tangent vector `v`. This is the general bundle version
`CovariantDerivative.IsMetricCompatible.forall_le_inner_apply_self_of_inner_roughLaplacian_pos`
for the tangent bundle.

The minimizing unit vectors are the unit eigenvectors of the least eigenvalue of `A` at the points
where that eigenvalue is smallest, so the hypothesis is only needed there. -/
theorem forall_le_inner_apply_self_of_inner_roughLaplacian_pos [CompactSpace M]
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (A x)))
    (hsym : ∀ x, (A x : TangentSpace I x →ₗ[ℝ] TangentSpace I x).IsSymmetric) {C : ℝ}
    (hΔ : ∀ y (v : TangentSpace I y), ‖v‖ = 1 →
      (∀ z (w : TangentSpace I z), ‖w‖ = 1 → ⟪A y v, v⟫ ≤ ⟪A z w, w⟫) → ⟪A y v, v⟫ < -C →
      0 < ⟪((leviCivitaConnection I M).hom (leviCivitaConnection I M)).roughLaplacian
        (leviCivitaConnection I M) A y v, v⟫)
    (y : M) : ∀ v : TangentSpace I y, -C * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫ :=
  (isMetricCompatible_leviCivitaConnection I).forall_le_inner_apply_self_of_inner_roughLaplacian_pos
    hA hsym exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero hΔ y

end TauCeti.Manifold
