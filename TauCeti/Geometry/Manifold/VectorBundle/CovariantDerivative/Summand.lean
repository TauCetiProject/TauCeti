/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The connection induced on a direct summand

Let `W` be a vector bundle with a connection `∇`, and let `V` be a direct summand of `W`: a vector
bundle over the same base with fibrewise linear maps `ι : V → W` and `ρ : W → V` such that
`ρ ι = 1`. The **induced connection** on `V` is

`∇ⱽ σ = ρ (∇ (ι σ))`

(`CovariantDerivative.summand`). For a subbundle of a trivial bundle, with `ι` the inclusion, `ρ`
an orthogonal projection and `∇ = d`, this is the usual connection `ρ ∘ d` of a family of
projections.

In contrast with `CovariantDerivative.projected`, which is a connection on the ambient bundle `W`
preserving the image of `P = ι ρ`, the induced connection lives on the bundle `V` itself. The two
agree through `ι`: the map `ι` is parallel from `∇ⱽ` to the projected connection `∇ᴾ`
(`CovariantDerivative.hom_summand_projected_eq_zero`). The curvature of `∇ⱽ` is computed from this
in `CovariantDerivative.curvatureTensor_summand`.

## Main definitions

* `CovariantDerivative.summand`: the induced connection `ρ ∘ ∇ ∘ ι` on a direct summand.

## Main results

* `CovariantDerivative.ContMDiffCovariantDerivative.summand`: it is `C^n` for a `C^n` connection
  `∇`, a `C^(n + 1)` map `ι` and a `C^n` map `ρ`.
* `CovariantDerivative.IsMetricCompatible.summand`: it is metric when `∇` is metric and `ρ` is the
  adjoint of `ι`.
* `CovariantDerivative.summand_addOneForm_smulRightOneForm`: the connection induced by
  `∇ + θ ⊗ J` is the twist of the induced connection by `θ ⊗ (ρ J ι)`.
* `CovariantDerivative.projected_apply_eq_apply_summand`: `∇ᴾ (ι σ) = ι (∇ⱽ σ)` for the projected
  connection of `P = ι ρ`, and `CovariantDerivative.hom_summand_projected_eq_zero`: `ι` is parallel.
* `CovariantDerivative.innerCovariantDerivative_projected_eq_summand`: if `ρ` is the adjoint of `ι`,
  then `⟪∇ᴾ (ι σ), ∇ᴾ (ι τ)⟫ = ⟪∇ⱽ σ, ∇ⱽ τ⟫`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter VII, §1 and §3 (for submanifolds: frame bundles, covariant differentiation
  and the second fundamental form).
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  (cov : _root_.CovariantDerivative I G W)

/-- The **connection induced on a direct summand** `V` of a bundle `W` with connection `∇`: for a
differentiable `ι : V → W` and a fibrewise left inverse `ρ : W → V`, it is `σ ↦ ρ (∇ (ι σ))`. -/
def summand (ι : Π x : M, V x →L[𝕜] W x) (ρ : Π x : M, W x →L[𝕜] V x)
    (hι : MDifferentiable I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (ι y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) : _root_.CovariantDerivative I F V where
  toFun σ x := (ρ x).comp (cov (fun y ↦ ι y (σ y)) x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ τ x hσ hτ _
      have hsum : (fun y ↦ ι y ((σ + τ) y)) = (fun y ↦ ι y (σ y)) + fun y ↦ ι y (τ y) := by
        ext y; simp
      rw [hsum, cov.isCovariantDerivativeOnUniv.add ((hι x).clm_bundle_apply hσ)
        ((hι x).clm_bundle_apply hτ), ContinuousLinearMap.comp_add]
    leibniz := by
      intro σ g x hσ hg _
      have hsmul : (fun y ↦ ι y ((g • σ) y)) = g • fun y ↦ ι y (σ y) := by
        ext y; simp
      rw [hsmul, cov.isCovariantDerivativeOnUniv.leibniz ((hι x).clm_bundle_apply hσ) hg]
      ext v
      simp [hρι] }

variable {ι : Π x : M, V x →L[𝕜] W x} {ρ : Π x : M, W x →L[𝕜] V x}

/-- The induced connection is `∇ⱽ σ = ρ (∇ (ι σ))`. -/
@[simp]
theorem summand_apply
    (hι : MDifferentiable I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (ι y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.summand ι ρ hι hρι σ x v = ρ x (cov (fun y ↦ ι y (σ y)) x v) :=
  (rfl)

/-- **The induced connection is as smooth as the data.** For a `C^n` connection `∇`, a `C^(n + 1)`
map `ι` and a `C^n` left inverse `ρ`, the connection `ρ ∘ ∇ ∘ ι` is `C^n`. -/
theorem ContMDiffCovariantDerivative.summand [IsManifold I 1 M] {n : ℕ∞ω}
    [ContMDiffCovariantDerivative cov n]
    (hι : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (ι y)))
    (hρ : ContMDiff I (I.prod 𝓘(𝕜, G →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun z ↦ W z →L[𝕜] V z) y (ρ y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) :
    ContMDiffCovariantDerivative (cov.summand ι ρ (hι.mdifferentiable (by simp)) hρι) n := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  exact hρ.clm_bundle_comp
    (cov.contMDiff_covariantDerivative (σ := fun y ↦ ι y (σ y)) (hι.clm_bundle_apply hσ))

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The connection induced by a twisted connection.** The twist of `∇` by `θ ⊗ J` induces on the
direct summand the twist of the induced connection by `θ ⊗ (ρ J ι)`. -/
theorem summand_addOneForm_smulRightOneForm [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
    (cov : _root_.CovariantDerivative I G W) (θ : TauCeti.SmoothForm I M ℝ 1)
    (J : Π x : M, W x →L[ℝ] W x) {ι : Π x : M, V x →L[ℝ] W x} {ρ : Π x : M, W x →L[ℝ] V x}
    (hι : MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun z ↦ V z →L[ℝ] W z) y (ι y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) :
    (cov.addOneForm (smulRightOneForm θ J)).summand ι ρ hι hρι =
      (cov.summand ι ρ hι hρι).addOneForm
        (smulRightOneForm θ fun x ↦ (ρ x).comp ((J x).comp (ι x))) := by
  ext σ x v
  simp

/-- **The induced connection is metric.** If `∇` is metric and `ρ` is the adjoint of `ι`, so that
`ι` is a fibrewise isometric inclusion with orthogonal projection `ι ρ`, then the connection
`ρ ∘ ∇ ∘ ι` is metric. -/
theorem IsMetricCompatible.summand
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
    [IsContMDiffRiemannianBundle I 1 F V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle 1 G W I]
    [IsContMDiffRiemannianBundle I 1 G W]
    {cov : _root_.CovariantDerivative I G W}
    {ι : Π x : M, V x →L[ℝ] W x} {ρ : Π x : M, W x →L[ℝ] V x} (hcov : cov.IsMetricCompatible)
    (hι : MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun z ↦ V z →L[ℝ] W z) y (ι y)))
    (hρι : ∀ x a, ρ x (ι x a) = a)
    (hadj : ∀ x a b, inner ℝ (ι x a) b = inner ℝ a (ρ x b)) :
    (cov.summand ι ρ hι hρι).IsMetricCompatible := by
  classical
  have hadj' (x : M) (a : V x) (b : W x) : inner ℝ b (ι x a) = inner ℝ (ρ x b) a := by
    rw [real_inner_comm, hadj, real_inner_comm]
  rw [isMetricCompatible_iff_derivMetricTensor_eq_zero]
  funext x
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦
    ContinuousLinearMap.ext fun v ↦ ?_
  have h := hcov.mvfderiv_inner_eq (Pi.single x v)
    ((hι x).clm_bundle_apply (mdifferentiableAt_extend I F a))
    ((hι x).clm_bundle_apply (mdifferentiableAt_extend I F b))
  simp only [hadj, hadj', hρι, Pi.single_eq_same, extend_apply_self] at h
  rw [derivMetricTensor_apply_eq_extend, h, summand_apply, summand_apply]
  simp

/-- **The projected connection on the image of a direct summand** is the induced connection:
`∇ᴾ (ι σ) = ι (∇ⱽ σ)` for `P = ι ρ` and a section `σ` of the summand. -/
theorem projected_apply_eq_apply_summand [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle 1 G W I]
    (cov : _root_.CovariantDerivative I G W)
    {ι : Π x : M, V x →L[ℝ] W x} {ρ : Π x : M, W x →L[ℝ] V x}
    (hι : MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun z ↦ V z →L[ℝ] W z) y (ι y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (G →L[ℝ] G) (E := fun z ↦ W z →L[ℝ] W z) y ((ι y).comp (ρ y))) x)
    {σ : Π x : M, V x} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov.projected (fun y ↦ (ι y).comp (ρ y)) (fun y ↦ ι y (σ y)) x v =
      ι x (cov.summand ι ρ hι hρι σ x v) := by
  rw [cov.projected_apply_of_apply_eq_self (fun y ↦ by simp [hρι]) hP ((hι x).clm_bundle_apply hσ),
    summand_apply, ContinuousLinearMap.comp_apply]

/-- **The inclusion of an orthogonal summand preserves the inner product of covariant
derivatives**: if `ρ` is the adjoint of `ι`, then `⟪∇ᴾ (ι σ), ∇ᴾ (ι τ)⟫ = ⟪∇ⱽ σ, ∇ⱽ τ⟫` for the
projected connection of `P = ι ρ`. In particular `|∇ᴾ (ι σ)|² = |∇ⱽ σ|²`. -/
theorem innerCovariantDerivative_projected_eq_summand [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle 1 G W I]
    (cov : _root_.CovariantDerivative I G W)
    {ι : Π x : M, V x →L[ℝ] W x} {ρ : Π x : M, W x →L[ℝ] V x}
    (hι : MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun z ↦ V z →L[ℝ] W z) y (ι y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) {x : M}
    (hadj : ∀ a b, inner ℝ (ι x a) b = inner ℝ a (ρ x b))
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (G →L[ℝ] G) (E := fun z ↦ W z →L[ℝ] W z) y ((ι y).comp (ρ y))) x)
    {σ τ : Π x : M, V x} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    (cov.projected fun y ↦ (ι y).comp (ρ y)).innerCovariantDerivative (fun y ↦ ι y (σ y))
        (fun y ↦ ι y (τ y)) x =
      (cov.summand ι ρ hι hρι).innerCovariantDerivative σ τ x := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [innerCovariantDerivative_eq_sum _ _ _ x b, innerCovariantDerivative_eq_sum _ _ _ x b]
  simp only [cov.projected_apply_eq_apply_summand hι hρι hP hσ,
    cov.projected_apply_eq_apply_summand hι hρι hP hτ, hadj, hρι]

/-- **The inclusion of a direct summand is parallel** from the induced connection to the projected
connection of `P = ι ρ`: `∇ᴾ (ι σ) = ι (∇ⱽ σ)`. -/
theorem hom_summand_projected_eq_zero [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V I]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle 1 G W I]
    (cov : _root_.CovariantDerivative I G W)
    {ι : Π x : M, V x →L[ℝ] W x} {ρ : Π x : M, W x →L[ℝ] V x}
    (hι : MDifferentiable I (I.prod 𝓘(ℝ, F →L[ℝ] G))
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun z ↦ V z →L[ℝ] W z) y (ι y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) {x : M}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (G →L[ℝ] G) (E := fun z ↦ W z →L[ℝ] W z) y ((ι y).comp (ρ y))) x) :
    (cov.summand ι ρ hι hρι).hom (cov.projected fun y ↦ (ι y).comp (ρ y)) ι x = 0 := by
  ext v a
  rw [hom_apply_eq_extend _ _ (hι x),
    cov.projected_apply_eq_apply_summand hι hρι hP (mdifferentiableAt_extend I F a)]
  simp

end Real

end CovariantDerivative
