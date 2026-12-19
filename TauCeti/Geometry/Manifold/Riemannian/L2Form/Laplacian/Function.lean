/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff

/-!
# The Hodge Laplacian on `L²` functions: compact resolvent and eigenfunctions

Let `M` be an oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric,
of positive dimension `m = l + 1`. On smooth functions the Hodge Laplacian is `Δ = d* d`, and its
realization on the space `L²Ω⁰(M)` of square-integrable functions is `(d_w)† d_w`, for the weak
exterior derivative `d_w` of functions (`TauCeti.L2Form.weakExtDeriv`). It is self-adjoint
(`TauCeti.L2Form.isSelfAdjoint_adjointComp_weakExtDeriv`), and its kernel consists of the weakly
closed functions (`TauCeti.L2Form.ker_adjointComp_weakExtDeriv`). This file proves the elliptic
and spectral properties that
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent` and
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Eigenbasis` give in the intermediate
degrees.

* **Distributional Laplacian.** For `u` in the domain of `(d_w)† d_w`, the transpose of the Hodge
  Laplacian of test functions sends the functional `β ↦ ⟪u, β⟫` to that of `(d_w)† d_w u`
  (`localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv`, in the
  namespace `TauCeti.L2Form`), since `(d_w)† d_w` is self-adjoint and extends `Δ` on compactly
  supported smooth functions. As `Δ` is of Laplace type, the domain lies in `H²_loc`
  (`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_adjointComp_weakExtDeriv`).
* **Compact resolvent.** On a compact manifold, `(d_w)† d_w` has compact resolvent
  (`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakExtDeriv`): `-1` lies in its resolvent set
  (`LinearPMap.ofReal_mem_continuousResolventSet_adjointComp`), and an operator on `L²` forms with
  a real resolvent point and domain in `H²_loc` has compact resolvent
  (`TauCeti.L2Form.hasCompactResolvent_of_isLocallySobolevAt_two`). In particular the weakly closed
  `L²` functions form a finite-dimensional space
  (`TauCeti.L2Form.finiteDimensional_ker_weakExtDeriv_zero`).
* **Eigenfunctions.** On a compact manifold an `L²` eigenfunction of `(d_w)† d_w` is the class of
  a smooth function `f` with `Δ f = c • f`
  (`TauCeti.L2Form.exists_toL2Form_eq_of_adjointComp_weakExtDeriv_eq_smul`), and `L²Ω⁰(M)` has a
  Hilbert basis of such eigenfunctions with nonnegative eigenvalues, finitely many below any bound
  (`TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakExtDeriv_eq_smul`).

On functions `Δ` is the nonnegative Laplacian `-div grad`
(`TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami`), whose eigenfunction
expansion on the Sobolev space `H¹(M)` of functions is
`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`; this file gives
it on the carrier `L²Ω⁰(M)` of the `L²` de Rham complex, for the operator `(d_w)† d_w` of that
complex. The top degree is treated in
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.TopDegree`.

## Main results

* `TauCeti.L2Form.hasCompactResolvent_adjointComp_weakExtDeriv`: the Hodge Laplacian on `L²`
  functions has compact resolvent.
* `TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakExtDeriv_eq_smul`: the eigenfunction
  decomposition of the Hodge Laplacian on `L²` functions.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (elliptic regularity and the Hodge theorem).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacianFunction :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-! ### The distributional Laplacian and `H²` regularity -/

/-- **The Hodge Laplacian on `L²` functions is the distributional Hodge Laplacian.** For `u` in
the domain of `(d_w)† d_w`, the transpose of the Hodge Laplacian of test functions sends the
functional `β ↦ ⟪u, β⟫` to the functional `β ↦ ⟪(d_w)† d_w u, β⟫`: `⟪u, Δ β⟫ = ⟪(d_w)† d_w u, β⟫`
for every test function `β`. -/
theorem localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv
    (hl : 0 + 1 + l = m) (hl' : 0 + (l + 1) = m) (u : (weakExtDeriv o hl).adjointComp.domain) :
    BundleTest.localOperatorDualCLM (hodgeLaplacianSection o hl')
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (hodgeLaplacianSection_mem_differentialOperators_two o hl'))
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) =
      testPairing ((weakExtDeriv o hl).adjointComp u) := by
  ext β
  set α := BundleTest.toCompactlySupportedForms M 0 β
  have hα := toL2Form_mem_graph_adjointComp_weakExtDeriv_zero o hl hl' α
  rw [BundleTest.localOperatorDualCLM_apply, testPairing_eq_inner, testPairing_eq_inner,
    BundleTest.toCompactlySupportedForms_localOperatorCLM_hodgeLaplacianSection,
    (LinearPMap.image_iff (LinearPMap.mem_domain_of_mem_graph hα)).2 hα]
  exact ((isSelfAdjoint_adjointComp_weakExtDeriv o hl).isFormalAdjoint u
    ⟨_, LinearPMap.mem_domain_of_mem_graph hα⟩).symm

/-- **The domain of the Hodge Laplacian on `L²` functions lies in `H²_loc`.** Every `u` in the
domain of `(d_w)† d_w` is `H²` near every point, as a functional on test functions. -/
theorem isLocallySobolevAt_two_testPairing_adjointComp_weakExtDeriv (hl : 0 + 1 + l = m)
    (u : (weakExtDeriv o hl).adjointComp.domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) x :=
  have hl' : 0 + (l + 1) = m := by omega
  isLocallySobolevAt_two_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_hodgeLaplacianSection o hl').isSectionElliptic
    (localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv o hl hl') u x

/-! ### Compact resolvent -/

/-- **The Hodge Laplacian on `L²` functions has compact resolvent.** On a compact oriented
Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, of dimension
`m = l + 1`, the self-adjoint Hodge Laplacian `(d_w)† d_w` on `L²Ω⁰(M)` has compact resolvent. -/
theorem hasCompactResolvent_adjointComp_weakExtDeriv [CompactSpace M] (hl : 0 + 1 + l = m) :
    (weakExtDeriv o hl).adjointComp.HasCompactResolvent :=
  hasCompactResolvent_of_isLocallySobolevAt_two
    (LinearPMap.ofReal_mem_continuousResolventSet_adjointComp _ (isClosed_weakExtDeriv o hl)
      (dense_domain_weakExtDeriv o hl) neg_one_lt_zero)
    (isLocallySobolevAt_two_testPairing_adjointComp_weakExtDeriv o hl)

/-- **The weakly closed `L²` functions form a finite-dimensional space.** On a compact oriented
Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, of dimension
`m = l + 1`, the kernel of the weak exterior derivative of `L²` functions is finite-dimensional:
it is the kernel of the Hodge Laplacian `(d_w)† d_w`, which has compact resolvent. -/
theorem finiteDimensional_ker_weakExtDeriv_zero [CompactSpace M] (hl : 0 + 1 + l = m) :
    FiniteDimensional ℝ (weakExtDeriv o hl).ker := by
  rw [← ker_adjointComp_weakExtDeriv o hl]
  exact (hasCompactResolvent_adjointComp_weakExtDeriv o hl).finiteDimensional_ker

/-! ### Eigenfunctions -/

/-- **Eigenfunctions of the Hodge Laplacian on `L²` functions are smooth eigenfunctions.** On a
compact oriented Riemannian manifold without boundary, if `u` lies in the domain of `(d_w)† d_w`
and `(d_w)† d_w u = c • u`, then `u` is the class of a smooth function `f` with `Δ f = c • f`. -/
theorem exists_toL2Form_eq_of_adjointComp_weakExtDeriv_eq_smul [CompactSpace M]
    (hl : 0 + 1 + l = m) (u : (weakExtDeriv o hl).adjointComp.domain) {c : ℝ}
    (hu : (weakExtDeriv o hl).adjointComp u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) :
    ∃ f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
      toL2Form 𝓘(ℝ, CoordinateSpace n) M 0 (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) = u ∧
        SmoothForm.hodgeLaplacian o (by omega : 0 + (l + 1) = m) f = c • f := by
  have hl' : 0 + (l + 1) = m := by omega
  obtain ⟨f, hf⟩ := (exists_smoothForm_ae_eq_iff_mem_range_toL2Form _).1
    (exists_smoothForm_ae_eq_of_apply_eq_smul_of_isSectionElliptic
      (isSectionLaplaceType_hodgeLaplacianSection o hl').isSectionElliptic
      (localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv o hl hl')
      hu)
  refine ⟨f, by rw [ofCompactSpace_coe, hf], ?_⟩
  -- `[Δf] = (d_w)† d_w [f] = (d_w)† d_w u = c • u = [c • f]`, and taking classes is injective.
  have hG := toL2Form_mem_graph_adjointComp_weakExtDeriv_zero o hl hl' f
  rw [hf] at hG
  have h : toL2Form 𝓘(ℝ, CoordinateSpace n) M 0 (compactlySupportedForms.hodgeLaplacian o hl' f) =
      toL2Form 𝓘(ℝ, CoordinateSpace n) M 0 (c • f) := by
    rw [(LinearPMap.image_iff u.property).2 hG, Subtype.coe_eta, hu, map_smul, hf]
  have h' := congrArg Subtype.val (toL2Form_injective h)
  rwa [coe_hodgeLaplacian, Submodule.coe_smul] at h'

/-- **The eigenfunction decomposition of the Hodge Laplacian on `L²` functions.** On a compact
oriented Riemannian manifold without boundary, of dimension `m = l + 1`, the space `L²Ω⁰(M)` of
square-integrable functions has a Hilbert basis `b` of eigenfunctions of the Hodge Laplacian
`(d_w)† d_w`, `(d_w)† d_w (b i) = λ i • b i`, such that

* every eigenvalue `λ i` is nonnegative;
* for every `C`, only finitely many `i` have `λ i ≤ C`;
* every `b i` is the class of a smooth function `f` with `Δ f = λ i • f`.

The basis is indexed by a set of `L²` functions, as in `exists_hilbertBasis`. -/
theorem exists_hilbertBasis_adjointComp_weakExtDeriv_eq_smul [CompactSpace M]
    (hl : 0 + 1 + l = m) :
    ∃ (s : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M 0))
      (b : HilbertBasis s ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) (lam : s → ℝ),
      ⇑b = ((↑) : s → L2Form 𝓘(ℝ, CoordinateSpace n) M 0) ∧
      (∀ i, ∃ hi : b i ∈ (weakExtDeriv o hl).adjointComp.domain,
        (weakExtDeriv o hl).adjointComp ⟨b i, hi⟩ = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ C : ℝ, {i | lam i ≤ C}.Finite) ∧
      ∀ i, ∃ f : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0,
        toL2Form 𝓘(ℝ, CoordinateSpace n) M 0 (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M 0 f) =
            b i ∧
          SmoothForm.hodgeLaplacian o (by omega : 0 + (l + 1) = m) f = lam i • f := by
  have hz :=
    LinearPMap.ofReal_mem_continuousResolventSet_adjointComp _ (isClosed_weakExtDeriv o hl)
      (dense_domain_weakExtDeriv o hl) neg_one_lt_zero
  have hc := hasCompactResolvent_adjointComp_weakExtDeriv o hl
  obtain ⟨s, b, lam, hb, hev⟩ := (isSelfAdjoint_adjointComp_weakExtDeriv o hl)
    |>.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent hz (by simp)
      (hc.isCompactOperator_resolvent hz)
  have hev' (i : s) : ∃ hi : b i ∈ (weakExtDeriv o hl).adjointComp.domain,
      (weakExtDeriv o hl).adjointComp ⟨b i, hi⟩ = lam i • b i := by
    simpa using hev i
  -- The eigenvalues are nonnegative: `λ i = ⟪(d_w)† d_w (b i), b i⟫ = ‖d_w (b i)‖² ≥ 0`.
  have hlam (i : s) : 0 ≤ lam i := by
    obtain ⟨hi, h⟩ := hev' i
    have h' := LinearPMap.re_inner_adjointComp_nonneg (dense_domain_weakExtDeriv o hl) ⟨b i, hi⟩
    rwa [h, RCLike.re_to_real, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at h'
  refine ⟨s, b, lam, hb, hev', hlam, hc.finite_setOf_le b hev hlam, fun i ↦ ?_⟩
  obtain ⟨hi, h⟩ := hev' i
  exact exists_toL2Form_eq_of_adjointComp_weakExtDeriv_eq_smul o hl ⟨b i, hi⟩ h

end L2Form

end TauCeti
