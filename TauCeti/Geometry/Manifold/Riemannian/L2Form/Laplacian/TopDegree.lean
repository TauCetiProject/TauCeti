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
# The Hodge Laplacian on `L²` top forms: compact resolvent and eigenforms

Let `M` be an oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric,
of dimension `m = k + 1`. On smooth top forms every form is closed and the Hodge Laplacian is
`Δ = d d*`, and its realization on the space `L²Ωᵐ(M)` of square-integrable top forms is
`(d*_w)† d*_w`, for the weak codifferential `d*_w` of top forms
(`TauCeti.L2Form.weakCodifferential`). It is self-adjoint
(`TauCeti.L2Form.isSelfAdjoint_adjointComp_weakCodifferential`), and its kernel consists of the
weakly coclosed top forms (`TauCeti.L2Form.ker_adjointComp_weakCodifferential`). This file
proves the elliptic and spectral properties that
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent` and
`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Eigenbasis` give in the intermediate
degrees, and `TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Function` gives on functions.

* **Distributional Laplacian.** For `u` in the domain of `(d*_w)† d*_w`, the transpose of the Hodge
  Laplacian of test top forms sends the functional `β ↦ ⟪u, β⟫` to that of `(d*_w)† d*_w u`
  (`localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential`, in
  the namespace `TauCeti.L2Form`), since `(d*_w)† d*_w` is self-adjoint and extends `Δ` on
  compactly supported smooth top forms. As `Δ` is of Laplace type, the domain lies in `H²_loc`
  (`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_adjointComp_weakCodifferential`).
* **Compact resolvent.** On a compact manifold, `(d*_w)† d*_w` has compact resolvent
  (`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakCodifferential`): `-1` lies in its resolvent
  set (`LinearPMap.ofReal_mem_continuousResolventSet_adjointComp`), and an operator on `L²` forms
  with a real resolvent point and domain in `H²_loc` has compact resolvent
  (`TauCeti.L2Form.hasCompactResolvent_of_isLocallySobolevAt_two`). In particular the weakly
  coclosed `L²` top forms form a finite-dimensional space
  (`TauCeti.L2Form.finiteDimensional_ker_weakCodifferential_top`).
* **Eigenforms.** On a compact manifold an `L²` eigenform of `(d*_w)† d*_w` is the class of a smooth
  top form `α` with `Δα = c • α`
  (`TauCeti.L2Form.exists_toL2Form_eq_of_adjointComp_weakCodifferential_eq_smul`), and `L²Ωᵐ(M)`
  has a Hilbert basis of such eigenforms with nonnegative eigenvalues, finitely many below any
  bound (`TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakCodifferential_eq_smul`).

## Main results

* `TauCeti.L2Form.hasCompactResolvent_adjointComp_weakCodifferential`: the Hodge Laplacian on `L²`
  top forms has compact resolvent.
* `TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakCodifferential_eq_smul`: the eigenform
  decomposition of the Hodge Laplacian on `L²` top forms.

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
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  {m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacianTopDegree :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-! ### The distributional Laplacian and `H²` regularity -/

/-- **The Hodge Laplacian on `L²` top forms is the distributional Hodge Laplacian.** For `u` in
the domain of `(d*_w)† d*_w`, the transpose of the Hodge Laplacian of test top forms sends the
functional `β ↦ ⟪u, β⟫` to the functional `β ↦ ⟪(d*_w)† d*_w u, β⟫`:
`⟪u, Δ β⟫ = ⟪(d*_w)† d*_w u, β⟫` for every test top form `β`. -/
theorem localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential
    (hk : k + 1 + 0 = m)
    (u : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain) :
    BundleTest.localOperatorDualCLM (hodgeLaplacianSection o hk)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (hodgeLaplacianSection_mem_differentialOperators_two o hk))
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) =
      testPairing ((weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp u) := by
  ext β
  set α := BundleTest.toCompactlySupportedForms M (k + 1) β
  have hα := toL2Form_mem_graph_adjointComp_weakCodifferential_top o hk α
  rw [BundleTest.localOperatorDualCLM_apply, testPairing_eq_inner, testPairing_eq_inner,
    BundleTest.toCompactlySupportedForms_localOperatorCLM_hodgeLaplacianSection,
    (LinearPMap.image_iff (LinearPMap.mem_domain_of_mem_graph hα)).2 hα]
  exact ((isSelfAdjoint_adjointComp_weakCodifferential o hk).isFormalAdjoint u
    ⟨_, LinearPMap.mem_domain_of_mem_graph hα⟩).symm

include o in
/-- **The domain of the Hodge Laplacian on `L²` top forms lies in `H²_loc`.** Every `u` in the
domain of `(d*_w)† d*_w` is `H²` near every point, as a functional on test top forms. -/
theorem isLocallySobolevAt_two_testPairing_adjointComp_weakCodifferential (hk : k + 1 + 0 = m)
    (u : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) x :=
  isLocallySobolevAt_two_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_hodgeLaplacianSection o hk).isSectionElliptic
    (localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential o hk) u x

/-! ### Compact resolvent -/

include o in
/-- **The Hodge Laplacian on `L²` top forms has compact resolvent.** On a compact oriented
Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, of dimension
`m = k + 1`, the self-adjoint Hodge Laplacian `(d*_w)† d*_w` on `L²Ωᵐ(M)` has compact resolvent.
The weak codifferential is defined without an orientation; one is used to show that its domain is
dense. -/
theorem hasCompactResolvent_adjointComp_weakCodifferential [CompactSpace M] (hk : k + 1 + 0 = m) :
    (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.HasCompactResolvent :=
  hasCompactResolvent_of_isLocallySobolevAt_two
    (LinearPMap.ofReal_mem_continuousResolventSet_adjointComp _
      (isClosed_weakCodifferential (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) (k := k))
      (dense_domain_weakCodifferential o hk) neg_one_lt_zero)
    (isLocallySobolevAt_two_testPairing_adjointComp_weakCodifferential o hk)

include o in
/-- **The weakly coclosed `L²` top forms form a finite-dimensional space.** On a compact oriented
Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, of dimension
`m = k + 1`, the kernel of the weak codifferential of `L²` top forms is finite-dimensional: it is
the kernel of the Hodge Laplacian `(d*_w)† d*_w`, which has compact resolvent. -/
theorem finiteDimensional_ker_weakCodifferential_top [CompactSpace M] (hk : k + 1 + 0 = m) :
    FiniteDimensional ℝ (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).ker := by
  rw [← ker_adjointComp_weakCodifferential o hk]
  exact (hasCompactResolvent_adjointComp_weakCodifferential o hk).finiteDimensional_ker

/-! ### Eigenforms -/

/-- **Eigenforms of the Hodge Laplacian on `L²` top forms are smooth eigenforms.** On a compact
oriented Riemannian manifold without boundary, of dimension `m = k + 1`, if `u` lies in the domain
of `(d*_w)† d*_w` and `(d*_w)† d*_w u = c • u`, then `u` is the class of a smooth top form `α` with
`Δα = c • α`. -/
theorem exists_toL2Form_eq_of_adjointComp_weakCodifferential_eq_smul [CompactSpace M]
    (hk : k + 1 + 0 = m)
    (u : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain) {c : ℝ}
    (hu : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp u =
      c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = u ∧
        SmoothForm.hodgeLaplacian o hk α = c • α := by
  obtain ⟨α, hα⟩ := (exists_smoothForm_ae_eq_iff_mem_range_toL2Form _).1
    (exists_smoothForm_ae_eq_of_apply_eq_smul_of_isSectionElliptic
      (isSectionLaplaceType_hodgeLaplacianSection o hk).isSectionElliptic
      (localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential o hk)
      hu)
  refine ⟨α, by rw [ofCompactSpace_coe, hα], ?_⟩
  -- `[Δα] = (d*_w)† d*_w [α] = (d*_w)† d*_w u = c • u = [c • α]`, and taking classes is injective.
  have hG := toL2Form_mem_graph_adjointComp_weakCodifferential_top o hk α
  rw [hα] at hG
  have h : toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      (compactlySupportedForms.hodgeLaplacian o hk α) =
        toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) (c • α) := by
    rw [(LinearPMap.image_iff u.property).2 hG, Subtype.coe_eta, hu, map_smul, hα]
  have h' := congrArg Subtype.val (toL2Form_injective h)
  rwa [coe_hodgeLaplacian, Submodule.coe_smul] at h'

/-- **The eigenform decomposition of the Hodge Laplacian on `L²` top forms.** On a compact
oriented Riemannian manifold without boundary, of dimension `m = k + 1`, the space `L²Ωᵐ(M)` of
square-integrable top forms has a Hilbert basis `b` of eigenforms of the Hodge Laplacian
`(d*_w)† d*_w`, `(d*_w)† d*_w (b i) = λ i • b i`, such that

* every eigenvalue `λ i` is nonnegative;
* for every `C`, only finitely many `i` have `λ i ≤ C`;
* every `b i` is the class of a smooth top form `α` with `Δα = λ i • α`.

The basis is indexed by a set of `L²` top forms, as in `exists_hilbertBasis`. -/
theorem exists_hilbertBasis_adjointComp_weakCodifferential_eq_smul [CompactSpace M]
    (hk : k + 1 + 0 = m) :
    ∃ (s : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)))
      (b : HilbertBasis s ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) (lam : s → ℝ),
      ⇑b = ((↑) : s → L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ∧
      (∀ i, ∃ hi : b i ∈ (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain,
        (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp ⟨b i, hi⟩ = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ C : ℝ, {i | lam i ≤ C}.Finite) ∧
      ∀ i, ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
        toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
            (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = b i ∧
          SmoothForm.hodgeLaplacian o hk α = lam i • α := by
  have hz :=
    LinearPMap.ofReal_mem_continuousResolventSet_adjointComp _
      (isClosed_weakCodifferential (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) (k := k))
      (dense_domain_weakCodifferential o hk) neg_one_lt_zero
  have hc := hasCompactResolvent_adjointComp_weakCodifferential o hk
  obtain ⟨s, b, lam, hb, hev⟩ := (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    |>.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent hz (by simp)
      (hc.isCompactOperator_resolvent hz)
  have hev' (i : s) :
      ∃ hi : b i ∈ (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain,
      (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp ⟨b i, hi⟩ = lam i • b i := by
    simpa using hev i
  -- The eigenvalues are nonnegative: `λ i = ⟪(d*_w)† d*_w (b i), b i⟫ = ‖d*_w (b i)‖² ≥ 0`.
  have hlam (i : s) : 0 ≤ lam i := by
    obtain ⟨hi, h⟩ := hev' i
    have h' := LinearPMap.re_inner_adjointComp_nonneg
      (T := weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k) (dense_domain_weakCodifferential o hk)
      ⟨b i, hi⟩
    rwa [h, RCLike.re_to_real, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at h'
  refine ⟨s, b, lam, hb, hev', hlam, hc.finite_setOf_le b hev hlam, fun i ↦ ?_⟩
  obtain ⟨hi, h⟩ := hev' i
  exact exists_toL2Form_eq_of_adjointComp_weakCodifferential_eq_smul o hk ⟨b i, hi⟩ h

end L2Form

end TauCeti
