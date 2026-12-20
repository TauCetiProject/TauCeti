/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis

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
They are the case `t = 0` of the results for the Witten Laplacian on `L²` forms
(`TauCeti.L2Form.wittenLaplacian`), which is `(d*_w)† d*_w` on top forms at `t = 0`
(`TauCeti.L2Form.wittenLaplacian_zero_eq_adjointComp_weakCodifferential`).

* **Distributional Laplacian.** For `u` in the domain of `(d*_w)† d*_w`, the transpose of the Hodge
  Laplacian of test top forms sends the functional `β ↦ ⟪u, β⟫` to that of `(d*_w)† d*_w u`
  (`localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakCodifferential`, in
  the namespace `TauCeti.L2Form`), since `(d*_w)† d*_w` is self-adjoint and extends `Δ` on
  compactly supported smooth top forms. As `Δ` is of Laplace type, the domain lies in `H²_loc`
  (`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_adjointComp_weakCodifferential`).
* **Compact resolvent.** On a compact manifold, `(d*_w)† d*_w` has compact resolvent
  (`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakCodifferential`), as the Witten Laplacian
  does (`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`). In particular the weakly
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
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  simpa only [wittenLaplacianSection_zero] using
    localOperatorDualCLM_wittenLaplacianSection_testPairing o 0 0 hk

include o in
/-- **The domain of the Hodge Laplacian on `L²` top forms lies in `H²_loc`.** Every `u` in the
domain of `(d*_w)† d*_w` is `H²` near every point, as a functional on test top forms. -/
theorem isLocallySobolevAt_two_testPairing_adjointComp_weakCodifferential (hk : k + 1 + 0 = m)
    (u : (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) x := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  exact fun u ↦ isLocallySobolevAt_two_testPairing_wittenLaplacian o 0 0 hk u x

/-! ### Compact resolvent -/

include o in
/-- **The Hodge Laplacian on `L²` top forms has compact resolvent.** On a compact oriented
Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, of dimension
`m = k + 1`, the self-adjoint Hodge Laplacian `(d*_w)† d*_w` on `L²Ωᵐ(M)` has compact resolvent.
The weak codifferential is defined without an orientation; one is used to show that its domain is
dense. -/
theorem hasCompactResolvent_adjointComp_weakCodifferential [CompactSpace M] (hk : k + 1 + 0 = m) :
    (weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.HasCompactResolvent := by
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  exact hasCompactResolvent_wittenLaplacian o 0 0 hk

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
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  intro u hu
  simpa only [TauCeti.wittenLaplacian_zero] using
    exists_toL2Form_eq_of_wittenLaplacian_eq_smul o 0 0 hk hu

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
  rw [← wittenLaplacian_zero_eq_adjointComp_weakCodifferential o 0 hk]
  obtain ⟨s, b, lam, hb, hev, hlam, hfin, hsm⟩ :=
    exists_hilbertBasis_wittenLaplacian_eq_smul o 0 0 hk
  refine ⟨s, b, lam, hb, hev, hlam, hfin, fun i ↦ ?_⟩
  obtain ⟨α, hα, h⟩ := hsm i
  rw [TauCeti.wittenLaplacian_zero] at h
  exact ⟨α, hα, h⟩

end L2Form

end TauCeti
