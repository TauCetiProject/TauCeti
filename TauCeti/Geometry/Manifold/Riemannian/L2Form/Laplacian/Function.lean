/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis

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
degrees. They are the case `t = 0` of the results for the Witten Laplacian on `L²` forms
(`TauCeti.L2Form.wittenLaplacian`), which is `(d_w)† d_w` on functions at `t = 0`
(`TauCeti.L2Form.wittenLaplacian_zero_eq_adjointComp_weakExtDeriv`).

* **Distributional Laplacian.** For `u` in the domain of `(d_w)† d_w`, the transpose of the Hodge
  Laplacian of test functions sends the functional `β ↦ ⟪u, β⟫` to that of `(d_w)† d_w u`
  (`localOperatorDualCLM_hodgeLaplacianSection_testPairing_adjointComp_weakExtDeriv`, in the
  namespace `TauCeti.L2Form`), since `(d_w)† d_w` is self-adjoint and extends `Δ` on compactly
  supported smooth functions. As `Δ` is of Laplace type, the domain lies in `H²_loc`
  (`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_adjointComp_weakExtDeriv`).
* **Compact resolvent.** On a compact manifold, `(d_w)† d_w` has compact resolvent
  (`TauCeti.L2Form.hasCompactResolvent_adjointComp_weakExtDeriv`), as the Witten Laplacian does
  (`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`). In particular the weakly closed
  `L²` functions form a finite-dimensional space
  (`TauCeti.L2Form.finiteDimensional_ker_weakExtDeriv_zero`).
* **Eigenfunctions.** On a compact manifold an `L²` eigenfunction of `(d_w)† d_w` is the class of
  a smooth function `f` with `Δ f = c • f`
  (`TauCeti.L2Form.exists_toL2Form_eq_of_adjointComp_weakExtDeriv_eq_smul`), and `L²Ω⁰(M)` has a
  Hilbert basis of such eigenfunctions with nonnegative eigenvalues, finitely many below any bound
  (`TauCeti.L2Form.exists_hilbertBasis_adjointComp_weakExtDeriv_eq_smul`).

On functions `Δ` is the nonnegative Laplacian `-div grad`
(`TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami`), whose eigenfunction
expansion on the scalar space `Lp ℝ 2 (riemannianVolume I M)` is
`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`; this file gives
it on the form carrier `L²Ω⁰(M)` of the `L²` de Rham complex, for the operator `(d_w)† d_w` of that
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
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 hl']
  simpa only [wittenLaplacianSection_zero] using
    localOperatorDualCLM_wittenLaplacianSection_testPairing o 0 0 hl'

/-- **The domain of the Hodge Laplacian on `L²` functions lies in `H²_loc`.** Every `u` in the
domain of `(d_w)† d_w` is `H²` near every point, as a functional on test functions. -/
theorem isLocallySobolevAt_two_testPairing_adjointComp_weakExtDeriv (hl : 0 + 1 + l = m)
    (u : (weakExtDeriv o hl).adjointComp.domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M 0)) x := by
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  exact fun u ↦ isLocallySobolevAt_two_testPairing_wittenLaplacian o 0 0 _ u x

/-! ### Compact resolvent -/

/-- **The Hodge Laplacian on `L²` functions has compact resolvent.** On a compact oriented
Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, of dimension
`m = l + 1`, the self-adjoint Hodge Laplacian `(d_w)† d_w` on `L²Ω⁰(M)` has compact resolvent. -/
theorem hasCompactResolvent_adjointComp_weakExtDeriv [CompactSpace M] (hl : 0 + 1 + l = m) :
    (weakExtDeriv o hl).adjointComp.HasCompactResolvent := by
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  exact hasCompactResolvent_wittenLaplacian o 0 0 _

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
  revert u
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  intro u hu
  simpa only [TauCeti.wittenLaplacian_zero] using
    exists_toL2Form_eq_of_wittenLaplacian_eq_smul o 0 0 _ hu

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
  rw [← wittenLaplacian_zero_eq_adjointComp_weakExtDeriv o 0 (by omega : 0 + (l + 1) = m)]
  obtain ⟨s, b, lam, hb, hev, hlam, hfin, hsm⟩ :=
    exists_hilbertBasis_wittenLaplacian_eq_smul o 0 0 (by omega : 0 + (l + 1) = m)
  refine ⟨s, b, lam, hb, hev, hlam, hfin, fun i ↦ ?_⟩
  obtain ⟨g, hg, h⟩ := hsm i
  rw [TauCeti.wittenLaplacian_zero] at h
  exact ⟨g, hg, h⟩

end L2Form

end TauCeti
