/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet.SingularSupport

/-!
# The eigenform decomposition of the Hodge Laplacian

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth
metric, of dimension `m = k + 2 + l`, and let `Δ` be the self-adjoint Hodge Laplacian on the space
`L²Ωᵏ⁺¹(M)` of square-integrable `(k + 1)`-forms (`TauCeti.L2Form.hodgeLaplacian`). This file
proves that `L²Ωᵏ⁺¹(M)` has a Hilbert basis of smooth eigenforms of `Δ`, whose eigenvalues are
nonnegative and have no finite accumulation point
(`TauCeti.L2Form.exists_hilbertBasis_hodgeLaplacian_eq_smul`). This is the spectral decomposition
of the Hodge Laplacian; its eigenforms for the eigenvalue `0` are the harmonic forms
(`TauCeti.L2Form.ker_hodgeLaplacian`).

* **The eigenbasis.** `Δ` is self-adjoint (`TauCeti.L2Form.isSelfAdjoint_hodgeLaplacian`), `-1`
  lies in its resolvent set, and the resolvent there is compact
  (`TauCeti.L2Form.hasCompactResolvent_hodgeLaplacian`). A self-adjoint operator whose resolvent is
  compact at a real point has a Hilbert basis of eigenvectors in its domain
  (`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent`).
* **The eigenvalues.** They are nonnegative since `⟪Δ u, u⟫ ≥ 0`
  (`TauCeti.L2Form.inner_hodgeLaplacian_self_nonneg`), and only finitely many basis vectors have
  eigenvalue at most any given bound, since the resolvent is compact
  (`LinearPMap.HasCompactResolvent.finite_setOf_le`).
* **Smoothness.** If `Δ u = c u` and `u` is `H^s` near a point, then so is `Δ u`, so `u` is
  `H^(s + 2)` there by elliptic regularity
  (`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian`). Starting from `H⁰`, an
  eigenform is `H^s` near every point for every real `s`
  (`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul`), so it agrees almost
  everywhere with a smooth form
  (`TauCeti.L2Form.exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul`).
  On a compact manifold it is the class of a smooth form `α` with `Δα = c α`
  (`TauCeti.L2Form.exists_toL2Form_eq_of_hodgeLaplacian_eq_smul`).

## Main results

* `TauCeti.L2Form.isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul`,
  `TauCeti.L2Form.exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul`: eigenforms of the Hodge
  Laplacian on `L²` forms are smooth.
* `TauCeti.L2Form.exists_toL2Form_eq_of_hodgeLaplacian_eq_smul`: on a compact manifold, they are the
  classes of smooth eigenforms of the Hodge Laplacian of smooth forms.
* `TauCeti.L2Form.exists_hilbertBasis_hodgeLaplacian_eq_smul`: the eigenform decomposition, a
  Hilbert basis of `L²Ωᵏ⁺¹(M)` of smooth eigenforms of `Δ` with nonnegative eigenvalues, finitely
  many of them below any bound.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (elliptic regularity and the Hodge theorem).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §8
  (the Hodge decomposition, through the compact resolvent of the Hodge Laplacian).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14 (operators with compact resolvent).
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
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLaplacianEigenbasis :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

/-! ### Regularity of eigenforms -/

/-- **Eigenforms of the Hodge Laplacian on `L²` forms are `H^s` for every `s`.** For `u` in the
domain of the Hodge Laplacian on `L²` forms with `Δ u = c • u`, the functional `β ↦ ⟪u, β⟫` on
test forms is `H^s` near every point, for every real `s`. -/
theorem isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) {c : ℝ}
    (hu : hodgeLaplacian o hkl u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) (s : ℝ)
    (x : M) :
    BundleTest.IsLocallySobolevAt s
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) x := by
  -- If `u` is `H^(2N)` everywhere, then so is `Δ u = c • u`, so `u` is `H^(2N + 2)` everywhere.
  have h (N : ℕ) (y : M) : BundleTest.IsLocallySobolevAt (2 * N)
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) y := by
    induction N generalizing y with
    | zero => simpa using isLocallySobolevAt_zero_testPairing _ y
    | succ N ih =>
      have h := isLocallySobolevAt_testPairing_of_hodgeLaplacian o hkl u (s := 2 * N) (x := y)
        (by rw [hu, testPairing_smul]; exact (ih y).smul c)
      convert h using 1
      push_cast
      ring
  exact (h ⌈s / 2⌉₊ x).mono (by linarith [Nat.le_ceil (s / 2)])

/-- **Eigenforms of the Hodge Laplacian on `L²` forms are smooth.** On an oriented Riemannian
manifold without boundary, if `u` lies in the domain of the Hodge Laplacian on `L²` forms and
`Δ u = c • u`, then `u` agrees almost everywhere with a smooth form. -/
theorem exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) {c : ℝ}
    (hu : hodgeLaplacian o hkl u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) x =
          WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_of_singularSupport_testPairing_eq_empty _ <|
    Set.eq_empty_of_forall_notMem fun _ ↦
      BundleTest.notMem_singularSupport_iff_eventually_forall_isLocallySobolevAt.2 <|
        Filter.Eventually.of_forall fun y s ↦
          isLocallySobolevAt_testPairing_of_hodgeLaplacian_eq_smul o hkl u hu s y

/-- **On a closed manifold, eigenforms of the Hodge Laplacian on `L²` forms are smooth
eigenforms.** On a compact oriented Riemannian manifold without boundary, if `u` lies in the
domain of the Hodge Laplacian on `L²` forms and `Δ u = c • u`, then `u` is the class of a smooth
form `α` with `Δα = c • α`. -/
theorem exists_toL2Form_eq_of_hodgeLaplacian_eq_smul [CompactSpace M] (hkl : k + 1 + 1 + l = m)
    (u : (hodgeLaplacian o hkl).domain) {c : ℝ}
    (hu : hodgeLaplacian o hkl u = c • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = u ∧
        SmoothForm.hodgeLaplacian o (by omega : k + 1 + (l + 1) = m) α = c • α := by
  obtain ⟨β, hβ⟩ := (exists_smoothForm_ae_eq_iff_mem_range_toL2Form _).1
    (exists_smoothForm_ae_eq_of_hodgeLaplacian_eq_smul o hkl u hu)
  refine ⟨β, by simpa using hβ, ?_⟩
  -- `[Δβ] = Δ [β] = Δ u = c • u = [c • β]`, and taking classes is injective.
  have h : toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      (compactlySupportedForms.hodgeLaplacian o (by omega : k + 1 + (l + 1) = m) β) =
        toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) (c • β) := by
    rw [← hodgeLaplacian_toL2Form o hkl β (hβ ▸ u.property), map_smul,
      show (⟨_, hβ ▸ u.property⟩ : (hodgeLaplacian o hkl).domain) = u from Subtype.ext hβ, hu, hβ]
  simpa using congrArg Subtype.val (toL2Form_injective h)

/-! ### The eigenform decomposition -/

/-- **The eigenform decomposition of the Hodge Laplacian.** On a compact oriented Riemannian
manifold without boundary, the space `L²Ωᵏ⁺¹(M)` of square-integrable `(k + 1)`-forms in an
intermediate degree has a Hilbert basis `b` of eigenforms of the Hodge Laplacian,
`Δ (b i) = λ i • b i`, such that

* every eigenvalue `λ i` is nonnegative;
* for every `C`, only finitely many `i` have `λ i ≤ C`;
* every `b i` is the class of a smooth form `α` with `Δα = λ i • α`.

The basis is indexed by a set of `L²` forms, as in `exists_hilbertBasis`. -/
theorem exists_hilbertBasis_hodgeLaplacian_eq_smul [CompactSpace M] (hkl : k + 1 + 1 + l = m) :
    ∃ (s : Set (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)))
      (b : HilbertBasis s ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))) (lam : s → ℝ),
      ⇑b = ((↑) : s → L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ∧
      (∀ i, ∃ hi : b i ∈ (hodgeLaplacian o hkl).domain,
        hodgeLaplacian o hkl ⟨b i, hi⟩ = lam i • b i) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ C : ℝ, {i | lam i ≤ C}.Finite) ∧
      ∀ i, ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
        toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
            (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) = b i ∧
          SmoothForm.hodgeLaplacian o (by omega : k + 1 + (l + 1) = m) α = lam i • α := by
  have hz := neg_one_mem_continuousResolventSet_hodgeLaplacian o hkl
  have hc := hasCompactResolvent_hodgeLaplacian o hkl
  obtain ⟨s, b, lam, hb, hev⟩ := (isSelfAdjoint_hodgeLaplacian o hkl)
    |>.exists_hilbertBasis_forall_apply_eq_smul_of_isCompactOperator_resolvent hz (by simp)
      (hc.isCompactOperator_resolvent hz)
  have hev' (i : s) : ∃ hi : b i ∈ (hodgeLaplacian o hkl).domain,
      hodgeLaplacian o hkl ⟨b i, hi⟩ = lam i • b i := by
    simpa using hev i
  -- The eigenvalues are nonnegative: `λ i = ⟪Δ (b i), b i⟫ ≥ 0`, as `‖b i‖ = 1`.
  have hlam (i : s) : 0 ≤ lam i := by
    obtain ⟨hi, h⟩ := hev' i
    have h' := inner_hodgeLaplacian_self_nonneg o hkl ⟨b i, hi⟩
    rwa [h, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at h'
  refine ⟨s, b, lam, hb, hev', hlam, hc.finite_setOf_le b hev hlam, fun i ↦ ?_⟩
  obtain ⟨hi, h⟩ := hev' i
  exact exists_toL2Form_eq_of_hodgeLaplacian_eq_smul o hkl ⟨b i, hi⟩ h

end L2Form

end TauCeti
