/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.WittenLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Basic

/-!
# Elliptic regularity and compact resolvent of the Witten Laplacian on `L²` forms

Let `M` be an oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth
metric, of dimension `m = k + l`, let `f` be a smooth function on `M` and `t` a real parameter, and
let `Δ_t` be the self-adjoint Witten Laplacian on the space `L²Ωᵏ(M)` of square-integrable
`k`-forms (`TauCeti.L2Form.wittenLaplacian`). This file proves that `Δ_t` gains two Sobolev orders,
locally and in the sense of distributions, that its eigenforms are smooth, and that on a closed
manifold it has compact resolvent. Compact resolvent and smoothness of eigenforms are the inputs
for a Hilbert basis of `L²Ωᵏ(M)` consisting of smooth eigenforms of `Δ_t`
(`TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis`), the setting of Witten's
count of the low-lying eigenvalues of `Δ_t` as `t → ∞`.

An `L²` form `u` acts on test forms through the metric, `β ↦ ⟪u, β⟫`
(`TauCeti.L2Form.testPairing`). For `u` in the domain of `Δ_t`, the transpose of the Witten
Laplacian of test forms sends this functional to that of `Δ_t u`
(`TauCeti.L2Form.localOperatorDualCLM_wittenLaplacianSection_testPairing`):

`⟪u, Δ_t β⟫ = ⟪Δ_t u, β⟫` for every test form `β`,

since `Δ_t` is self-adjoint and extends the Witten Laplacian of compactly supported smooth forms.
The Witten Laplacian differs from the Hodge Laplacian by a zeroth-order operator, so it is of
Laplace type (`TauCeti.isSectionLaplaceType_wittenLaplacianSection`), hence elliptic. The elliptic
regularity of operators on `L²` forms that are elliptic in this sense
(`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_isSectionElliptic` and the lemmas around it)
therefore applies to `Δ_t`, in every degree and for every `t`:

* `u` is `H^(s + 2)` wherever `Δ_t u` is `H^s`
  (`TauCeti.L2Form.isLocallySobolevAt_testPairing_of_wittenLaplacian`), so the domain of `Δ_t` lies
  in `H²_loc` (`TauCeti.L2Form.isLocallySobolevAt_two_testPairing_wittenLaplacian`); the general
  lemmas also give the exact shift of `H^s` singular supports and hypoellipticity, so `u` is smooth
  exactly when `Δ_t u` is (`TauCeti.L2Form.exists_smoothForm_ae_eq_iff_wittenLaplacian`, and
  `TauCeti.L2Form.mem_range_toL2Form_iff_wittenLaplacian` on a compact manifold);
* an eigenform, `Δ_t u = μ u`, is `H^s` near every point for every `s`, by bootstrapping two orders
  at a time, so it agrees almost everywhere with a smooth form
  (`TauCeti.L2Form.exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul`); on a compact manifold it is
  the class of a smooth form (`TauCeti.L2Form.mem_range_toL2Form_of_wittenLaplacian_eq_smul`), which
  is an eigenform of the Witten Laplacian of smooth forms
  (`TauCeti.L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul`).

On a compact manifold the domain of `Δ_t`, lying in `H²_loc`, lies in `H²`, and `-1` is in the
resolvent set of the nonnegative self-adjoint `Δ_t`, so `Δ_t` has compact resolvent
(`TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`) by the criterion
`TauCeti.L2Form.hasCompactResolvent_of_isLocallySobolevAt_two`, and its kernel, the space of `L²`
Witten-harmonic `k`-forms, is finite-dimensional
(`TauCeti.L2Form.finiteDimensional_ker_wittenLaplacian`).

## Main results

* `TauCeti.L2Form.localOperatorDualCLM_wittenLaplacianSection_testPairing`:
  `⟪u, Δ_t β⟫ = ⟪Δ_t u, β⟫` for `u` in the domain of `Δ_t` and every test form `β`.
* `TauCeti.L2Form.isLocallySobolevAt_testPairing_of_wittenLaplacian`: the Witten Laplacian on
  `L²` forms gains two Sobolev orders.
* `TauCeti.L2Form.isLocallySobolevAt_two_testPairing_wittenLaplacian`: the domain of `Δ_t` lies in
  `H²_loc`.
* `TauCeti.L2Form.exists_smoothForm_ae_eq_iff_wittenLaplacian`,
  `TauCeti.L2Form.mem_range_toL2Form_iff_wittenLaplacian`: `u` in the domain of `Δ_t` is smooth
  exactly when `Δ_t u` is.
* `TauCeti.L2Form.exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul`,
  `TauCeti.L2Form.mem_range_toL2Form_of_wittenLaplacian_eq_smul`,
  `TauCeti.L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul`: its eigenforms are smooth.
* `TauCeti.L2Form.hasCompactResolvent_wittenLaplacian`: on a closed manifold it has compact
  resolvent.
* `TauCeti.L2Form.finiteDimensional_ker_wittenLaplacian`: on a closed manifold its kernel is
  finite-dimensional.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the Witten Laplacian on a
  closed manifold, a self-adjoint operator with compact resolvent).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.5–6.8 (elliptic regularity and compactness).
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
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenRegularity :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

/-! ### The Witten Laplacian as a distributional operator -/

/-- **The Witten Laplacian on `L²` forms is the distributional Witten Laplacian.** For `u` in the
domain of the Witten Laplacian on `L²` forms, the transpose of the Witten Laplacian of test forms
sends the functional `β ↦ ⟪u, β⟫` to the functional `β ↦ ⟪Δ_t u, β⟫`: `⟪u, Δ_t β⟫ = ⟪Δ_t u, β⟫`
for every test form `β`. -/
theorem localOperatorDualCLM_wittenLaplacianSection_testPairing (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) :
    BundleTest.localOperatorDualCLM (wittenLaplacianSection o f t hkl)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (wittenLaplacianSection_mem_differentialOperators_two o f t hkl))
        (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) =
      testPairing (wittenLaplacian o f t hkl u) := by
  ext β
  set α := BundleTest.toCompactlySupportedForms M k β
  have hα := toL2Form_mem_domain_wittenLaplacian o f t hkl α
  rw [BundleTest.localOperatorDualCLM_apply, testPairing_eq_inner, testPairing_eq_inner,
    BundleTest.toCompactlySupportedForms_localOperatorCLM_wittenLaplacianSection,
    ← wittenLaplacian_toL2Form o f t hkl α hα]
  exact ((isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint u ⟨_, hα⟩).symm

/-- **Interior elliptic regularity for the Witten Laplacian on `L²` forms.** For `u` in the domain
of the Witten Laplacian on `L²` forms, if `Δ_t u` is `H^s` near `x`, as a functional on test forms,
then `u` is `H^(s + 2)` near `x`. -/
theorem isLocallySobolevAt_testPairing_of_wittenLaplacian (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) {s : ℝ} {x : M}
    (h : BundleTest.IsLocallySobolevAt s (testPairing (wittenLaplacian o f t hkl u)) x) :
    BundleTest.IsLocallySobolevAt (s + 2)
      (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x :=
  isLocallySobolevAt_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) u h

/-- **The domain of the Witten Laplacian on `L²` forms lies in `H²_loc`.** Every `u` in the domain
of the Witten Laplacian on `L²` forms is `H²` near every point, as a functional on test forms. -/
theorem isLocallySobolevAt_two_testPairing_wittenLaplacian (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) (x : M) :
    BundleTest.IsLocallySobolevAt 2 (testPairing (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) x :=
  isLocallySobolevAt_two_testPairing_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) u x

/-- **An element of the domain of the Witten Laplacian is smooth exactly when its Witten Laplacian
is.** For `u` in the domain of the Witten Laplacian on `L²` forms, `u` agrees almost everywhere with
a smooth form exactly when `Δ_t u` does. -/
theorem exists_smoothForm_ae_eq_iff_wittenLaplacian (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) :
    (∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) x =
            WithFiberMetric.toWithFiberMetric _ x (α.val x)) ↔
      ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
        ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
          wittenLaplacian o f t hkl u x = WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_iff_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) u

/-- **On a closed manifold, an element of the domain of the Witten Laplacian is a smooth form
exactly when its Witten Laplacian is.** On a compact manifold, for `u` in the domain of the Witten
Laplacian on `L²` forms, `u` is the class of a smooth form exactly when `Δ_t u` is. -/
theorem mem_range_toL2Form_iff_wittenLaplacian [CompactSpace M] (hkl : k + l = m)
    (u : (wittenLaplacian o f t hkl).domain) :
    (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) ∈
        LinearMap.range (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k) ↔
      wittenLaplacian o f t hkl u ∈
        LinearMap.range (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k) := by
  rw [← exists_smoothForm_ae_eq_iff_mem_range_toL2Form,
    ← exists_smoothForm_ae_eq_iff_mem_range_toL2Form, exists_smoothForm_ae_eq_iff_wittenLaplacian]

/-! ### Eigenforms -/

/-- **Eigenforms of the Witten Laplacian are smooth.** If `u` lies in the domain of the Witten
Laplacian on `L²` forms and `Δ_t u = μ u`, then `u` agrees almost everywhere with a smooth form. -/
theorem exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul (hkl : k + l = m)
    {u : (wittenLaplacian o f t hkl).domain} {μ : ℝ}
    (hu : wittenLaplacian o f t hkl u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M,
        (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) x =
          WithFiberMetric.toWithFiberMetric _ x (α.val x) :=
  exists_smoothForm_ae_eq_of_apply_eq_smul_of_isSectionElliptic
    (isSectionLaplaceType_wittenLaplacianSection o f t hkl).isSectionElliptic
    (localOperatorDualCLM_wittenLaplacianSection_testPairing o f t hkl) hu

/-- **On a closed manifold, eigenforms of the Witten Laplacian are smooth forms.** On a compact
manifold, if `u` lies in the domain of the Witten Laplacian on `L²` forms and `Δ_t u = μ u`, then
`u` is the class of a smooth form. -/
theorem mem_range_toL2Form_of_wittenLaplacian_eq_smul [CompactSpace M] (hkl : k + l = m)
    {u : (wittenLaplacian o f t hkl).domain} {μ : ℝ}
    (hu : wittenLaplacian o f t hkl u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) :
    (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) ∈
      LinearMap.range (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k) :=
  (exists_smoothForm_ae_eq_iff_mem_range_toL2Form _).1
    (exists_smoothForm_ae_eq_of_wittenLaplacian_eq_smul o f t hkl hu)

/-- **On a closed manifold, eigenforms of the Witten Laplacian are smooth eigenforms.** On a compact
manifold, if `u` lies in the domain of the Witten Laplacian on `L²` forms and `Δ_t u = μ u`, then
`u` is the class of a smooth form `α` with `Δ_t α = μ α`. This is the Witten analogue of
`TauCeti.L2Form.exists_toL2Form_eq_of_hodgeLaplacian_eq_smul`, with the same proof. -/
theorem exists_toL2Form_eq_of_wittenLaplacian_eq_smul [CompactSpace M] (hkl : k + l = m)
    {u : (wittenLaplacian o f t hkl).domain} {μ : ℝ}
    (hu : wittenLaplacian o f t hkl u = μ • (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)) :
    ∃ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k,
      compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α) = u ∧
        TauCeti.wittenLaplacian o f t hkl α = μ • α := by
  obtain ⟨β, hβ⟩ := mem_range_toL2Form_of_wittenLaplacian_eq_smul o f t hkl hu
  refine ⟨β, by simpa using hβ, ?_⟩
  -- `[Δ_t β] = Δ_t [β] = Δ_t u = μ • u = [μ • β]`, and taking classes is injective.
  have hβu : (⟨_, hβ ▸ u.property⟩ : (wittenLaplacian o f t hkl).domain) = u := Subtype.ext hβ
  have h : compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k
      (compactlySupportedForms.wittenLaplacian o f t hkl β) =
        compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k (μ • β) := by
    rw [← wittenLaplacian_toL2Form o f t hkl β (hβ ▸ u.property), map_smul, hβu, hu, hβ]
  simpa using congrArg Subtype.val (compactlySupportedForms.toL2Form_injective h)

/-! ### Compact resolvent -/

/-- **The Witten Laplacian on `L²` forms has compact resolvent.** On a compact oriented Riemannian
manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, the self-adjoint Witten
Laplacian `Δ_t = d_t^* d_t + d_t d_t^*` on the space `L²Ωᵏ(M)` of square-integrable `k`-forms has
compact resolvent, in every degree `k` and for every smooth function `f` and every real `t`. -/
theorem hasCompactResolvent_wittenLaplacian [CompactSpace M] (hkl : k + l = m) :
    (wittenLaplacian o f t hkl).HasCompactResolvent :=
  hasCompactResolvent_of_isLocallySobolevAt_two
    (neg_one_mem_continuousResolventSet_wittenLaplacian o f t hkl)
    (isLocallySobolevAt_two_testPairing_wittenLaplacian o f t hkl)

/-- **The `L²` Witten-harmonic forms of a closed manifold form a finite-dimensional space.** On a
compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a smooth metric, the
kernel of the Witten Laplacian on `L²Ωᵏ(M)` is finite-dimensional. -/
theorem finiteDimensional_ker_wittenLaplacian [CompactSpace M] (hkl : k + l = m) :
    FiniteDimensional ℝ (wittenLaplacian o f t hkl).ker :=
  (hasCompactResolvent_wittenLaplacian o f t hkl).finiteDimensional_ker

end L2Form

end TauCeti
