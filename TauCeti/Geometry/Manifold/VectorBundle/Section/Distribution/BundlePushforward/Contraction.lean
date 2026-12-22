/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward

/-!
# Pushforward of bundle-valued distribution densities commutes with contraction

Let `f : X → Y` be a smooth map of manifolds modelled on finite-dimensional real normed spaces
and `V → Y` a smooth real vector bundle. A functional `T` on the tests of the pullback
bundle `f*V` over `X` is pushed forward to a functional on the tests of `V`, as
`f_* (χ T) : s ↦ T (χ f^*s)` with a compactly supported smooth cutoff `χ`
(`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`), and, when `f` is proper on the support of
`T`, as `TauCeti.BundleTest.Pullback.pushforward`. The contraction of a functional `S` on the
tests of `V` with a smooth section `s` of `V` is the scalar functional `⟨S, s⟩ : φ ↦ S (φ s)`
(`TauCeti.BundleTest.smulSectionDualCLM`). Pulling back the test `φ s` along `f` gives
`(φ ∘ f) f^*s`, so pushforward commutes with contraction:

`⟨f_* (χ T), s⟩ = f_* (χ ⟨T, f^*s⟩)` and `⟨f_* T, s⟩ = f_* ⟨T, f^*s⟩`,

where the right-hand sides are the scalar pushforwards of the contraction of `T` with the
pulled-back section `f^*s` of `f*V`.

## Main declarations

* `TauCeti.BundleTest.Pullback.smulSectionDualCLM_cutoffPushforwardCLM`: contraction of the
  pushforward cut off by `χ`.
* `TauCeti.BundleTest.Pullback.smulSectionDualCLM_pushforward`: contraction of the pushforward
  along a map proper on the support.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles)
  and §8.2 (the pushforward of a distribution along a map proper on its support).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace
open scoped Manifold ContDiff Topology CompactConvergenceCLM

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]

namespace TauCeti.BundleTest.Pullback

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

/-- **Contracting a pushforward with a section.** The contraction of the pushforward `f_* (χ T)`
with a smooth section `s` of `V` is the scalar pushforward of the contraction of `T` with the
pulled-back section `f^*s`: `⟨f_* (χ T), s⟩ = f_* (χ ⟨T, f^*s⟩)`. -/
theorem smulSectionDualCLM_cutoffPushforwardCLM (s : Cₛ^∞⟮J; F, V⟯) (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) :
    smulSectionDualCLM s (cutoffPushforwardCLM χ hχ f T) =
      BundleTest.cutoffPushforwardCLM χ hχ f (smulSectionDualCLM (s.pullback f) T) := by
  ext φ
  rw [smulSectionDualCLM_apply, cutoffPushforwardCLM_apply, BundleTest.cutoffPushforwardCLM_apply,
    smulSectionDualCLM_apply]
  congr 1
  -- Both tests are `x ↦ χ x φ (f x) s (f x)`.
  refine BundleTest.ext fun x ↦ ?_
  rw [cutoffCompCLM_apply, smulSectionCLM_apply, smulSectionCLM_apply,
    BundleTest.cutoffCompCLM_apply, smul_smul, smul_eq_mul]
  -- `ContMDiffSection.pullback_apply` states its fibre with `ContinuousMap.coe_ofClass` applied, so
  -- it does not match this coercion syntactically and is applied as a term instead.
  exact congrArg _ (s.pullback_apply f x).symm

variable [T2Space X] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]

/-- **Contracting a pushforward along a map proper on the support with a section.** The
contraction of the pushforward `f_* T` with a smooth section `s` of `V` is the scalar pushforward
of the contraction of `T` with the pulled-back section `f^*s`: `⟨f_* T, s⟩ = f_* ⟨T, f^*s⟩`. -/
theorem smulSectionDualCLM_pushforward (s : Cₛ^∞⟮J; F, V⟯) {f : C^∞⟮I, X; J, Y⟯}
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W} (hT : IsProperOnSupport ⇑T f) :
    smulSectionDualCLM s (pushforward T hT) =
      BundleTest.pushforward (smulSectionDualCLM (s.pullback f) T) f
        (hT.mono (dsupport_smulSectionDualCLM_subset _ T)) := by
  ext φ
  -- A cutoff equal to one near the part of `supp T` over the support of `φ` serves both sides.
  obtain ⟨χ, hχc, hχ⟩ := hT.exists_eventually_eq_one φ.isCompact_tsupport
  rw [BundleTest.pushforward_apply_eq_cutoffCompCLM _ φ hχc (hχ.filter_mono (nhdsSet_mono
    (inter_subset_inter_left _ (dsupport_smulSectionDualCLM_subset _ T)))),
    ← BundleTest.cutoffPushforwardCLM_apply, ← smulSectionDualCLM_cutoffPushforwardCLM,
    smulSectionDualCLM_apply, smulSectionDualCLM_apply, pushforward_apply_eq_cutoffCompCLM hT _ hχc
      (hχ.filter_mono (nhdsSet_mono (inter_subset_inter_right _
        (preimage_mono (closure_smulSectionCLM_ne_zero_subset s φ))))),
    cutoffPushforwardCLM_apply]

end TauCeti.BundleTest.Pullback
