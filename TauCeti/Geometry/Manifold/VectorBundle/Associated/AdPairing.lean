/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff.Section
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.AdjointSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior

/-!
# The invariant pairing of one-forms with values in the adjoint bundle

Let `P → B` be a principal `G`-bundle and `κ` a bilinear form on the Lie algebra `𝔤` which is
invariant under the adjoint action. The invariant pairing `κ(a ∧ b)` of two tensorial one-forms on
the total space (`TauCeti.PrincipalBundle.adPairing`), a real two-form on `B`, is the wedge of the
corresponding `ad(P)`-valued one-forms for the fibre pairing
`TauCeti.AssociatedBundle.adPairingSection` of `κ` on the adjoint bundle. That wedge is a fibrewise
operation, so it also acts on sections which are not smooth.

## Main results

* `TauCeti.PrincipalBundle.adPairing_apply_one_one`: the value
  `κ(a ∧ b) (u, v) = κ (α u, β v) - κ (α v, β u)`, where `α` and `β` are the `ad(P)`-valued forms of
  `a` and `b`.
* `TauCeti.AssociatedBundle.adPairing_val_apply`: `κ(a ∧ b)` is the pointwise wedge of the sections
  of `a` and `b`.
* `TauCeti.AssociatedBundle.mapCoeffSection_adPairingSection_apply`: for a symmetric `κ`, the
  pairing `κ(c, ξ)` of a `k`-form and a zero-form is the fibrewise pairing of their sections.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §3 (the invariant pairing of `ad P`-valued forms).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms of type `Ad` as forms with values in the adjoint bundle).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)

namespace TauCeti.PrincipalBundle

open AssociatedBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [LieGroup IG ∞ G] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [IB.Boundaryless] [IG.Boundaryless]
  (a b : adTensorialForms G P IB IG 1)

/-- **The invariant pairing of tensorial one-forms on the base**:
`κ(a ∧ b) (u, v) = κ (α u, β v) - κ (α v, β u)`, where `α` and `β` are the `ad(P)`-valued one-forms
of `a` and `b`. -/
theorem adPairing_apply_one_one (x : B) (u v : TangentSpace IB x) :
    (adPairing κ hκ a b).val x ![u, v] =
      adPairingSection P IB κ hκ x (adTensorialOneFormsEquivSection a x u)
          (adTensorialOneFormsEquivSection b x v) -
        adPairingSection P IB κ hκ x (adTensorialOneFormsEquivSection a x v)
          (adTensorialOneFormsEquivSection b x u) := by
  obtain ⟨y, rfl⟩ := ManifoldTotalSpace.proj_surjective G P x
  obtain ⟨u, rfl⟩ := (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv
    (by simp) y u
  obtain ⟨v, rfl⟩ := (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv
    (by simp) y v
  have h := adPairing_apply_mfderiv (hκ := hκ) (η := a) (η' := b) y ![u, v]
  rw [SmoothForm.wedgeWith_apply_one_one] at h
  simp only [adTensorialOneFormsEquivSection_proj_apply_mfderiv, adPairingSection_mk_mk]
  refine Eq.trans (congrArg _ (funext fun i ↦ ?_)) h
  fin_cases i <;> rfl

/-- The pairing `κ(a ∧ b)` of tensorial one-forms is the pointwise wedge of their sections along
the fibre pairing of `ad(P)` induced by `κ`. -/
theorem _root_.TauCeti.AssociatedBundle.adPairing_val_apply [FiniteDimensional ℝ EB] [T2Space B]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB] (x : B) :
    (adPairing κ hκ a b).val x =
      SmoothBundleForm.wedgeOneSection (I := IB) (adPairingSection P IB κ hκ) x
        (adTensorialOneFormsEquivSection a x) (adTensorialOneFormsEquivSection b x) := by
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu, SmoothBundleForm.wedgeOneSection_apply_apply]
  exact adPairing_apply_one_one hκ a b x (u 0) (u 1)

/-- The pairing `κ(c, ξ)` of a tensorial `k`-form `c` and a tensorial zero-form `ξ`, for a
symmetric `κ`, is the fibrewise pairing of the corresponding sections of `Λᵏ T*B ⊗ ad(P)` and
`ad(P)`. -/
theorem _root_.TauCeti.AssociatedBundle.mapCoeffSection_adPairingSection_apply
    [FiniteDimensional ℝ EB] [T2Space B]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    (hκs : ∀ u v, κ u v = κ v u) {k : ℕ} (c : adTensorialForms G P IB IG k)
    (ξ : adTensorialForms G P IB IG 0) (x : B) :
    SmoothBundleForm.mapCoeffSection k (adPairingSection P IB κ hκ) x
        (adTensorialZeroFormsEquivSection ξ x)
        ((adTensorialFormsEquivAdjointBundleForms G P IB IG k c).toContMDiffSection x) =
      (adPairing κ hκ c ξ).val x := by
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P x
  obtain ⟨v, hv⟩ : ∃ v : Fin k → TangentSpace (IB.prod IG)
      (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩),
      (fun i ↦ mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) _ (v i)) = w := by
    choose v hv using fun i ↦
      (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp)
        (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) (w i)
    exact ⟨v, funext hv⟩
  rw [SmoothBundleForm.mapCoeffSection_apply_apply,
    SmoothBundleForm.toContMDiffSection_apply, coe_adTensorialFormsEquivAdjointBundleForms, ← hv]
  refine (congrArg₂ (fun u v ↦ adPairingSection P IB κ hκ x u v)
    (adTensorialZeroFormsEquivSection_apply_eq_mk ξ p)
    (adjointBundleForm_apply_mfderiv (mem_adTensorialForms.1 c.property) p v)).trans ?_
  have h := adPairing_apply_mfderiv (hκ := hκ) (η := c) (η' := ξ)
    (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) v
  rw [ManifoldTotalSpace.proj_homeomorph] at h
  refine .trans ?_ h.symm
  rw [SmoothForm.wedgeWith_apply_zero_right, hκs]
  exact adPairingSection_mk_mk _ _ _ _

end TauCeti.PrincipalBundle
