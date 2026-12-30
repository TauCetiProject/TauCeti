/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
import TauCeti.Geometry.Manifold.VectorBundle.Associated.BilinMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The invariant pairing on the adjoint bundle

Let `P → B` be a principal `G`-bundle and `κ` an `Ad`-invariant bilinear form on the Lie algebra
`𝔤`. Then `κ` induces a smooth pairing of the fibres of the adjoint bundle `ad(P)`. On tensorial
one-forms `η` and `η'` on the total space, the form `κ(η ∧ η')` on the base
(`TauCeti.PrincipalBundle.adPairing`) is constructed without the adjoint bundle. This file
identifies it with the wedge along the fibre pairing of the corresponding sections of
`T^*B ⊗ ad(P)`. That is a fibrewise operation, so it also acts on sections which are not smooth.

## Main definitions

* `TauCeti.AssociatedBundle.adPairingSection`: the fibre pairing of `ad(P)`, as a smooth section.

## Main results

* `TauCeti.AssociatedBundle.adPairingSection_apply`: the fibre pairing is the fibre map `bilinMap`
  of `κ`.
* `TauCeti.AssociatedBundle.adPairingSection_mk`: the fibre pairing of `[p, X]` and `[p, Y]` is
  `κ X Y`.
* `TauCeti.AssociatedBundle.adPairingSection_comm`: for a symmetric `κ`, the fibre pairing is
  symmetric.
* `TauCeti.AssociatedBundle.adPairingSection_lie_swap`: for a symmetric `κ`, the fibre pairing of
  `⁅x, z⁆` and `y` is antisymmetric in `x` and `y`.
* `TauCeti.AssociatedBundle.adPairing_val_apply`: `κ(η ∧ η')` is the pointwise wedge of the sections
  of `η` and `η'`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms of type `Ad` as forms with values in the adjoint bundle).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}

variable [LieGroup IG ∞ G]
  [FiniteDimensional ℝ EG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

variable (P) in
/-- The pairing of the fibres of `ad(P)` induced by the invariant form `κ`, as a smooth section. -/
def adPairingSection : Cₛ^∞⟮IB; AdjointModule IG G →L[ℝ] AdjointModule IG G →L[ℝ] ℝ,
    fun x : B ↦ AdjointBundle IG G P x →L[ℝ] AdjointBundle IG G P x →L[ℝ] Trivial B ℝ x⟯ :=
  ⟨fun x ↦ bilinMap G P (AdjointModule.adjointForm IG G κ) x, (Manifold.contMDiff_hom_iff
    (W := fun x : B ↦ AdjointBundle IG G P x →L[ℝ] Trivial B ℝ x) _).2 fun a ha ↦
    (Manifold.contMDiff_hom_iff (W := Trivial B ℝ) _).2 fun b hb ↦ by
      exact Trivial.contMDiff_mk_iff.2
        ⟨contMDiff_id, ha.bilinMap_associatedBundle (AdjointModule.adjointForm_smul_smul hκ) hb⟩⟩

/-- The fibre pairing of `ad(P)` is the fibre map `bilinMap` of the form `κ` on the adjoint
module. -/
theorem adPairingSection_apply {b : B} (x y : AdjointBundle IG G P b) :
    (adPairingSection (IB := IB) P hκ b x y : ℝ) =
      bilinMap G P (AdjointModule.adjointForm IG G κ) b x y := by
  rw [adPairingSection]
  rfl

/-- The fibre pairing of `ad(P)` evaluates on the classes `[p, X]` and `[p, Y]` as `κ X Y`. -/
@[simp]
theorem adPairingSection_mk {x : B} (p : P x) (X Y : EG) :
    adPairingSection (IB := IB) P hκ x (mk G p (AdjointModule.of (I := IG) (G := G) X))
      (mk G p (AdjointModule.of (I := IG) (G := G) Y)) = κ X Y := by
  rw [adPairingSection_apply, bilinMap_mk (AdjointModule.adjointForm_smul_smul hκ)]
  -- `X` and `Y` are elements of the Lie algebra only up to unfolding `TangentSpace`.
  exact AdjointModule.adjointForm_of κ X Y

/-- The fibre pairing of `ad(P)` is symmetric when `κ` is. -/
theorem adPairingSection_comm (hκs : ∀ u v, κ u v = κ v u) {b : B}
    (x y : AdjointBundle IG G P b) :
    adPairingSection (IB := IB) P hκ b x y = adPairingSection (IB := IB) P hκ b y x := by
  rw [adPairingSection_apply, adPairingSection_apply,
    bilinMap_comm (AdjointModule.adjointForm_comm hκs)]

/-- **The fibre pairing of `ad(P)` is invariant under the bracket**: for a symmetric `κ`, the
pairing of `⁅x, z⁆` and `y` is antisymmetric in `x` and `y`. -/
theorem adPairingSection_lie_swap (hκs : ∀ u v, κ u v = κ v u) {b : B}
    (x y z : AdjointBundle IG G P b) :
    adPairingSection (IB := IB) P hκ b ⁅x, z⁆ y = -adPairingSection (IB := IB) P hκ b ⁅y, z⁆ x := by
  rw [adPairingSection_apply, adPairingSection_apply]
  have hκG := AdjointModule.adjointForm_smul_smul hκ
  have hsymm := bilinMap_comm (G := G) (P := P)
    (AdjointModule.adjointForm_comm (I := IG) (G := G) hκs) b
  rw [hsymm ⁅x, z⁆ y, hsymm ⁅y, z⁆ x, ← lie_skew x z, ← lie_skew y z, map_neg, map_neg,
    ← AdjointBundle.bilinMap_lie_eq_neg_bilinMap_lie hκG z y x, hsymm ⁅z, y⁆ x, neg_neg]

/-- The pairing `κ(η ∧ η')` of tensorial one-forms is the pointwise wedge of their sections along
the fibre pairing of `ad(P)` induced by `κ`. -/
theorem adPairing_val_apply [IB.Boundaryless] [IG.Boundaryless]
    [ContMDiffFiberBundle ∞ G P IB IG] (η η' : adTensorialForms G P IB IG 1) (x : B) :
    (adPairing κ hκ η η').val x =
      wedgeOneSection (I := IB) (adPairingSection P hκ) x (adTensorialOneFormsEquivSection η x)
        (adTensorialOneFormsEquivSection η' x) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  obtain ⟨y, rfl⟩ := ManifoldTotalSpace.proj_surjective G P x
  -- Lift the tangent vectors of the base to the total space.
  have hsurj : Surjective (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) y) :=
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) y
  refine ContinuousAlternatingMap.ext fun u ↦ ?_
  choose v hv using fun i ↦ hsurj (u i)
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  have h := adPairing_apply_mfderiv (κ := κ) (hκ := hκ) (η := η) (η' := η') y v
  have hv' : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [funext hv, hv', SmoothForm.wedgeWith_apply_one_one] at h
  rw [h, hu, wedgeOneSection_apply_apply, ← hv 0, ← hv 1]
  simp only [adTensorialOneFormsEquivSection_proj_apply_mfderiv]
  exact congrArg₂ (· - ·) (adPairingSection_mk hκ _ _ _).symm (adPairingSection_mk hκ _ _ _).symm

end TauCeti.AssociatedBundle
