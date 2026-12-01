/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic

/-!
# Pulling back connection forms along morphisms of principal bundles

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle, possibly over
different bases, and let `f` be a smooth map between their total spaces which is equivariant along
a group homomorphism `φ : G →* H`, that is `f (x · g) = f x · φ g`. A connection form `A` on `Q`
pulls back to the `𝔥`-valued one-form `f^* A` on `P`. To turn it into a `𝔤`-valued form, apply a
continuous linear map `L : 𝔥 → 𝔤` which

* is a left inverse of the differential `dφ : 𝔤 → 𝔥` at the identity, `L (dφ ξ) = ξ`, and
* intertwines the adjoint actions, `L (Ad_{φ g} η) = Ad_g (L η)`.

Then `L ∘ f^* A` is a connection form on `P`
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_mpullback`). Indeed `f` carries the
fundamental vector field of `ξ` to that of `dφ ξ`
(`MonoidHom.mfderiv_rightFundamentalVectorField_of_map_op_smul`), on which `A` takes the value
`dφ ξ`, and `L` returns `ξ`; and `f ∘ R_g = R_{φ g} ∘ f`, so the equivariance `R^*_{φ g} A =
Ad_{φ g⁻¹} ∘ A` of `A` becomes, after `L`, the equivariance of `L ∘ f^* A` under `g`.

Two choices of `L` cover the classical situations.

* **Homomorphisms with invertible differential.** When `dφ` is a linear isomorphism, as for a
  covering homomorphism such as `Spinᶜ(n) → SO(n) × U(1)`, its inverse is the only possible `L`,
  and it intertwines the adjoint actions by the naturality of `Ad`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`). Connection forms on `Q`
  thus lift to `P`.
* **The identity of the structure group.** For `φ = id` and `L = id` the pullback `f^* A` along a
  `G`-equivariant smooth map is itself a connection form
  (`TauCeti.PrincipalBundle.IsConnectionForm.mpullback`). This covers bundle isomorphisms and the
  canonical map from the pullback bundle `u *ᵖ P` along a smooth map `u : B' → B` to `P`, so
  connection forms pull back to pullback bundles
  (`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pullbackLift`).

For the inclusion of a reduction to a subgroup `G ⊆ H` with an `Ad(G)`-invariant complement `𝔪` of
`𝔤` in `𝔥`, the projection of `𝔥 = 𝔤 ⊕ 𝔪` onto `𝔤` is such an `L`, so the theorem also restricts
connection forms to reductions.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_rightFundamentalVectorField`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_mfderiv_op_smul`: `f^* A` takes the
  value `dφ ξ` on `ξ♯` and transforms by `Ad((φ g)⁻¹)` under right translation by `g`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_mpullback`: `L ∘ f^* A` is a connection form.
* `TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`: the case of a homomorphism
  whose differential at the identity is invertible.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback`: the pullback along an equivariant map of
  principal `G`-bundles.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pullbackLift`: the pullback to the pullback
  bundle.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections, Propositions 6.1 and 6.4).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {B' H : Type*}
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B']
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [IsManifold IB' ∞ B'] [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB' IH]

namespace IsConnectionForm

variable {A : SmoothForm (IB'.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace H Q}

/-- **The pullback of a connection form on fundamental vector fields.** Let `f` be a smooth map of
total spaces which is equivariant along a homomorphism `φ : G →* H` differentiable at the identity,
`f (x · g) = f x · φ g`. For a connection form `A` on `Q`, the pullback `f^* A` takes the value
`dφ ξ` on the fundamental vector field of `ξ`. -/
theorem mpullback_apply_rightFundamentalVectorField (hA : IsConnectionForm A) (φ : G →* H)
    (hf : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ f)
    (hfφ : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op (φ g) • f x)
    (hφ : MDifferentiableAt IG IH φ 1) (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    (SmoothForm.mpullback f hf A).val x ![rightFundamentalVectorField (IB.prod IG) ξ x] =
      φ.groupLieAlgebraMap IG IH ξ := by
  rw [SmoothForm.mpullback_apply_one, φ.mfderiv_rightFundamentalVectorField_of_map_op_smul
    ((hf x).mdifferentiableAt (by simp)) hφ (mdifferentiableAt_orbit (n := ∞) (by simp) x 1)
    (mdifferentiableAt_orbit (n := ∞) (by simp) (f x) 1) (fun g ↦ hfφ g x) ξ,
    hA.apply_rightFundamentalVectorField]

/-- **The pullback of a connection form is equivariant along the homomorphism.** Let `f` be a
smooth map of total spaces which is equivariant along a homomorphism `φ : G →* H`,
`f (x · g) = f x · φ g`. For a connection form `A` on `Q`, right translation by `g` transforms the
pullback `f^* A` by `Ad((φ g)⁻¹)`. -/
theorem mpullback_apply_mfderiv_op_smul (hA : IsConnectionForm A) (φ : G →* H)
    (hf : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ f)
    (hfφ : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op (φ g) • f x) (g : G)
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback f hf A).val (op g • x)
        ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IH) (φ g)⁻¹
        ((SmoothForm.mpullback f hf A).val x ![v]) := by
  rw [SmoothForm.mpullback_apply_one, SmoothForm.mpullback_apply_one]
  -- Differentiate `f ∘ R_g = R_{φ g} ∘ f` at `x` along `v`.
  have hfun : (f ∘ fun y ↦ op g • y) = (fun z ↦ op (φ g) • z) ∘ f := funext (hfφ g)
  have e₁ := mfderiv_comp_apply_of_eq x ((hf (op g • x)).mdifferentiableAt (by simp))
    ((contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g) x).mdifferentiableAt (by simp))
    rfl v
  have e₂ := mfderiv_comp_apply_of_eq x
    ((contMDiff_const_smul (I := IB'.prod IH) (n := ∞) (op (φ g)) (f x)).mdifferentiableAt
      (by simp)) ((hf x).mdifferentiableAt (by simp)) rfl v
  rw [hfun] at e₁
  rw [← e₁, e₂, hfφ g x, hA.apply_mfderiv_op_smul]

/-- **Pulling back a connection form along a morphism of principal bundles.** Let `f` be a smooth
map of total spaces which is equivariant along a homomorphism `φ : G →* H`,
`f (x · g) = f x · φ g`, and let `L : 𝔥 → 𝔤` be a continuous linear left inverse of the differential
`dφ` at the identity which intertwines the adjoint actions, `L (Ad_{φ g} η) = Ad_g (L η)`. Then for
every connection form `A` on `Q`, the form `L ∘ f^* A` is a connection form on `P`. -/
theorem mapCoeff_mpullback (hA : IsConnectionForm A) (φ : G →* H)
    (hf : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ f)
    (hfφ : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op (φ g) • f x)
    {L : EH →L[ℝ] EG} (hL : ∀ ξ, L (φ.groupLieAlgebraMap IG IH ξ) = ξ)
    (hLAd : ∀ (g : G) (η : GroupLieAlgebra IH H),
      L (Lie.adjointContinuousLinearMap (I := IH) (φ g) η) =
        Lie.adjointContinuousLinearMap (I := IG) g (L η)) :
    IsConnectionForm (SmoothForm.mapCoeff L (SmoothForm.mpullback f hf A)) where
  apply_rightFundamentalVectorField x ξ := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    by_cases hφ : MDifferentiableAt IG IH φ 1
    · rw [hA.mpullback_apply_rightFundamentalVectorField φ hf hfφ hφ]
      exact hL ξ
    · -- Otherwise `dφ = 0`, and its left inverse `L` forces the Lie algebra of `G` to be zero.
      have h0 (ζ : GroupLieAlgebra IG G) : ζ = 0 := by
        rw [← hL ζ, MonoidHom.groupLieAlgebraMap_apply, mfderiv_zero_of_not_mdifferentiableAt hφ,
          zero_apply]
        -- The zero is that of the tangent space at `1`, which is the model space `EH`.
        exact L.map_zero
      exact (h0 _).trans (h0 ξ).symm
  apply_mfderiv_op_smul g x v := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
      hA.mpullback_apply_mfderiv_op_smul φ hf hfφ, ← map_inv]
    exact hLAd g⁻¹ _

/-- **Lifting connection forms along a homomorphism with invertible differential.** If the
differential at the identity of `φ : G →* H` is a continuous linear isomorphism `e`, as for a
covering homomorphism, then for every smooth map `f` of total spaces equivariant along `φ` and every
connection form `A` on `Q`, the form `e⁻¹ ∘ f^* A` is a connection form on `P`. -/
theorem mapCoeff_symm_mpullback (hA : IsConnectionForm A) (φ : G →* H)
    (hf : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ f)
    (hfφ : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op (φ g) • f x)
    (e : EG ≃L[ℝ] EH) (he : (e : EG →L[ℝ] EH) = φ.groupLieAlgebraMap IG IH) :
    IsConnectionForm
      (SmoothForm.mapCoeff (e.symm : EH →L[ℝ] EG) (SmoothForm.mpullback f hf A)) := by
  have hd (ξ : GroupLieAlgebra IG G) : φ.groupLieAlgebraMap IG IH ξ = e ξ :=
    (DFunLike.congr_fun he ξ).symm
  exact hA.mapCoeff_mpullback φ hf hfφ
    (fun ξ ↦ (congrArg e.symm (hd ξ)).trans (e.symm_apply_apply ξ))
    (φ.symm_adjointContinuousLinearMap_of_groupLieAlgebraMap_eq he)

/-- **Pulling back a connection form along an equivariant map.** For a smooth map `f` from the
total space of a principal `G`-bundle `P` to that of a principal `G`-bundle `Q'` with
`f (x · g) = f x · g`, the pullback `f^* A` of a connection form on `Q'` is a connection form on
`P`. -/
theorem mpullback {Q' : B' → Type*}
    [TopologicalSpace (TotalSpace G Q')] [∀ b, TopologicalSpace (Q' b)]
    [FiberBundle G Q'] [∀ b, MulAction Gᵐᵒᵖ (Q' b)] [PrincipalBundle G Q']
    [ContMDiffFiberBundle ∞ G Q' IB' IG]
    {A : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q') EG 1}
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q'} (hA : IsConnectionForm A)
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x) :
    IsConnectionForm (SmoothForm.mpullback f hf A) := by
  -- `GroupLieAlgebra IG G` unfolds to the model space `EG`, so after `dφ = id` both identity maps
  -- agree with `ContinuousLinearMap.id ℝ EG` by `rfl`.
  have h := hA.mapCoeff_mpullback (MonoidHom.id G) hf hfg (L := ContinuousLinearMap.id ℝ EG)
    (fun ξ ↦ by rw [MonoidHom.groupLieAlgebraMap_id]; rfl) fun _ _ ↦ rfl
  rwa [SmoothForm.mapCoeff_id, LinearMap.id_apply] at h

/-- **Connection forms on pullback bundles.** For a smooth map `u : B' → B`, the pullback of a
connection form `A` on `P` along the canonical map `Bundle.Pullback.lift u` from the total space of
the pullback bundle `u *ᵖ P` is a connection form on `u *ᵖ P`. -/
theorem mpullback_pullbackLift [∀ b, Nonempty (P b)]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (u : C^∞⟮IB', B'; IB, B⟯) :
    IsConnectionForm (SmoothForm.mpullback
      (fun z : ManifoldTotalSpace G ((u : B' → B) *ᵖ P) ↦ ManifoldTotalSpace.homeomorph G P
        (Pullback.lift u ((ManifoldTotalSpace.homeomorph G ((u : B' → B) *ᵖ P)).symm z)))
      (ManifoldTotalSpace.contMDiff_pullbackLift ∞ IG u u.contMDiff) A) :=
  hA.mpullback _ fun g ↦ ManifoldTotalSpace.pullbackLift_smul u (op g)

end IsConnectionForm

end TauCeti.PrincipalBundle
