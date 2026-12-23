/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# The Lie map of a conjugated homomorphism

Let `φ : K → G` be a smooth homomorphism of Lie groups and `g ∈ G`. The homomorphism
`ψ x = g φ(x) g⁻¹` has differential `dψ = Ad g ∘ dφ` at the identity
(`ContMDiffMonoidMorphism.lieMap_eq_Ad_comp_of_apply_eq`, and `ContMDiffMonoidMorphism.lieMap_conj`
for `ContMDiffMonoidMorphism.conj`): both
sides carry the one-parameter subgroup `exp(t X)` of `K` to the one-parameter subgroup
`g exp(t dφ X) g⁻¹ = exp(t Ad g (dφ X))` of `G`, and a one-parameter subgroup determines its
generator. In particular, conjugating a homomorphism by `g` transports the
data read off from its differential, for instance the coroot and root vectors of a rank-one
homomorphism `SU(2) → G`, by `Ad g`.

The adjoint action is natural: for a continuous homomorphism `f : G → K` of Lie groups,
`df (Ad g X) = Ad (f g) (df X)` (`ContinuousMonoidHom.lieMap_Ad`).
-/

public section

noncomputable section

open TauCeti.Lie
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [LieGroup I ∞ G] [LieGroup I' ∞ K]

namespace ContMDiffMonoidMorphism

/-- **The Lie map of a conjugated homomorphism.** If the smooth homomorphisms `φ ψ : K → G`
satisfy `ψ x = g φ(x) g⁻¹` for every `x`, then `dψ = Ad g ∘ dφ`. -/
theorem lieMap_eq_Ad_comp_of_apply_eq (φ ψ : ContMDiffMonoidMorphism I' I ∞ K G) (g : G)
    (h : ∀ x, ψ x = g * φ x * g⁻¹) :
    lieMap ψ = (Ad (I := I) g).toLieHom.comp (lieMap φ) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space K := I'.t2Space_of_lieGroup ∞
  refine LieHom.ext fun X ↦ oneParameterSubgroup_injective (I := I) (G := G) ?_
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← map_lieExp, h, map_lieExp, conj_lieExp, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    ← map_smul, ← map_smul]

/-- **The Lie map of a conjugate.** The differential of `φ.conj g : x ↦ g φ(x) g⁻¹` is
`Ad g ∘ dφ`. -/
theorem lieMap_conj (φ : ContMDiffMonoidMorphism I' I ∞ K G) (g : G) :
    lieMap (φ.conj g) = (Ad (I := I) g).toLieHom.comp (lieMap φ) :=
  lieMap_eq_Ad_comp_of_apply_eq φ _ g (φ.conj_apply g)

end ContMDiffMonoidMorphism

/-- **Naturality of the adjoint action.** For a continuous homomorphism `f : G → K` of Lie groups,
`df (Ad g X) = Ad (f g) (df X)`. -/
theorem ContinuousMonoidHom.lieMap_Ad (f : G →ₜ* K) (g : G) (X : LeftInvariantDerivation I G) :
    lieMap (I := I) (I' := I') f (Ad (I := I) g X) =
      Ad (I := I') (f g) (lieMap (I := I) (I' := I') f X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space K := I'.t2Space_of_lieGroup ∞
  have key (Y : LeftInvariantDerivation I G) :
      lieExp (lieMap (I := I) (I' := I') f (Ad (I := I) g Y)) =
        lieExp (Ad (I := I') (f g) (lieMap (I := I) (I' := I') f Y)) := by
    rw [← map_lieExp, ← conj_lieExp, map_mul, map_mul, map_inv, map_lieExp (I' := I'), conj_lieExp]
  refine oneParameterSubgroup_injective (I := I') (G := K) ?_
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply]
  simpa only [map_smul] using key (t.toAdd • X)

/-- For an automorphism `θ` of a Lie group, `dθ (Ad g X) = Ad (θ g) (dθ X)`; more generally for an
isomorphism of Lie groups. -/
theorem ContinuousMulEquiv.lieEquiv_Ad (e : G ≃ₜ* K) (g : G) (X : LeftInvariantDerivation I G) :
    e.lieEquiv I I' (Ad (I := I) g X) = Ad (I := I') (e g) (e.lieEquiv I I' X) := by
  rw [lieEquiv_apply, lieEquiv_apply]
  exact ContinuousMonoidHom.lieMap_Ad (ContinuousMonoidHom.ofClass e) g X
