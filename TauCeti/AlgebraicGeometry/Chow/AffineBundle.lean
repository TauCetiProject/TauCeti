/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Chow.AffineSpace
import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
import TauCeti.AlgebraicGeometry.Chow.PullbackSurjective
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth

/-!
# Pullback of cycles to the affine line over a scheme

For a quasi-compact scheme `X` locally of finite type over a field, every class in
`CH_{m+1}(𝔸¹_X)` is the class of the pullback of an `m`-cycle on `X`
(`Chow.cycleClass_comp_cyclesPullback_affineLine_surjective`). This is the case of the trivial line
bundle in Fulton, *Intersection Theory*, Proposition 1.9. The fibres of `𝔸¹_X ⟶ X` are affine lines
over the residue fields, on which every point is the divisor of a polynomial.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Chow

/-- The fibres of affine space over `X` are the affine spaces over the residue fields. -/
private noncomputable def affineSpaceFiberIso (σ : Type u) (X : Scheme.{u}) (x : X) :
    (𝔸(σ; X) ↘ X).fiber x ≅ Spec (.of (MvPolynomial σ (X.residueField x))) :=
  (AffineSpace.isPullback_map (n := σ) (X.fromSpecResidueField x)).isoPullback.symm ≪≫
    AffineSpace.SpecIso σ (X.residueField x)

/-- The affine line over `X` has pure relative dimension one. -/
instance pureRelativeDimension_one_affineSpace (σ : Type u) [Unique σ] (X : Scheme.{u}) :
    PureRelativeDimension 1 (𝔸(σ; X) ↘ X) :=
  haveI := AffineSpace.smoothOfRelativeDimension_of_card_eq X (n := σ) (m := 1) (by simp)
  inferInstance

/-- **Pullback to the affine line is surjective.** For a quasi-compact scheme `X` locally of finite
type over a field, every class in `CH_{m+1}(𝔸¹_X)` is the class of the pullback of an `m`-cycle
on `X`. -/
theorem cycleClass_comp_cyclesPullback_affineLine_surjective (k : Type u) [Field k] (σ : Type u)
    [Unique σ] (X : Scheme.{u}) [CompactSpace X] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [𝔸(σ; X).Over (Spec (.of k))]
    [LocallyOfFiniteType (𝔸(σ; X) ↘ Spec (.of k))] [(𝔸(σ; X) ↘ X).IsOver (Spec (.of k))]
    [IsLocallyNoetherian 𝔸(σ; X)] {m : ℤ} :
    Function.Surjective ((cycleClass (X := 𝔸(σ; X))).comp
      (cyclesPullback k (𝔸(σ; X) ↘ X) 1 (m := m))) := by
  have : CompactSpace 𝔸(σ; X) := QuasiCompact.compactSpace_of_compactSpace (𝔸(σ; X) ↘ X)
  have (x : X) : IsIntegral ((𝔸(σ; X) ↘ X).fiber x) :=
    isIntegral_of_isOpenImmersion (affineSpaceFiberIso σ X x).hom
  refine cycleClass_comp_cyclesPullback_surjective k _ 1 fun x j hj ↦ ?_
  obtain rfl : j = 0 := by omega
  let K := X.residueField x
  let e : Spec (.of (MvPolynomial σ K)) ≅ Spec (.of (Polynomial K)) :=
    Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K σ).symm.toRingEquiv.toCommRingCatIso.op
  have := subsingleton_chowGroup_zero_affineLine K
  exact (ChowGroup.equivOfIso (affineSpaceFiberIso σ X x ≪≫ e)).toEquiv.subsingleton

end TauCeti.AlgebraicGeometry.Chow
