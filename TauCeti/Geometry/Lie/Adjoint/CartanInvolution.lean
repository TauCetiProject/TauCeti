/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Derivation.NormedExp
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Conjugacy
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-!
# Conjugacy of Cartan involutions of the Lie algebra of a Lie group

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, the left-invariant derivations.
The adjoint-exponential formula `Ad (lieExp X) = exp (ad X)`
(`LeftInvariantDerivation.Ad_lieExp`) identifies `Ad (lieExp X)` with the inner automorphism
`e^{ad X}` of the Lie algebra `𝔤`, in the norm-free form `(LieDerivation.ad ℝ 𝔤 X).normedExp`. So
the conjugacy of Cartan involutions (`LieEquiv.IsCartanInvolution.exists_conj_normedExp_ad_eq`) says
that two Cartan involutions `θ` and `θ'` of `𝔤` are conjugate under the adjoint action of `G`:
`θ' = Ad (lieExp Z) θ Ad (lieExp Z)⁻¹` for some `Z` in the `-1`-eigenspace `𝔭` of `θ`.

## Main results

* `LeftInvariantDerivation.Ad_lieExp_eq_normedExp`: `Ad (lieExp X) = e^{ad X}`, as automorphisms of
  the Lie algebra.
* `LieEquiv.IsCartanInvolution.exists_conj_Ad_lieExp_eq`: conjugacy of Cartan involutions under the
  adjoint action.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, Corollary 6.19.
-/

public section

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The adjoint-exponential formula**, as an identity of automorphisms of the Lie algebra:
`Ad (lieExp X)` is the exponential `e^{ad X}` of the inner derivation `ad X`. -/
theorem LeftInvariantDerivation.Ad_lieExp_eq_normedExp (X : LeftInvariantDerivation I G) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    TauCeti.Lie.Ad (I := I) (lieExp X) =
      (LieDerivation.ad ℝ (LeftInvariantDerivation I G) X).normedExp := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  refine LieDerivation.eq_normedExp_of_toMatrix_eq b ?_
  have h := ContinuousLinearMap.toMatrix_exp b
    (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X))
  rw [← X.Ad_lieExp] at h
  rw [LieDerivation.coe_ad_apply_eq_ad_apply]
  exact h

/-- **Conjugacy of Cartan involutions under the adjoint action.** Any two Cartan involutions `θ` and
`θ'` of the Lie algebra of a Lie group are conjugate by `Ad (lieExp Z)` for some `Z` in the
`-1`-eigenspace `𝔭` of `θ`. -/
theorem LieEquiv.IsCartanInvolution.exists_conj_Ad_lieExp_eq
    {θ θ' : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G}
    (hθ : θ.IsCartanInvolution) (hθ' : θ'.IsCartanInvolution) :
    ∃ Z ∈ θ.cartanP, (TauCeti.Lie.Ad (I := I) (lieExp Z)).conj θ = θ' := by
  have := hθ.finiteDimensional
  obtain ⟨Z, hZ, h⟩ := hθ.exists_conj_normedExp_ad_eq hθ'
  exact ⟨Z, hZ, by rw [Z.Ad_lieExp_eq_normedExp, h]⟩
