/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RelativePosition.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Dominance.LeastDominant
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Bounded relative positions

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, let `D(X) → G` be a
homomorphism, given by `π : H →ₐc[R] R[X]`, and let `P` be a root datum with weight lattice `X`,
coweight lattice `Y` and base `b`. A coweight `μ ∈ Y` is a cocharacter of `D(X)`, and so it defines
a relative position for the points of `G(K)` over a ring `O` with a map to `K`
(`TauCeti.Cocharacter.HasRelativePosition`).

This file defines the points of relative position at most a coweight `λ`: those with a dominant
relative position `μ` such that `λ - μ` is a sum of simple coroots. If the simple reflections of `P`
are induced by elements of the Weyl group of `D(X)` in `G`, then coweights in one Weyl orbit define
the same relative position. So every position is given by a dominant coweight, and the inverse of a
point of position `μ` has position `-w₀ μ`, for the longest element `w₀` of the Weyl group.

## Main definitions

* `BialgHom.HasRelativePositionLE O π b lam g`: the point `g` has a dominant relative position which
  is at most `lam` in the integral dominance order of the coweights.

## Main results

* `BialgHom.hasRelativePositionLE_zero_iff`: the points of position at most zero are the points of
  `G(O)`.
* `BialgHom.hasRelativePosition_coweightCocharacter_smul_iff`: coweights in one Weyl orbit define
  the same relative position.
* `BialgHom.exists_mem_dominantChamber_hasRelativePosition`: a relative position given by a coweight
  is given by a dominant one.
* `BialgHom.hasRelativePosition_neg_longestElement_smul_inv_iff` and
  `BialgHom.hasRelativePositionLE_neg_longestElement_smul_inv_iff`: the position of `g⁻¹`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §VI.2.
-/

public section

open RootPairing TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

variable {R H K X Y ι : Type*} (O : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing K] [Algebra R K] [CommRing O] [Algebra R O] [Algebra O K] [IsScalarTower R O K]
  [AddCommGroup X] [AddCommGroup Y] (π : H →ₐc[R] MonoidAlgebra R (Multiplicative X))
  {P : RootPairing ι ℤ X Y} (b : P.Base)

/-- The point `g ∈ G(K)` has **relative position at most** the coweight `lam` if its relative
position is given by a dominant coweight `μ` such that `lam - μ` is a sum of simple coroots. -/
def HasRelativePositionLE (lam : Y) (g : WithConv (H →ₐ[R] K)) : Prop :=
  ∃ μ ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip μ lam ∧
    HasRelativePosition O (π.cocharacter (P.coweightCocharacter μ)) g

variable {O π b} {lam lam' μ : Y} {g : WithConv (H →ₐ[R] K)}

/-- The defining condition of `HasRelativePositionLE`. -/
theorem hasRelativePositionLE_iff :
    HasRelativePositionLE O π b lam g ↔ ∃ μ ∈ dominantChamber P.flip b.flip,
      P.flip.rootLE b.flip μ lam ∧
        HasRelativePosition O (π.cocharacter (P.coweightCocharacter μ)) g :=
  Iff.rfl

/-- A point of dominant relative position `μ` has relative position at most `μ`. -/
theorem _root_.TauCeti.Cocharacter.HasRelativePosition.hasRelativePositionLE
    (h : HasRelativePosition O (π.cocharacter (P.coweightCocharacter μ)) g)
    (hμ : μ ∈ dominantChamber P.flip b.flip) : HasRelativePositionLE O π b μ g :=
  ⟨μ, hμ, P.flip.rootLE_refl b.flip μ, h⟩

/-- The bound on the relative position can be increased in the dominance order. -/
theorem HasRelativePositionLE.mono (h : HasRelativePositionLE O π b lam g)
    (hle : P.flip.rootLE b.flip lam lam') : HasRelativePositionLE O π b lam' g :=
  let ⟨μ, hμ, hμlam, hg⟩ := h
  ⟨μ, hμ, P.flip.rootLE_trans b.flip hμlam hle, hg⟩

/-- Left multiplication by a point of `G(O)` does not change a bound on the relative position. -/
theorem hasRelativePositionLE_mapValue_mul_iff (a : WithConv (H →ₐ[R] O)) :
    HasRelativePositionLE O π b lam (AlgHom.mapValue (IsScalarTower.toAlgHom R O K) a * g) ↔
      HasRelativePositionLE O π b lam g := by
  simp only [hasRelativePositionLE_iff, hasRelativePosition_mapValue_mul_iff]

/-- Right multiplication by a point of `G(O)` does not change a bound on the relative position. -/
theorem hasRelativePositionLE_mul_mapValue_iff (a : WithConv (H →ₐ[R] O)) :
    HasRelativePositionLE O π b lam (g * AlgHom.mapValue (IsScalarTower.toAlgHom R O K) a) ↔
      HasRelativePositionLE O π b lam g := by
  simp only [hasRelativePositionLE_iff, hasRelativePosition_mul_mapValue_iff]

/-- **Compatibility of the bounds with unramified extensions**, under the hypotheses of
`TauCeti.Cocharacter.HasRelativePosition.mapValue`. -/
theorem HasRelativePositionLE.mapValue (h : HasRelativePositionLE O π b lam g) {O' K' : Type*}
    [CommRing O'] [Algebra R O'] [CommRing K'] [Algebra R K'] [Algebra O' K']
    [IsScalarTower R O' K'] (φ : O →ₐ[R] O') (f : K →ₐ[R] K')
    (hf : f.comp (IsScalarTower.toAlgHom R O K) = (IsScalarTower.toAlgHom R O' K').comp φ)
    (hφ : ∀ ϖ, Irreducible ϖ → Irreducible (φ ϖ)) :
    HasRelativePositionLE O' π b lam (AlgHom.mapValue f g) :=
  let ⟨μ, hμ, hle, hg⟩ := h
  ⟨μ, hμ, hle, hg.mapValue φ f hf hφ⟩

/-- **Relative position at most zero** means that the point is a point of `G(O)`. -/
@[simp]
theorem hasRelativePositionLE_zero_iff [IsDomain O] [IsDiscreteValuationRing O]
    [IsFractionRing O K] [Finite ι] :
    HasRelativePositionLE O π b 0 g ↔
      g ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range := by
  rw [← hasRelativePosition_cocharacter_one_iff π, ← P.coweightCocharacter_zero]
  refine ⟨fun ⟨μ, hμ, hle, hg⟩ ↦ ?_,
    fun h ↦ h.hasRelativePositionLE (zero_mem_dominantChamber _ _)⟩
  -- The coweight `μ` is dominant and lies in the coroot lattice, so also `0 ≤ μ`.
  have := b.flip.isReduced
  have hspan := neg_mem (P.flip.sub_mem_rootSpan_of_rootLE (S := ℤ) b.flip hle)
  rw [zero_sub, neg_neg] at hspan
  have hle' := (P.flip.rootLE_zero_left_iff b.flip μ).mpr
    (P.flip.mem_posRootCone_of_mem_dominantChamber_of_mem_rootSpan b.flip hμ hspan)
  rwa [P.flip.rootLE_antisymm b.flip hle hle'] at hg

section WeylGroup

variable [ConnectedSpace (PrimeSpectrum R)] [Finite ι] {hπ : Function.Surjective π}
  (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ,
    ∀ x : X, σ (.ofAdd x) = .ofAdd (P.reflection i x))
include hW

/-- **Coweights in one orbit of the Weyl group define the same relative position.** -/
theorem hasRelativePosition_coweightCocharacter_smul_iff (w : P.flip.weylGroup) (μ : Y) :
    HasRelativePosition O (π.cocharacter (P.coweightCocharacter (w • μ))) g ↔
      HasRelativePosition O (π.cocharacter (P.coweightCocharacter μ)) g := by
  obtain ⟨v, rfl⟩ := P.weylGroupFlipEquiv.surjective w
  obtain ⟨σ, hσ, hσx⟩ := exists_mem_weylGroup_forall_ofAdd_smul π hπ b hW v
  have hμ : (P.coweightCocharacter (P.weylGroupFlipEquiv v • μ)).comp σ.toMonoidHom =
      P.coweightCocharacter μ := by
    refine MonoidHom.ext fun x ↦ ?_
    rw [← ofAdd_toAdd x, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hσx,
      coweightCocharacter_apply, toAdd_ofAdd, P.toLinearMap_smul_weylGroupFlipEquiv_smul,
      coweightCocharacter_apply, toAdd_ofAdd]
  rw [← hμ, hasRelativePosition_cocharacter_comp_iff_of_mem_weylGroup hσ]

/-- Every relative position given by a coweight is given by a dominant coweight, which has the same
class modulo the coroot lattice. -/
theorem exists_mem_dominantChamber_hasRelativePosition
    (h : HasRelativePosition O (π.cocharacter (P.coweightCocharacter μ)) g) :
    ∃ ν ∈ dominantChamber P.flip b.flip, ν - μ ∈ P.flip.rootSpan ℤ ∧
      HasRelativePosition O (π.cocharacter (P.coweightCocharacter ν)) g := by
  have := b.flip.isReduced
  have := P.flip.finite_weylGroup_of_base b.flip
  obtain ⟨w, hw⟩ := exists_mem_dominantChamber_of_finite_weylGroup P.flip b.flip μ
  exact ⟨w • μ, hw, weylGroup.smul_sub_mem_rootSpan w μ,
    (hasRelativePosition_coweightCocharacter_smul_iff hW w μ).mpr h⟩

/-- **The dominant position of the inverse**: if `g` has relative position `μ`, then `g⁻¹` has
relative position `-w₀ μ`, for the longest element `w₀` of the Weyl group. This coweight is dominant
if `μ` is (`TauCeti.neg_smul_mem_dominantChamber_longestElement`). -/
theorem hasRelativePosition_neg_longestElement_smul_inv_iff [P.flip.IsReduced] (μ : Y) :
    HasRelativePosition O (π.cocharacter
      (P.coweightCocharacter (-(longestElement P.flip b.flip • μ)))) g⁻¹ ↔
      HasRelativePosition O (π.cocharacter (P.coweightCocharacter μ)) g := by
  rw [coweightCocharacter_neg, hasRelativePosition_cocharacter_inv_iff,
    hasRelativePosition_coweightCocharacter_smul_iff hW]

/-- **Bounds for the inverse**: the relative position of `g⁻¹` is at most `-w₀ λ` exactly when that
of `g` is at most `λ`. -/
theorem hasRelativePositionLE_neg_longestElement_smul_inv_iff [P.flip.IsReduced] :
    HasRelativePositionLE O π b (-(longestElement P.flip b.flip • lam)) g⁻¹ ↔
      HasRelativePositionLE O π b lam g := by
  have : P.flip.flip.IsReduced := b.flip.flip.isReduced
  have h {lam : Y} {g : WithConv (H →ₐ[R] K)} (h : HasRelativePositionLE O π b lam g) :
      HasRelativePositionLE O π b (-(longestElement P.flip b.flip • lam)) g⁻¹ := by
    obtain ⟨μ, hμ, hle, hg⟩ := h
    refine ⟨_, neg_smul_mem_dominantChamber_longestElement hμ, ?_,
      (hasRelativePosition_neg_longestElement_smul_inv_iff hW μ).mpr hg⟩
    rw [rootLE_iff_sub_mem_posRootCone] at hle ⊢
    simpa only [smul_sub, neg_sub, neg_sub_neg] using neg_smul_mem_posRootCone_longestElement hle
  refine ⟨fun hg ↦ ?_, h⟩
  simpa only [smul_neg, neg_neg, smul_smul_longestElement, inv_inv] using h hg

end WeylGroup

end BialgHom
