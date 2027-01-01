/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.Reductive.Unimodular
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.MeasureTheory.Group.ModularCharacter.Normal
import TauCeti.MeasureTheory.Group.ModularCharacter.Prod
import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic
import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.NormedAlgebra
import TauCeti.RingTheory.DedekindDomain.Countable
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.ModularCharacter

/-!
# The modular character of an adelic group

Let `K` be a number field and `G = Spec H` an affine group of finite type over `K`. The groups of
points `G(K_w)`, `G(K_v)`, `G(K_∞)`, `G(𝔸_{K,f})` and `G(𝔸_K)` are locally compact, and this file
computes their modular characters. The normalization is that of
`MeasureTheory.Measure.modularCharacter`: the image of a left Haar measure `μ` under right
translation by `x` is `Δ(x) • μ`.

The product formula for `G(𝔸_{K,f})`, and its unimodularity for `G` reductive, are proved more
generally when `K` is the fraction field of a Dedekind domain `R` with countably many primes and
finite residue fields, in any characteristic. The formula for `G(K_v)` is proved for `G` smooth over
the fraction field `K` of a Dedekind domain with finite quotients, also in any characteristic.

Since `K` has characteristic zero, `G` is smooth, so the modular character of `G` over a completion
of `K` is the normalized absolute value of `det Ad`. The group `G(K_∞)` is the product of the groups
`G(K_w)` over the infinite places, and `G(𝔸_{K,f})` is the restricted product of the groups `G(K_v)`
over the finite places with respect to an integral model of `G`. So the modular character of
`G(𝔸_K)` is the modulus

`Δ(x) = ‖det Ad(x)‖`,

for the idele norm `‖·‖` (`TauCeti.AdelicPoints.modularCharacter_eq_adjointModulus`). The modulus
was defined algebraically in `TauCeti.AdelicPoints.adjointModulus`. For example `G(𝔸_K)` is
unimodular if `G` has no nontrivial rational characters, by
`TauCeti.AdelicPoints.adjointModulus_eq_one_of_subsingleton_groupLike`.

If `G` is connected reductive then `det Ad = 1`, so the groups `G(K_∞)`, `G(𝔸_{K,f})` and `G(𝔸_K)`
are unimodular. By `MeasureTheory.Measure.modularCharacter_eq_one_iff_isMulRightInvariant` a left
Haar measure on any of them is right invariant.

## Main results

* `TauCeti.AdelicPoints.coe_modularCharacter_infiniteLocalPoints`,
  `TauCeti.AdelicPoints.modularCharacter_localPoints`: the modular characters of the local groups.
* `TauCeti.AdelicPoints.modularCharacter_infinitePoints`,
  `TauCeti.AdelicPoints.modularCharacter_finiteAdelicPoints`: those of `G(K_∞)` and `G(𝔸_{K,f})`
  are products of the local ones.
* `TauCeti.AdelicPoints.modularCharacter_eq_adjointModulus`: the modular character of `G(𝔸_K)` is
  the modulus of `G`.
* `TauCeti.AdelicPoints.modularCharacter_diagonal_eq_one`,
  `TauCeti.AdelicPoints.modularCharacter_normOne_eq_one`: it is trivial on `G(K)`, and
  `G(𝔸_K)^1` is unimodular.
* `MeasureTheory.Measure.isMulRightInvariant_adelicPointsNormOne`,
  `MeasureTheory.Measure.isMulLeftInvariant_adelicPointsNormOne`: left Haar measures on
  `G(𝔸_K)^1` are right invariant, and right Haar measures are left invariant.
* `TauCeti.AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_adjointModulus`: for a closed
  subgroup `M` of `G`, the modular character of `M(𝔸_K) ⊆ G(𝔸_K)` is the modulus of `M`.
* `TauCeti.AdelicPoints.modularCharacter_infinitePoints_eq_one`,
  `TauCeti.AdelicPoints.modularCharacter_finiteAdelicPoints_eq_one`,
  `TauCeti.AdelicPoints.modularCharacter_adelicPoints_eq_one`: for `G` connected reductive these
  groups are unimodular.
* `TauCeti.AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive`,
  `TauCeti.AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent`: the group
  `M(𝔸_K) ⊆ G(𝔸_K)` is unimodular for a closed subgroup `M` that is connected reductive or
  unipotent.

## References

* J. Oesterlé, *Nombres de Tamagawa et groupes unipotents en caractéristique `p`*, Invent. Math. 78
  (1984), 13–88, Chapter I, Proposition 5.3 and Corollary 5.4, p. 23.
-/

public section

open IsDedekindDomain MeasureTheory NumberField TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open MeasureTheory.Measure (modularCharacter)
open scoped NNReal NumberField.InfinitePlace.Completion TauCeti.PointTopology TensorProduct

universe u

namespace TauCeti.AdelicPoints

variable {K H : Type u} [Field K] [CommRing H] [HopfAlgebra K H]

/-- **The modular character of the points at an infinite place** `w` is the normalized absolute
value of the determinant of the adjoint action: `Δ(g) = |det Ad(g)|_w`. -/
theorem coe_modularCharacter_infiniteLocalPoints [Algebra.FiniteType K H] (w : InfinitePlace K)
    (g : InfiniteLocalPoints K H w) :
    (modularCharacter g : ℝ) = InfinitePlace.completionNormalizedAbsValue w
      (LinearMap.det (Derivation.adjointRepresentation K H w.Completion g)) := by
  rw [PointTopology.coe_modularCharacter_eq_norm_det_adjointRepresentation_pow,
    InfinitePlace.Completion.finrank_real, InfinitePlace.completionNormalizedAbsValue_apply]

section DedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- **The modular character of the points at a finite place** `v` of a smooth affine group is the
normalized absolute value of the determinant of the adjoint action: `Δ(g) = ‖det Ad(g)‖_v`. Here `K`
is the fraction field, of any characteristic, of a Dedekind domain `R` with finite quotients, and
`v` is a height-one prime of `R`. -/
theorem modularCharacter_localPoints [Algebra.Smooth K H] [Ring.HasFiniteQuotients R]
    (v : HeightOneSpectrum R) (g : LocalPoints R K H v) :
    modularCharacter g =
      ‖LinearMap.det (Derivation.adjointRepresentation K H (v.adicCompletion K) g)‖₊ := by
  rw [LocalIntegration.modularCharacter_eq_adjointModulus, LocalIntegration.adjointModulus_apply,
    v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm]

variable [Algebra.FiniteType K H]

/-- **The modular character of the finite adelic points** is the finitary product of those of the
groups `G(K_v)`, over the fraction field `K` of a Dedekind domain `R` with countably many primes and
finite residue fields. The field `K` may have positive characteristic. -/
theorem modularCharacter_finiteAdelicPoints [Countable (HeightOneSpectrum R)]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] (x : FiniteAdelicPoints R K H) :
    modularCharacter x = ∏ᶠ v, modularCharacter (finiteLocalProjection R K H v x) := by
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  let e := M.restrictedProductContinuousMulEquiv Set.finite_empty
  have := M.fact_isOpen_level
  have := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  rw [← e.modularCharacter_apply, RestrictedProduct.modularCharacter_eq_finprod]
  simp [e]

end DedekindDomain

variable [Algebra.FiniteType K H] [NumberField K]

/-- **The modular character of the infinite points** is the product of those of the groups
`G(K_w)`. -/
theorem modularCharacter_infinitePoints (x : InfinitePoints K H) :
    modularCharacter x = ∏ w, modularCharacter (infiniteLocalProjection K H w x) := by
  rw [← (infinitePointsContinuousMulEquiv K H).modularCharacter_apply, modularCharacter_pi]
  simp_rw [infinitePointsContinuousMulEquiv_apply]

/-- The modular character of the adelic points is the product of those of the infinite and of the
finite adelic points. -/
theorem modularCharacter_eq_mul {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (x : AdelicPoints R K H) :
    modularCharacter x = modularCharacter (infiniteProjection R K H x) *
      modularCharacter (finiteProjection R K H x) := by
  rw [← (prodContinuousMulEquiv R K H).modularCharacter_apply]
  simp

/-- **The modular character of an adelic group is its modulus**: `Δ(x) = ‖det Ad(x)‖`. -/
theorem modularCharacter_eq_adjointModulus (x : AdelicPoints (𝓞 K) K H) :
    modularCharacter x = (adjointModulus K H x : ℝ≥0) := by
  -- `H` is smooth over `K` by Cartier's theorem.
  have := HopfAlgebra.smooth_of_charZero K H
  -- `det Ad` is the value of the rational character `χ = det Ad`, so it is computed coordinatewise.
  let χ : H := Derivation.adjointDeterminant K H
  have hχ {B : Type u} [CommRing B] [Algebra K B] (g : WithConv (H →ₐ[K] B)) :
      LinearMap.det (Derivation.adjointRepresentation K H B g) = g χ := by
    rw [← Representation.coe_detChar_apply, ← Derivation.characterValue_adjointDeterminant,
      GroupLike.val_characterValue]
  apply NNReal.coe_injective
  rw [modularCharacter_eq_mul, modularCharacter_infinitePoints, modularCharacter_finiteAdelicPoints,
    adjointModulus_eq_ideleNorm_detChar, coe_ideleNorm, NNReal.coe_mul, NNReal.coe_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [coe_modularCharacter_infiniteLocalPoints, hχ, InfinitePlace.coe_ideleInfiniteCoord,
      Representation.coe_detChar_apply, hχ]
    simp
  · simp_rw [modularCharacter_localPoints, hχ, HeightOneSpectrum.coe_ideleFiniteCoord,
      Representation.coe_detChar_apply, hχ]
    refine (NNReal.toRealHom.toMonoidHom.map_finprod_of_injective NNReal.coe_injective _).trans
      (finprod_congr fun v ↦ ?_)
    simp

/-! ### Rational points and the norm-one subgroup -/

/-- The modular character of `G(𝔸_K)` is trivial at rational points, by the product formula. -/
@[simp]
theorem modularCharacter_diagonal_eq_one (γ : WithConv (H →ₐ[K] K)) :
    modularCharacter (diagonal (𝓞 K) K H γ) = 1 := by
  simp [modularCharacter_eq_adjointModulus]

/-- The modular character of `G(𝔸_K)` is trivial on `G(K)`. -/
theorem range_diagonal_le_ker_modularCharacter :
    (diagonal (𝓞 K) K H).range ≤ (modularCharacter (G := AdelicPoints (𝓞 K) K H)).ker := by
  rintro _ ⟨γ, rfl⟩
  exact MonoidHom.mem_ker.2 (modularCharacter_diagonal_eq_one γ)

/-- **The norm-one group `G(𝔸_K)^1` is unimodular**, for every affine group `G` of finite type over
a number field `K`. -/
@[simp]
theorem modularCharacter_normOne_eq_one (x : normOne K H) : modularCharacter x = 1 := by
  rw [← Subgroup.modularCharacter_coe_of_normal, modularCharacter_eq_adjointModulus,
    adjointModulus_eq_one_of_mem_normOne x.property, Units.val_one]

/-- The modular character of `G(𝔸_K)^1` is trivial on `G(K)`. -/
theorem rationalSubgroupOfNormOne_le_ker_modularCharacter :
    rationalSubgroupOfNormOne K H ≤ (modularCharacter (G := normOne K H)).ker :=
  fun γ _ ↦ MonoidHom.mem_ker.2 (modularCharacter_normOne_eq_one γ)

/-- Every Haar measure on `G(𝔸_K)^1` is right invariant, for every affine group `G` of finite type
over a number field `K`. -/
instance _root_.MeasureTheory.Measure.isMulRightInvariant_adelicPointsNormOne
    [MeasurableSpace (normOne K H)] [BorelSpace (normOne K H)] (μ : Measure (normOne K H))
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_modularCharacter_eq_one μ modularCharacter_normOne_eq_one

/-- Every right invariant measure on `G(𝔸_K)^1` that is finite on compact sets is left invariant,
for every affine group `G` of finite type over a number field `K`. -/
instance _root_.MeasureTheory.Measure.isMulLeftInvariant_adelicPointsNormOne
    [MeasurableSpace (normOne K H)] [BorelSpace (normOne K H)] (μ : Measure (normOne K H))
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] : μ.IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_of_modularCharacter_eq_one μ modularCharacter_normOne_eq_one

/-! ### Reductive groups -/

section Reductive

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (hH : reductiveCommHopfAlgProperty K (.of K H))
include hH

/-- **The group `G(K_∞)` is unimodular** for `G` connected reductive over a number field `K`. -/
theorem modularCharacter_infinitePoints_eq_one :
    (modularCharacter : InfinitePoints K H →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_infinitePoints]
  exact Finset.prod_eq_one fun w _ ↦
    DFunLike.congr_fun hH.modularCharacter_eq_one_of_normedAlgebra_real _

omit [NumberField K] in
/-- **The group `G(𝔸_{K,f})` is unimodular** for `G` connected reductive over the fraction field `K`
of a Dedekind domain `R` with countably many primes and finite residue fields, for instance over a
number field. The field `K` may have positive characteristic. -/
theorem modularCharacter_finiteAdelicPoints_eq_one [Countable (HeightOneSpectrum R)]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    (modularCharacter : FiniteAdelicPoints R K H →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_finiteAdelicPoints]
  exact finprod_eq_one_of_forall_eq_one fun v ↦
    DFunLike.congr_fun hH.modularCharacter_eq_one _

/-- **The group `G(𝔸_K)` is unimodular** for `G` connected reductive over a number field `K`. The
ring `R` is `𝓞 K` for the adeles of `K`. -/
theorem modularCharacter_adelicPoints_eq_one
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    (modularCharacter : AdelicPoints R K H →* ℝ≥0) = 1 := by
  have : Countable R := (IsFractionRing.injective R K).countable
  ext1 x
  rw [modularCharacter_eq_mul, modularCharacter_infinitePoints_eq_one hH,
    modularCharacter_finiteAdelicPoints_eq_one hH]
  simp

end Reductive

/-! ### Closed subgroups -/

section ClosedSubgroup

variable {P : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K P] {J : HopfIdeal K P}

/-- The modular character of the adelic points of a closed subgroup `M` of an affine group of finite
type is the modulus `x ↦ ‖det Ad(x)‖` of the affine group `M`. -/
theorem modularCharacter_quotientPointsSubgroup_eq_adjointModulus
    (x : quotientPointsSubgroup P J (.of K (AdeleRing (𝓞 K) K))) :
    modularCharacter x = (adjointModulus K (CommHopfAlgCat.quotient P J)
      ((PointTopology.quotientPointsSubgroupContinuousMulEquiv (AdeleRing (𝓞 K) K) P J).symm x) :
        ℝ≥0) := by
  rw [← modularCharacter_eq_adjointModulus, ContinuousMulEquiv.modularCharacter_apply]

/-- The adelic points of a connected reductive closed subgroup form a unimodular group. The ring `R`
is `𝓞 K` for the adeles of `K`. -/
theorem modularCharacter_quotientPointsSubgroup_eq_one_of_reductive {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (hJ : reductiveCommHopfAlgProperty K (.of K (P ⧸ J.toIdeal))) :
    (modularCharacter : quotientPointsSubgroup P J (.of K (AdeleRing R K)) →* ℝ≥0) = 1 := by
  ext1 x
  rw [← (PointTopology.quotientPointsSubgroupContinuousMulEquiv
    (AdeleRing R K) P J).symm.modularCharacter_apply]
  exact DFunLike.congr_fun (modularCharacter_adelicPoints_eq_one hJ) _

/-- The adelic points of a unipotent closed subgroup form a unimodular group. -/
theorem modularCharacter_quotientPointsSubgroup_eq_one_of_unipotent
    (hJ : unipotentCommHopfAlgProperty K (CommHopfAlgCat.quotient P J)) :
    (modularCharacter : quotientPointsSubgroup P J (.of K (AdeleRing (𝓞 K) K)) →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_quotientPointsSubgroup_eq_adjointModulus,
    adjointModulus_eq_one_of_unipotent hJ, one_apply, one_apply, Units.val_one]

end ClosedSubgroup

end TauCeti.AdelicPoints
