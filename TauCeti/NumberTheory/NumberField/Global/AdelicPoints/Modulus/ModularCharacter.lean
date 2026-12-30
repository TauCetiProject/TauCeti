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
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.Reductive.AdjointDeterminant
import TauCeti.Algebra.AlgebraicGroup.Reductive.Unimodular
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.MeasureTheory.Group.ModularCharacter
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
* `TauCeti.AdelicPoints.adjointModulus_eq_one_of_reductive`: the modulus of a connected reductive
  group is trivial.
* `TauCeti.AdelicPoints.modularCharacter_infinitePoints_eq_one`,
  `TauCeti.AdelicPoints.modularCharacter_finiteAdelicPoints_eq_one`,
  `TauCeti.AdelicPoints.modularCharacter_adelicPoints_eq_one`: for `G` connected reductive these
  groups are unimodular.

## References

* J. Oesterlé, *Nombres de Tamagawa et groupes unipotents en caractéristique `p`*, Invent. Math. 78
  (1984), 13–88, Chapter I, Proposition 5.3 and Corollary 5.4, p. 23.
-/

public section

open IsDedekindDomain MeasureTheory NumberField TauCeti.GlobalNumberFields
open MeasureTheory.Measure (modularCharacter)
open scoped NNReal NumberField.InfinitePlace.Completion TauCeti.PointTopology TensorProduct

universe u

namespace TauCeti.AdelicPoints

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H]

omit [NumberField K] in
/-- **The modular character of the points at an infinite place** `w` is the normalized absolute
value of the determinant of the adjoint action: `Δ(g) = |det Ad(g)|_w`. -/
theorem coe_modularCharacter_infiniteLocalPoints (w : InfinitePlace K)
    (g : InfiniteLocalPoints K H w) :
    (modularCharacter g : ℝ) = InfinitePlace.completionNormalizedAbsValue w
      (LinearMap.det (Derivation.adjointRepresentation K H w.Completion g)) := by
  rw [PointTopology.coe_modularCharacter_eq_norm_det_adjointRepresentation_pow,
    InfinitePlace.Completion.finrank_real, InfinitePlace.completionNormalizedAbsValue_apply]

/-- **The modular character of the points at a finite place** `v` is the normalized absolute value
of the determinant of the adjoint action: `Δ(g) = ‖det Ad(g)‖_v`. -/
theorem modularCharacter_localPoints (v : HeightOneSpectrum (𝓞 K))
    (g : LocalPoints (𝓞 K) K H v) :
    modularCharacter g =
      ‖LinearMap.det (Derivation.adjointRepresentation K H (v.adicCompletion K) g)‖₊ := by
  -- `H` is smooth over `K` by Cartier's theorem.
  have : Algebra.Smooth K H :=
    (smoothCommHopfAlgProperty_iff _).1 (smoothCommHopfAlgProperty_of_charZero K (.of K H))
  rw [LocalIntegration.modularCharacter_eq_adjointModulus, LocalIntegration.adjointModulus_apply,
    v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm]

/-- **The modular character of the infinite points** is the product of those of the groups
`G(K_w)`. -/
theorem modularCharacter_infinitePoints (x : InfinitePoints K H) :
    modularCharacter x = ∏ w, modularCharacter (infiniteLocalProjection K H w x) := by
  rw [← (infinitePointsContinuousMulEquiv K H).modularCharacter_apply, Measure.modularCharacter_pi]
  simp_rw [infinitePointsContinuousMulEquiv_apply]

/-- **The modular character of the finite adelic points** is the finitary product of those of the
groups `G(K_v)`. -/
theorem modularCharacter_finiteAdelicPoints (x : FiniteAdelicPoints (𝓞 K) K H) :
    modularCharacter x = ∏ᶠ v, modularCharacter (finiteLocalProjection (𝓞 K) K H v x) := by
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := 𝓞 K) (K := K) (H := H) ∅
  let e := M.restrictedProductContinuousMulEquiv Set.finite_empty
  have := M.fact_isOpen_level
  have := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  rw [← e.modularCharacter_apply, RestrictedProduct.modularCharacter_eq_finprod]
  simp [e]

/-- The modular character of the adelic points is the product of those of the infinite and of the
finite adelic points. -/
theorem modularCharacter_eq_mul (x : AdelicPoints (𝓞 K) K H) :
    modularCharacter x = modularCharacter (infiniteProjection (𝓞 K) K H x) *
      modularCharacter (finiteProjection (𝓞 K) K H x) := by
  rw [← (prodContinuousMulEquiv (𝓞 K) K H).modularCharacter_apply]
  simp

/-- **The modular character of an adelic group is its modulus**: `Δ(x) = ‖det Ad(x)‖`. -/
theorem modularCharacter_eq_adjointModulus (x : AdelicPoints (𝓞 K) K H) :
    modularCharacter x = (adjointModulus K H x : ℝ≥0) := by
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

/-! ### Reductive groups -/

section Reductive

variable (hH : reductiveCommHopfAlgProperty K (.of K H))
include hH

/-- **The modulus of a connected reductive group is trivial.** -/
theorem adjointModulus_eq_one_of_reductive : adjointModulus K H = 1 := by
  ext1 x
  have h : (Derivation.adjointRepresentation K H (AdeleRing (𝓞 K) K)).detChar x = 1 :=
    Units.ext <| (Representation.coe_detChar_apply _ _).trans <|
      hH.det_adjointRepresentation_eq_one x
  rw [adjointModulus_eq_ideleNorm_detChar, h, map_one, one_apply]

/-- **The group `G(K_∞)` is unimodular** for `G` connected reductive over a number field `K`. -/
theorem modularCharacter_infinitePoints_eq_one :
    (modularCharacter : InfinitePoints K H →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_infinitePoints]
  exact Finset.prod_eq_one fun w _ ↦
    DFunLike.congr_fun hH.modularCharacter_eq_one_of_normedAlgebra_real _

/-- **The group `G(𝔸_{K,f})` is unimodular** for `G` connected reductive over a number field
`K`. -/
theorem modularCharacter_finiteAdelicPoints_eq_one :
    (modularCharacter : FiniteAdelicPoints (𝓞 K) K H →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_finiteAdelicPoints]
  exact finprod_eq_one_of_forall_eq_one fun v ↦
    DFunLike.congr_fun hH.modularCharacter_eq_one _

/-- **The group `G(𝔸_K)` is unimodular** for `G` connected reductive over a number field `K`. -/
theorem modularCharacter_adelicPoints_eq_one :
    (modularCharacter : AdelicPoints (𝓞 K) K H →* ℝ≥0) = 1 := by
  ext1 x
  rw [modularCharacter_eq_adjointModulus, adjointModulus_eq_one_of_reductive hH]
  simp

end Reductive

end TauCeti.AdelicPoints
