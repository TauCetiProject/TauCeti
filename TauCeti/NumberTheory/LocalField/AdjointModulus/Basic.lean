/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Character
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Topology.Instances.NNReal

/-!
# The adjoint modulus of an affine group over a local field

Let `E` be a nonarchimedean local field with normalized absolute value `|·|_E`, let `k` be a
commutative ring with a homomorphism to `E`, and let `G = Spec H` be an affine group over `k`. A
point `g ∈ G(E)` acts by `Ad(g)` on the Lie algebra of `G` with values in `E`. The **adjoint
modulus** of `G` is the homomorphism

`g ↦ |det Ad(g)|_E`

from `G(E)` to the nonnegative reals. When `G` is smooth it is the modular character of the locally
compact group `G(E)`; this is
`TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`, in
`TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter`. This file has the algebraic
properties, which need no smoothness. The case `k = E` is that of a group over the local field; the
case of a number field `k` with completion `E` is that of a local component of the adelic modulus
`TauCeti.AdelicPoints.adjointModulus`.

The adjoint modulus is continuous, so it is trivial on compact subgroups. When the cotangent space
of `G` at the identity is finite free, `det Ad` is a character of `G` defined over `k`, the adjoint
determinant (`Derivation.adjointDeterminant`). So if this space is free, as it is when `k` is a
field, and `G` has no nontrivial characters over `k`, then the adjoint modulus is identically `1`.

## Main definitions

* `TauCeti.LocalIntegration.adjointModulus k H E`: the adjoint modulus `g ↦ |det Ad(g)|_E`.

## Main results

* `TauCeti.LocalIntegration.adjointModulus_eq_zpow`: it is `q ^ (-v(det Ad(g)))`, for `q` the order
  of the residue field.
* `TauCeti.LocalIntegration.adjointModulus_baseChangePointsMulEquiv`: it does not change under base
  change of `G` to `E`.
* `TauCeti.LocalIntegration.adjointModulus_mapDomain`: compatibility with homomorphisms whose
  differential is bijective.
* `TauCeti.LocalIntegration.continuous_adjointModulus`,
  `TauCeti.LocalIntegration.adjointModulus_eq_one_of_mem_of_isCompact`: it is continuous, and
  trivial on compact subgroups.
* `TauCeti.LocalIntegration.adjointModulus_eq_one_of_isCocomm`,
  `TauCeti.LocalIntegration.adjointModulus_eq_one_of_subsingleton_groupLike`: it is trivial for a
  commutative group, and for a group whose cotangent space at the identity is free and which has no
  nontrivial characters over `k`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5, p. 16.
-/

public section

open ValuativeRel
open scoped NNReal TensorProduct

namespace TauCeti.LocalIntegration

variable (k H E : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] [Field E] [Algebra k E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- The **adjoint modulus** `g ↦ |det Ad(g)|_E` of an affine group `Spec H` over `k`, on its points
with values in a nonarchimedean local field `E`: the normalized absolute value of the determinant of
the adjoint action on the `E`-valued Lie algebra. -/
noncomputable def adjointModulus : WithConv (H →ₐ[k] E) →* ℝ≥0 :=
  ((NNRat.castHom ℝ≥0 : ℚ≥0 →* ℝ≥0).comp (normalizedAbsoluteValue E : E →* ℚ≥0)).comp
    ((Units.coeHom E).comp (Derivation.adjointRepresentation k H E).detChar)

variable {k H E}

/-- The adjoint modulus as the normalized absolute value of the determinant character. -/
theorem adjointModulus_eq_normalizedAbsoluteValue_detChar (g : WithConv (H →ₐ[k] E)) :
    adjointModulus k H E g =
      (normalizedAbsoluteValue E ((Derivation.adjointRepresentation k H E).detChar g : E) : ℝ≥0) :=
  (rfl)

/-- The adjoint modulus is the normalized absolute value of the determinant of the adjoint
action. -/
theorem adjointModulus_apply (g : WithConv (H →ₐ[k] E)) :
    adjointModulus k H E g =
      (normalizedAbsoluteValue E (LinearMap.det (Derivation.adjointRepresentation k H E g)) :
        ℝ≥0) := by
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar, Representation.coe_detChar_apply]

/-- The adjoint modulus is an integral power of the order of the residue field. -/
theorem adjointModulus_eq_zpow (g : WithConv (H →ₐ[k] E)) :
    adjointModulus k H E g = (Nat.card 𝓀[E] : ℝ≥0) ^
      (-(normalizedValuation E ((Derivation.adjointRepresentation k H E).detChar g)).toAdd) := by
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar, normalizedAbsoluteValue_coe,
    NNRat.cast_zpow, NNRat.cast_natCast]

/-- The adjoint modulus takes positive values. -/
theorem adjointModulus_pos (g : WithConv (H →ₐ[k] E)) : 0 < adjointModulus k H E g :=
  pos_iff_ne_zero.2 ((Group.isUnit g).map (adjointModulus k H E)).ne_zero

variable (k H E) in
/-- **The adjoint modulus of a commutative group is trivial.** -/
@[simp]
theorem adjointModulus_eq_one_of_isCocomm [Coalgebra.IsCocomm k H] : adjointModulus k H E = 1 := by
  ext1 g
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar,
    Derivation.adjointRepresentation_eq_trivial_of_isCocomm, Representation.detChar_trivial]
  simp

/-- **The adjoint modulus is compatible with base change**: a point of `Spec H` with values in `E`
and the corresponding point of the base change of `Spec H` to `E` have the same modulus. -/
@[simp]
theorem adjointModulus_baseChangePointsMulEquiv (g : WithConv (H →ₐ[k] E)) :
    adjointModulus E (E ⊗[k] H) E (AlgHom.baseChangePointsMulEquiv g) = adjointModulus k H E g := by
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar,
    Derivation.detChar_adjointRepresentation_baseChangePointsMulEquiv,
    adjointModulus_eq_normalizedAbsoluteValue_detChar]

/-- **The adjoint modulus along a homomorphism with bijective differential**, such as an isomorphism
or an étale isogeny: a point and its image have the same modulus. -/
theorem adjointModulus_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra k H'] (f : H' →ₐc[k] H)
    (hf : Function.Bijective (derivationComp (B := E) f)) (g : WithConv (H →ₐ[k] E)) :
    adjointModulus k H' E (f.mapDomain g) = adjointModulus k H E g := by
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar,
    Derivation.detChar_adjointRepresentation_mapDomain f hf,
    adjointModulus_eq_normalizedAbsoluteValue_detChar]

/-- The adjoint modulus is the normalized absolute value of the value of the character `det Ad`,
which is defined over `k`. -/
theorem adjointModulus_eq_normalizedAbsoluteValue_adjointDeterminant
    [Module.Finite k (Bialgebra.CotangentSpace k H)] [Module.Free k (Bialgebra.CotangentSpace k H)]
    (g : WithConv (H →ₐ[k] E)) :
    adjointModulus k H E g =
      (normalizedAbsoluteValue E (g.ofConv (Derivation.adjointDeterminant k H : H)) : ℝ≥0) := by
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar,
    ← Derivation.characterValue_adjointDeterminant, GroupLike.val_characterValue]

section Free

variable [Module.Free k (Bialgebra.CotangentSpace k H)]

/-- When the cotangent space at the identity is free of infinite rank, the adjoint modulus is
trivial, by the convention that the determinant is then `1`. -/
theorem adjointModulus_eq_one_of_not_finite
    (h : ¬ Module.Finite k (Bialgebra.CotangentSpace k H)) : adjointModulus k H E = 1 := by
  ext1 g
  rw [adjointModulus_eq_normalizedAbsoluteValue_detChar,
    Derivation.detChar_adjointRepresentation_eq_one_of_not_finite h]
  simp

variable (k H E) in
/-- The adjoint modulus is trivial for a group whose cotangent space at the identity is free, as it
is when `k` is a field, and which has no nontrivial characters over `k`. -/
theorem adjointModulus_eq_one_of_subsingleton_groupLike [Subsingleton (GroupLike k H)] :
    adjointModulus k H E = 1 := by
  by_cases h : Module.Finite k (Bialgebra.CotangentSpace k H)
  · ext1 g
    rw [adjointModulus_eq_normalizedAbsoluteValue_adjointDeterminant,
      Subsingleton.elim (Derivation.adjointDeterminant k H) 1]
    simp
  · exact adjointModulus_eq_one_of_not_finite h

end Free

section Topology

open scoped PointTopology

/-- The adjoint modulus of a group over the local field itself is continuous. -/
private theorem continuous_adjointModulus_self (H' : Type*) [CommRing H'] [HopfAlgebra E H'] :
    Continuous (adjointModulus E H' E) := by
  by_cases h : Module.Finite E (Bialgebra.CotangentSpace E H')
  · refine NNReal.isEmbedding_coe.continuous_iff.2 ?_
    refine (continuous_normalizedAbsoluteValue.comp (PointTopology.continuous_eval_ofConv
      (Derivation.adjointDeterminant E H' : H'))).congr fun g ↦ ?_
    rw [Function.comp_apply, Function.comp_apply,
      adjointModulus_eq_normalizedAbsoluteValue_adjointDeterminant]
    exact (map_nnratCast NNReal.toRealHom _).symm
  · rw [adjointModulus_eq_one_of_not_finite h]
    exact continuous_const

variable (k H E) in
/-- The adjoint modulus is continuous for the topology of points. -/
@[fun_prop]
theorem continuous_adjointModulus : Continuous (adjointModulus k H E) := by
  -- After base change to `E` the cotangent space is free, and `det Ad` is a regular function.
  let e := PointTopology.baseChangePointsContinuousMulEquiv (k := k) (K := E) (A := H) (R := E)
  refine ((continuous_adjointModulus_self (E := E) (E ⊗[k] H)).comp
    (map_continuous e)).congr fun g ↦ ?_
  rw [Function.comp_apply, PointTopology.baseChangePointsContinuousMulEquiv_apply,
    adjointModulus_baseChangePointsMulEquiv]

/-- The adjoint modulus is trivial on every compact subgroup. -/
theorem adjointModulus_eq_one_of_mem_of_isCompact {U : Subgroup (WithConv (H →ₐ[k] E))}
    (hU : IsCompact (U : Set (WithConv (H →ₐ[k] E)))) {g : WithConv (H →ₐ[k] E)} (hg : g ∈ U) :
    adjointModulus k H E g = 1 :=
  (adjointModulus k H E).eq_one_of_mem_of_isCompact (continuous_adjointModulus k H E) hU hg

end Topology

end TauCeti.LocalIntegration
