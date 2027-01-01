/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Character
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.AdjointDeterminant

/-!
# The modulus character of an adelic group

Let `K` be a number field and `P = Spec H` an affine group over `K`. An adelic point
`x ∈ P(𝔸_K)` acts by `Ad(x)` on the Lie algebra of `P` with values in `𝔸_K`. The **modulus** of
`P` is the homomorphism

`δ_P(x) = ‖det Ad(x)‖`

to the positive reals, where `‖·‖` is the idele norm. The modulus that enters normalized parabolic
induction and the constant terms of automorphic forms is `‖det(Ad(x) | Lie N_P)‖`, for a parabolic
subgroup `P` of a reductive group with unipotent radical `N_P`. It agrees with `δ_P` by
`TauCeti.HopfIdeal.adjointModulus_unipotentRadicalDefiningIdeal_eq_adjointModulus`, in
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.Normal`.

When the cotangent space of `P` at the identity is finite-dimensional, `det Ad` is a rational
character of `P`, the adjoint determinant (`Derivation.adjointDeterminant`). So the modulus is
continuous, and it is trivial on the norm-one subgroup `P(𝔸_K)^1`; in particular it is trivial on
the rational points, by the product formula, and on every compact subgroup. Its logarithm is the
pairing of the Harish-Chandra map with `det Ad`. It is identically `1` for a commutative group, for
a connected reductive group and for a group without rational characters, such as a unipotent group.

If `P` is of finite type, then `P(𝔸_K)` is locally compact and the modulus is its modular character.
This is `TauCeti.AdelicPoints.modularCharacter_eq_adjointModulus`, in
`TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter`.

## Main definitions

* `TauCeti.AdelicPoints.adjointModulus K H`: the modulus `x ↦ ‖det Ad(x)‖`.

## Main results

* `TauCeti.AdelicPoints.adjointModulus_apply`: it is the idele norm of the value of the adjoint
  determinant.
* `TauCeti.AdelicPoints.adjointModulus_diagonal`: it is trivial on rational points.
* `TauCeti.AdelicPoints.log_adjointModulus`: the relation with the Harish-Chandra map.
* `TauCeti.AdelicPoints.adjointModulus_mapDomain`: compatibility with homomorphisms whose
  differential is bijective.
* `TauCeti.AdelicPoints.adjointModulus_eq_one_of_isCocomm`,
  `TauCeti.AdelicPoints.adjointModulus_eq_one_of_reductive`,
  `TauCeti.AdelicPoints.adjointModulus_eq_one_of_subsingleton_groupLike`,
  `TauCeti.AdelicPoints.adjointModulus_eq_one_of_unipotent`: it is trivial for a commutative group,
  for a connected reductive group, for a group without rational characters and for a unipotent
  group.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §5, p. 25.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NNReal

universe u

namespace TauCeti.AdelicPoints

variable (K H : Type*) [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]

/-- The **modulus** of an affine group `P = Spec H` over a number field `K`: the homomorphism
`x ↦ ‖det Ad(x)‖` from the adelic points to the positive reals, for the adjoint action on the Lie
algebra with values in the adele ring and the idele norm. -/
noncomputable def adjointModulus : AdelicPoints (𝓞 K) K H →* ℝ≥0ˣ :=
  ideleNorm.comp (Derivation.adjointRepresentation K H (AdeleRing (𝓞 K) K)).detChar

/-- The modulus is the idele norm of the determinant of the adjoint action. -/
theorem adjointModulus_eq_ideleNorm_detChar (x : AdelicPoints (𝓞 K) K H) :
    adjointModulus K H x =
      ideleNorm ((Derivation.adjointRepresentation K H (AdeleRing (𝓞 K) K)).detChar x) :=
  (rfl)

/-- **The modulus of a commutative group is trivial.** -/
@[simp]
theorem adjointModulus_eq_one_of_isCocomm [Coalgebra.IsCocomm K H] : adjointModulus K H = 1 := by
  rw [adjointModulus, Derivation.adjointRepresentation_eq_trivial_of_isCocomm,
    Representation.detChar_trivial, MonoidHom.comp_one]

/-- **The modulus of a connected reductive group is trivial.** -/
theorem adjointModulus_eq_one_of_reductive {K H : Type u} [Field K] [NumberField K] [CommRing H]
    [HopfAlgebra K H] [Algebra.FiniteType K H] (hH : reductiveCommHopfAlgProperty K (.of K H)) :
    adjointModulus K H = 1 := by
  ext1 x
  have h : (Derivation.adjointRepresentation K H (AdeleRing (𝓞 K) K)).detChar x = 1 :=
    Units.ext <| (Representation.coe_detChar_apply _ _).trans <|
      hH.det_adjointRepresentation_eq_one x
  rw [adjointModulus_eq_ideleNorm_detChar, h, map_one, one_apply]

variable {K H}

/-- **The modulus along a homomorphism with bijective differential**, such as an isomorphism or an
isogeny: a point and its image have the same modulus. -/
theorem adjointModulus_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra K H'] (f : H' →ₐc[K] H)
    (hf : Function.Bijective (derivationComp (B := AdeleRing (𝓞 K) K) f))
    (x : AdelicPoints (𝓞 K) K H) :
    adjointModulus K H' (f.mapDomain x) = adjointModulus K H x := by
  rw [adjointModulus_eq_ideleNorm_detChar, adjointModulus_eq_ideleNorm_detChar,
    Derivation.detChar_adjointRepresentation_mapDomain f hf]

/-- The modulus is the idele norm of the value of the rational character `det Ad`. -/
theorem adjointModulus_apply [Module.Finite K (Bialgebra.CotangentSpace K H)]
    (x : AdelicPoints (𝓞 K) K H) :
    adjointModulus K H x =
      ideleNorm ((Derivation.adjointDeterminant K H).characterValue (AdeleRing (𝓞 K) K) x) := by
  rw [adjointModulus_eq_ideleNorm_detChar, Derivation.characterValue_adjointDeterminant]

/-- When the cotangent space at the identity is infinite-dimensional, the modulus is trivial, by the
convention that the determinant is then `1`. -/
theorem adjointModulus_eq_one_of_not_finite
    (h : ¬ Module.Finite K (Bialgebra.CotangentSpace K H)) : adjointModulus K H = 1 := by
  rw [adjointModulus, Derivation.detChar_adjointRepresentation_eq_one_of_not_finite h,
    MonoidHom.comp_one]

variable (K H) in
/-- The modulus is continuous. -/
@[fun_prop]
theorem continuous_adjointModulus : Continuous (adjointModulus K H) := by
  by_cases h : Module.Finite K (Bialgebra.CotangentSpace K H)
  · exact (continuous_ideleNorm.comp (GroupLike.continuous_characterValue _)).congr fun x ↦
      (adjointModulus_apply x).symm
  · rw [adjointModulus_eq_one_of_not_finite h]
    exact continuous_const

/-- **The modulus is trivial on the norm-one subgroup** `P(𝔸_K)^1`. -/
theorem adjointModulus_eq_one_of_mem_normOne {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ normOne K H) : adjointModulus K H x = 1 := by
  by_cases h : Module.Finite K (Bialgebra.CotangentSpace K H)
  · rw [adjointModulus_apply, mem_normOne_iff.1 hx]
  · rw [adjointModulus_eq_one_of_not_finite h, one_apply]

variable (K H) in
/-- The modulus of a group without nontrivial rational characters is trivial. -/
theorem adjointModulus_eq_one_of_subsingleton_groupLike [Subsingleton (GroupLike K H)] :
    adjointModulus K H = 1 := by
  ext1 x
  exact adjointModulus_eq_one_of_mem_normOne (normOne_eq_top K H ▸ Subgroup.mem_top x)

/-- **The modulus of a unipotent group is trivial**, since the group has no nontrivial rational
characters. -/
theorem adjointModulus_eq_one_of_unipotent {K : Type u} [Field K] [NumberField K] {H : Type*}
    [CommRing H] [HopfAlgebra K H] (hH : unipotentCommHopfAlgProperty K (.of K H)) :
    adjointModulus K H = 1 := by
  have : Subsingleton (GroupLike K H) := ⟨fun x y ↦ GroupLike.ext <|
    (hH.eq_one_of_isGroupLikeElem x.isGroupLikeElem_val).trans
      (hH.eq_one_of_isGroupLikeElem y.isGroupLikeElem_val).symm⟩
  exact adjointModulus_eq_one_of_subsingleton_groupLike K H

/-- **The modulus is trivial on rational points**, by the product formula. -/
@[simp]
theorem adjointModulus_diagonal (g : WithConv (H →ₐ[K] K)) :
    adjointModulus K H (diagonal (𝓞 K) K H g) = 1 :=
  adjointModulus_eq_one_of_mem_normOne (diagonal_mem_normOne g)

/-- The modulus is trivial on every compact subgroup. -/
theorem adjointModulus_eq_one_of_isCompact {U : Subgroup (AdelicPoints (𝓞 K) K H)}
    (hU : IsCompact (U : Set (AdelicPoints (𝓞 K) K H))) {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ U) : adjointModulus K H x = 1 :=
  adjointModulus_eq_one_of_mem_normOne (le_normOne_of_isCompact hU hx)

/-- **The logarithm of the modulus** is the pairing `⟨H_P(x), det Ad⟩` of the Harish-Chandra map
with the adjoint determinant. -/
theorem log_adjointModulus [Module.Finite K (Bialgebra.CotangentSpace K H)]
    (x : AdelicPoints (𝓞 K) K H) :
    Real.log (adjointModulus K H x : ℝ≥0) =
      (harishChandra K H x).toAdd (Derivation.adjointDeterminant K H) := by
  rw [harishChandra_apply, adjointModulus_apply]

end TauCeti.AdelicPoints
