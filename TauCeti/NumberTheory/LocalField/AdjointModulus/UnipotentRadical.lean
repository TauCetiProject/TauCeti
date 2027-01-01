/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
public import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadicalModulus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.Reductive.AdjointDeterminant
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.NumberTheory.LocalField.AdjointModulus.Reductive
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# The modular character is the modulus character of the unipotent radical

Let `B` be a closed subgroup of an affine group `G` of finite type over a nonarchimedean local field
`F`, for instance a parabolic subgroup of a reductive group, and let `R_u(B)` be its unipotent
radical over `F`. This file proves, in the cases below, that the modular character of the locally
compact group `B(F)` is the factor by which conjugation scales Haar measure on `R_u(B)(F)`:

`Δ_{B(F)}(b) = δ_B(b) = |det (Ad b | Lie R_u(B))|`.

Here `MeasureTheory.Measure.modularCharacter` is normalized by right translations: for a left Haar
measure `μ` of a group, right translation by `g` multiplies `μ` by the modular character at `g`.
With coefficients in a division semiring, `δ_B` is the character
`TauCeti.HopfIdeal.unipotentRadicalModulusChar` for the order `q` of the residue field.

The cases are the following.

* `F` has characteristic zero, and `B` is any closed subgroup.
* `F` has any characteristic, and `B ⧸ R_u(B)` is reductive. This holds if `R_u(B)` has a reductive
  complement `L`, that is, if `B = L ⋉ R_u(B)` with a Levi subgroup `L` over `F`.
* `F` has any characteristic, and `B = P(λ)` for a cocharacter `λ` of a smooth group with reductive
  centralizer `Z(λ)`.

In characteristic `p > 0` the equality fails for some closed subgroups that are not smooth. Let `B`
be the subgroup of `GL₂` of matrices whose lower left entry `c` satisfies `c ^ p = 0`. Then `B(F)`
is the group of upper triangular matrices, which is not unimodular, but `R_u(B)` is trivial: the
upper unitriangular matrices are not normal in `B`.

## Main results

* `TauCeti.HopfIdeal.modularCharacter_eq_conjModulus_of_charZero`: the case of characteristic zero.
* `TauCeti.HopfIdeal.modularCharacter_eq_conjModulus_of_coinvariants`: the case that `B ⧸ R_u(B)` is
  reductive.
* `TauCeti.HopfIdeal.modularCharacter_eq_conjModulus_of_isComplement`: the case of a Levi
  decomposition.
* `BialgHom.modularCharacter_eq_conjModulus_unipotent`: the case of `P(λ)`.
* `TauCeti.HopfIdeal.val_unipotentRadicalModulusChar_eq_modularCharacter`: the character `δ_B` with
  coefficients is the modular character, whenever the equality above holds.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
-/

public section

open CategoryTheory MeasureTheory ValuativeRel TauCeti.PointTopology TauCeti.Cocharacter
open scoped NNReal

universe u

namespace TauCeti.HopfIdeal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{u, u} F} {B : HopfIdeal F G}

/-- The modular character of `B(F)` is `|det (Ad b | Lie N)|` for a normal subgroup `N` of `B`, if
the adjoint action on `Lie B` and `Lie N` has determinants of the same absolute value. Here `J` cuts
out `N` as a closed subgroup of the ambient group. -/
private theorem modularCharacter_eq_of_adjointModulus_eq {J : HopfIdeal F G}
    [Algebra.Smooth F (FiniteTypeCommHopfAlgCat.quotient G B)]
    {N : HopfIdeal F (FiniteTypeCommHopfAlgCat.quotient G B)} (hN : N.IsNormal)
    (hJ : J = N.comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj B).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _))
    (hmod : ∀ x : WithConv (FiniteTypeCommHopfAlgCat.quotient G B →ₐ[F] F),
      LocalIntegration.adjointModulus F _ F x =
        (normalizedAbsoluteValue F (LinearMap.det (hN.adjointRepresentation F x)) : ℝ≥0))
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    (hb : (b : WithConv (G →ₐ[F] F)) ∈ MulAction.stabilizer (WithConv (G →ₐ[F] F)) J) :
    Measure.modularCharacter b =
      (normalizedAbsoluteValue F (J.stabilizerAdjointDet ⟨b, hb⟩ : Fˣ) : ℝ≥0) := by
  obtain ⟨x, rfl⟩ := (quotientPointsSubgroupContinuousMulEquiv F G.obj B).surjective b
  rw [ContinuousMulEquiv.modularCharacter_apply,
    LocalIntegration.modularCharacter_eq_adjointModulus, hmod,
    val_stabilizerAdjointDet_of_eq_comapOfSurjective hN _ _ hJ x, LinearMap.projectiveDet_eq_det]
  rw [coe_quotientPointsSubgroupContinuousMulEquiv_apply, CommHopfAlgCat.coe_quotientPointsHom]

/-- **The modular character of `B(F)` is the conjugation modulus of `R_u(B)(F)`**, for a closed
subgroup `B` over a nonarchimedean local field `F` of any characteristic such that `B ⧸ R_u(B)` is
reductive. -/
theorem modularCharacter_eq_conjModulus_of_coinvariants
    (hB : reductiveCommHopfAlgProperty F
      ⟨CommHopfAlgCat.coinvariants (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G B)),
      (finiteTypeCommHopfAlgProperty_iff _).mpr
        (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
          _).finiteType_coinvariants⟩)
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0) := by
  have hs : Algebra.Smooth F (CommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.quotient G B).obj
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal _)) :=
    (smoothUnipotentCommHopfAlgProperty_iff F _).mp
      (FiniteTypeCommHopfAlgCat.smoothUnipotent_unipotentRadical _) |>.1
  have : Algebra.Smooth F (FiniteTypeCommHopfAlgCat.quotient G B) := hB.smooth_of_coinvariants _
  rw [conjModulus_unipotentRadicalPoints, unipotentRadicalAdjointDet_apply]
  exact modularCharacter_eq_of_adjointModulus_eq _ B.unipotentRadical_def
    (fun x ↦ by rw [LocalIntegration.adjointModulus_apply,
      hB.det_adjointRepresentation_eq_of_coinvariants]) _

/-- **The modular character of a group with a Levi decomposition.** Let `B = L ⋉ R_u(B)` with `L`
reductive, over a nonarchimedean local field `F` of any characteristic. Then the modular character
of `B(F)` is the conjugation modulus of `R_u(B)(F)`. -/
theorem modularCharacter_eq_conjModulus_of_isComplement
    {L : HopfIdeal F (FiniteTypeCommHopfAlgCat.quotient G B)}
    (hL : reductiveCommHopfAlgProperty F
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.quotient G B) L))
    (hBL : (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient G B)).IsComplement L)
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0) :=
  modularCharacter_eq_conjModulus_of_coinvariants (hL.coinvariants_of_isComplement _ hBL) b

variable (B) in
/-- **The modular character of `B(F)` is the conjugation modulus of `R_u(B)(F)`**, for every closed
subgroup `B` of an affine group of finite type over a nonarchimedean local field `F` of
characteristic zero. In particular this holds for the parabolic subgroups of a reductive group. -/
theorem modularCharacter_eq_conjModulus_of_charZero [CharZero F]
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0) := by
  have : Algebra.Smooth F (FiniteTypeCommHopfAlgCat.quotient G B) :=
    HopfAlgebra.smooth_of_charZero F _
  rw [conjModulus_unipotentRadicalPoints, unipotentRadicalAdjointDet_apply]
  exact modularCharacter_eq_of_adjointModulus_eq _ B.unipotentRadical_def
    (LocalIntegration.adjointModulus_eq_normalizedAbsoluteValue_det_unipotentRadical _) _

/-- **The modulus character with coefficients is the modular character.** Let `K` be a division
semiring with a homomorphism `φ` from the nonnegative real numbers, for instance `K = ℂ`. If the
modular character of `B(F)` at `b` is the conjugation modulus of `R_u(B)(F)`, for instance by
`modularCharacter_eq_conjModulus_of_charZero`, then it is the value at `b` of the character `δ_B`
with coefficients in `K`. -/
theorem val_unipotentRadicalModulusChar_eq_modularCharacter
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    (hb : Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0))
    {K : Type*} [DivisionSemiring K] (φ : ℝ≥0 →+* K) {u : Kˣ} (hu : (u : K) = Nat.card 𝓀[F]) :
    (B.unipotentRadicalModulusChar u b : K) = φ (Measure.modularCharacter b) := by
  rw [hb, map_nnratCast]
  exact Subgroup.val_modulusChar_eq_conjModulus _ _ _ hu b

end TauCeti.HopfIdeal

open TauCeti

/-- **The modular character of the parabolic subgroup of a cocharacter** `λ` of a smooth group over
a nonarchimedean local field `F` of any characteristic is the conjugation modulus of `U(λ)(F)`, if
the centralizer `Z(λ)` is reductive. -/
theorem BialgHom.modularCharacter_eq_conjModulus_unipotent {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    [Algebra.Smooth F G] (l : G →ₐc[F] LaurentPolynomial F)
    (hZ : reductiveCommHopfAlgProperty F
      (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)))
    (p : parabolic F l) :
    Measure.modularCharacter p =
      ((unipotent F l).conjModulus
        (Subgroup.inclusion parabolic_le_normalizer_unipotent p) : ℝ≥0) := by
  let Q := CommHopfAlgCat.quotientPointsSubgroup G.obj (parabolicDefiningHopfIdeal l)
    (CommAlgCat.of F F)
  have hQ : Q.map (ContinuousMulEquiv.refl _).toMulEquiv.toMonoidHom = parabolic F l :=
    (Subgroup.map_id _).trans (quotientPointsSubgroup_parabolicDefiningHopfIdeal l)
  let e : Q ≃ₜ* parabolic F l := (ContinuousMulEquiv.refl _).ofSubgroups Q _ hQ
  obtain ⟨b, rfl⟩ := e.surjective p
  have he : (e b : WithConv (G →ₐ[F] F)) = b := ContinuousMulEquiv.coe_ofSubgroups_apply _ hQ b
  have hU := HopfIdeal.comapOfSurjective_map_mkBialgHom
    (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)
  rw [ContinuousMulEquiv.modularCharacter_apply, l.conjModulus_unipotent,
    l.unipotentAdjointDet_apply]
  simp only [he]
  exact HopfIdeal.modularCharacter_eq_of_adjointModulus_eq _ hU.symm
    (fun x ↦ by rw [LocalIntegration.adjointModulus_apply,
      hZ.det_adjointRepresentation_parabolic_eq]) _
