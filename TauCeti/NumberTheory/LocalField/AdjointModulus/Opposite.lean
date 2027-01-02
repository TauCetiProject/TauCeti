/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AdjointModulus.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.NumberTheory.LocalField.AdjointModulus.Reductive
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Modulus

/-!
# Modulus characters of opposite parabolic subgroups

Let `G` be a smooth affine group of finite type over a nonarchimedean local field `F`, of any
characteristic, and let `λ` be a cocharacter of `G`. It defines the dynamic subgroups `P(λ)` and
`P(-λ)`, with unipotent parts `U(λ)` and `U(-λ)` and common Levi factor `Z(λ)`. If `G` is connected
and reductive, these are two opposite parabolic subgroups, their unipotent radicals, and their
common Levi subgroup.

The Lie algebra of `G` is the direct sum of those of `U(λ)` and `P(-λ)`. So for `m ∈ Z(λ)(F)` the
factors by which conjugation by `m` scales Haar measure on `U(λ)(F)` and on `P(-λ)(F)` have product
`|det (Ad m | Lie G)|`. If the identity component of `Z(λ)` is reductive, then conjugation by `m`
scales the Haar measures of `P(-λ)(F)` and `U(-λ)(F)` by the same factor. If the identity component
of `G` is reductive, then `|det (Ad m | Lie G)| = 1`. Under both assumptions the modulus characters
of `P(λ)(F)` and `P(-λ)(F)` are therefore inverse to each other on `Z(λ)(F)`.

## Main results

* `BialgHom.conjModulus_unipotent_mul_conjModulus_unipotent_oppositeCocharacter_eq_adjointModulus`:
  the product of the two conjugation moduli is `|det (Ad m | Lie G)|`.
* `BialgHom.parabolicModulusChar_oppositeCocharacter_comp_inclusion_eq_inv`: the modulus characters
  of `P(λ)(F)` and `P(-λ)(F)`, and their chosen square roots, are inverse to each other on
  `Z(λ)(F)`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open MeasureTheory ValuativeRel TauCeti TauCeti.PointTopology TauCeti.Cocharacter
open scoped NNReal

universe u

namespace BialgHom

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  (l : G →ₐc[F] LaurentPolynomial F) [Algebra.Smooth F G]

/-- **The conjugation moduli of two opposite dynamic unipotent subgroups.** Let `λ` be a cocharacter
of a smooth affine group `G` of finite type over a nonarchimedean local field `F` of any
characteristic, such that the identity component of `Z(λ)` is reductive. For `m ∈ Z(λ)(F)` the
product of the factors by which conjugation by `m` scales the Haar measures of `U(λ)(F)` and
`U(-λ)(F)` is `|det (Ad m | Lie G)|`. -/
theorem conjModulus_unipotent_mul_conjModulus_unipotent_oppositeCocharacter_eq_adjointModulus
    (hZ : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)))) (m : levi F l) :
    (((unipotent F l).conjModulus (Subgroup.inclusion parabolic_le_normalizer_unipotent
        (Subgroup.inclusion levi_le_parabolic m)) *
      (unipotent F l.oppositeCocharacter).conjModulus
        (Subgroup.inclusion parabolic_le_normalizer_unipotent (Subgroup.inclusion
          ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic) m)) : ℚ≥0) : ℝ≥0) =
      LocalIntegration.adjointModulus F G F m := by
  have hm : (m : WithConv (G →ₐ[F] F)) ∈ parabolic F l := levi_le_parabolic m.property
  have hle : levi F l ≤ parabolic F l.oppositeCocharacter :=
    (levi_oppositeCocharacter l).ge.trans levi_le_parabolic
  have hm' : (m : WithConv (G →ₐ[F] F)) ∈ parabolic F l.oppositeCocharacter := hle m.property
  have hst := HopfIdeal.mem_stabilizer_iff_conjugate_eq_self.2
    (l.oppositeCocharacter.conjugate_parabolicDefiningHopfIdeal_eq_self_of_mem_parabolic hm')
  -- The modular character of `P(-λ)(F)` is the conjugation modulus of `U(-λ)(F)` as `Z(λ)` is
  -- reductive, and the conjugation modulus of `P(-λ)(F)` itself by definition.
  have h := l.oppositeCocharacter.modularCharacter_eq_conjModulus_unipotent
    (by rwa [leviDefiningHopfIdeal_oppositeCocharacter]) (Subgroup.inclusion hle m)
  rw [← Subgroup.conjHaarChar_inclusion_eq_modularCharacter,
    Subgroup.conjHaarChar_eq_conjModulus] at h
  have hP := HopfIdeal.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet _
    (quotientPointsSubgroup_parabolicDefiningHopfIdeal l.oppositeCocharacter).symm
    (Subgroup.inclusion Subgroup.le_normalizer (Subgroup.inclusion hle m)) hst
  have hl := l.conjModulus_unipotent (Subgroup.inclusion levi_le_parabolic m)
  rw [unipotentAdjointDet_apply] at hl
  -- `Lie G` is the direct sum of the Lie algebras of `U(λ)` and `P(-λ)`.
  rw [NNRat.cast_mul, LocalIntegration.adjointModulus_apply, ← LinearMap.projectiveDet_eq_det,
    HopfIdeal.projectiveDet_adjointRepresentation_eq_mul_of_isCompl _
      l.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter
      (l.parabolic_le_stabilizer_unipotentDefiningHopfIdeal hm) hst, map_mul, NNRat.cast_mul]
  simp only [Subgroup.coe_inclusion] at hP hl
  rw [hl, ← h, hP]

/-- **The modulus characters of two opposite parabolic subgroups are inverse on the Levi subgroup.**
Let `λ` be a cocharacter of a smooth affine group `G` of finite type over a nonarchimedean local
field `F` of any characteristic, such that the identity components of `G` and of `Z(λ)` are
reductive. Then the restrictions to `Z(λ)(F)` of the modulus characters of `P(λ)(F)` and `P(-λ)(F)`
are inverse to each other, with coefficients in any commutative monoid and for any unit `u`. For a
square root `u` of the order of the residue field this says `δ_{P(-λ)}^{1/2} = δ_{P(λ)}^{-1/2}` on
`Z(λ)(F)`. -/
theorem parabolicModulusChar_oppositeCocharacter_comp_inclusion_eq_inv
    (hG : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent G))
    (hZ : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l))))
    {A : Type*} [CommMonoid A] (u : Aˣ) :
    (l.oppositeCocharacter.parabolicModulusChar u).comp
        (Subgroup.inclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic)) =
      ((l.parabolicModulusChar u).comp (Subgroup.inclusion levi_le_parabolic))⁻¹ := by
  ext1 m
  have h :=
    l.conjModulus_unipotent_mul_conjModulus_unipotent_oppositeCocharacter_eq_adjointModulus hZ m
  rw [LocalIntegration.adjointModulus_eq_one_of_reductive_identityComponent hG,
    _root_.one_apply] at h
  have h₁ := l.conjModulus_unipotent_eq_zpow (Subgroup.inclusion levi_le_parabolic m)
  have h₂ := l.oppositeCocharacter.conjModulus_unipotent_eq_zpow
    (Subgroup.inclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic) m)
  have hq := one_lt_natCard_residueField (K := F) (R := ℚ≥0)
  have hk := NNRat.cast_injective (h.trans NNRat.cast_one.symm)
  rw [h₁, h₂] at hk
  rw [← zpow_add₀ (zero_lt_one.trans hq).ne', zpow_eq_one_iff_right₀ zero_le hq.ne'] at hk
  rw [MonoidHom.comp_apply, _root_.inv_apply, MonoidHom.comp_apply, parabolicModulusChar_apply,
    parabolicModulusChar_apply, ← zpow_neg, eq_neg_of_add_eq_zero_right hk]

end BialgHom
