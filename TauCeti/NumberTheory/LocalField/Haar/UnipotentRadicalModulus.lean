/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.UnipotentRadical
public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Modulus

/-!
# The modulus character of a closed subgroup with respect to its unipotent radical

Let `G` be an affine group of finite type over a nonarchimedean local field `F` with residue field
of order `q`, and let `B` be a closed subgroup, for instance a parabolic subgroup of a reductive
group, with unipotent radical `R_u(B)` over `F`. Conjugation by `b ∈ B(F)` scales Haar measure on
`R_u(B)(F)` by

`δ_B(b) = |det (Ad b | Lie R_u(B))| = q ^ (-v(det (Ad b | Lie R_u(B))))`.

So for a unit `u` of a monoid `A` there is a character `B(F) →* Aˣ` with value
`u ^ (-v(det (Ad b | Lie R_u(B))))` at `b`. For `u = q` it is the modulus character `δ_B` with
coefficients in `A`, and for a square root `u` of `q` in `A` it is the square root `δ_B^{1/2}`. No
cocharacter defining `B`, no Levi subgroup and no assumption on the characteristic are needed.

The character is the modulus character `Subgroup.modulusChar` of the subgroup `R_u(B)(F)`, which
`B(F)` normalizes. All results on `Subgroup.modulusChar` therefore apply to it, among them
`Subgroup.modulusChar_mul`, `Subgroup.sq_modulusChar_of_sq_eq`,
`Subgroup.unitsMap_comp_modulusChar` and `Subgroup.isSmoothCharacter_modulusChar`.

## Main definitions

* `TauCeti.HopfIdeal.unipotentRadicalModulusChar B u`: the modulus character of `B(F)` for the unit
  `u`.

## Main results

* `TauCeti.HopfIdeal.conjModulus_unipotentRadicalPoints`: conjugation by `b` scales Haar measure on
  `R_u(B)(F)` by `|det (Ad b | Lie R_u(B))|`.
* `TauCeti.HopfIdeal.unipotentRadicalModulusChar_apply`: the value
  `u ^ (-v(det (Ad b | Lie R_u(B))))`.
* `TauCeti.HopfIdeal.unipotentRadicalModulusChar_eq_one_of_mem`: the character is trivial on
  `R_u(B)(F)`.
* `TauCeti.HopfIdeal.unipotentRadicalModulusChar_apply_eq_parabolicModulusChar`: for the parabolic
  subgroup `P(λ)` of a cocharacter with `R_u(Z(λ)) = 1` it is `BialgHom.parabolicModulusChar`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
-/

public section

open ValuativeRel TauCeti.PointTopology TauCeti.Cocharacter

universe u

namespace TauCeti.HopfIdeal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{u, u} F} (B : HopfIdeal F G)

/-- **The conjugation modulus of the unipotent radical is the absolute value of the determinant of
the adjoint action**: a rational point `b` of `B` scales Haar measure on `R_u(B)(F)` by
`|det (Ad b | Lie R_u(B))|` under conjugation. -/
theorem conjModulus_unipotentRadicalPoints
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) =
      normalizedAbsoluteValue F (B.unipotentRadicalAdjointDet b : Fˣ) := by
  rw [unipotentRadicalAdjointDet_apply]
  exact B.unipotentRadical.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet rfl _ _

/-- The conjugation modulus of the unipotent radical is `q ^ (-v(det (Ad b | Lie R_u(B))))`, for `q`
the order of the residue field. -/
theorem conjModulus_unipotentRadicalPoints_eq_zpow
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) =
      (Nat.card 𝓀[F] : ℚ≥0) ^
        (-(normalizedValuation F (B.unipotentRadicalAdjointDet b)).toAdd) := by
  rw [conjModulus_unipotentRadicalPoints, normalizedAbsoluteValue_coe]

section Monoid

variable {A : Type*} [Monoid A]

/-- **The modulus character of a closed subgroup `B` with coefficients**, over a nonarchimedean
local field `F` with residue field of order `q`: for a unit `u` of `A`, it sends `b ∈ B(F)` to
`u ^ n` if conjugation by `b` scales Haar measure on `R_u(B)(F)` by `q ^ n`. For a parabolic
subgroup of a reductive group and `u = q` it is `δ_B`, and for a square root `u` of `q` it is
`δ_B^{1/2}`. -/
noncomputable abbrev unipotentRadicalModulusChar (u : Aˣ) :
    CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F) →* Aˣ :=
  B.unipotentRadicalPoints.modulusChar
    B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun b ↦ ⟨_, B.conjModulus_unipotentRadicalPoints_eq_zpow b⟩) u

/-- The modulus character for `u` sends `b` to `u ^ (-v(det (Ad b | Lie R_u(B))))`. -/
theorem unipotentRadicalModulusChar_apply (u : Aˣ)
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    B.unipotentRadicalModulusChar u b =
      u ^ (-(normalizedValuation F (B.unipotentRadicalAdjointDet b)).toAdd) :=
  Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ u
    (B.conjModulus_unipotentRadicalPoints_eq_zpow b)

/-- The modulus character is trivial on the rational points of the unipotent radical. -/
theorem unipotentRadicalModulusChar_eq_one_of_mem (u : Aˣ)
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    (hb : (b : WithConv (G →ₐ[F] F)) ∈ B.unipotentRadicalPoints) :
    B.unipotentRadicalModulusChar u b = 1 := by
  rw [unipotentRadicalModulusChar_apply, B.unipotentRadicalAdjointDet_eq_one_of_mem hb, map_one,
    toAdd_one, neg_zero, zpow_zero]

/-- Conjugating the subgroup by a rational point `g` transports the modulus character:
`δ_{gBg⁻¹}(g b g⁻¹) = δ_B(b)`. -/
theorem unipotentRadicalModulusChar_conjugate (u : Aˣ) (g : WithConv (G →ₐ[F] F))
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    {b' : CommHopfAlgCat.quotientPointsSubgroup G.obj (B.conjugate g) (CommAlgCat.of F F)}
    (hb : (b' : WithConv (G →ₐ[F] F)) = g * b * g⁻¹) :
    (B.conjugate g).unipotentRadicalModulusChar u b' = B.unipotentRadicalModulusChar u b :=
  (ContinuousAut.conj g).modulusChar_eq_modulusChar _ _ _ _ _
    (Subgroup.ext fun x ↦ by
      simp [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]) u
    (by rw [hb, ContinuousAut.conj_apply])

/-- **The modulus character of the parabolic subgroup of a cocharacter.** Let `λ` be a cocharacter
of a smooth group such that the unipotent radical of its centralizer `Z(λ)` is trivial, for instance
because `Z(λ)` is reductive. Then the modulus character of `P(λ)`, which is defined by conjugation
on `U(λ)(F)`, is the modulus character of the closed subgroup `P(λ)`. -/
theorem unipotentRadicalModulusChar_apply_eq_parabolicModulusChar [Algebra.Smooth F G]
    (l : G →ₐc[F] LaurentPolynomial F)
    (hZ : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)) =
      HopfIdeal.augmentation F (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)))
    (u : Aˣ)
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj (parabolicDefiningHopfIdeal l)
      (CommAlgCat.of F F)} {p : parabolic F l} (hbp : (b : WithConv (G →ₐ[F] F)) = p) :
    (parabolicDefiningHopfIdeal l).unipotentRadicalModulusChar u b =
      l.parabolicModulusChar u p := by
  rw [l.parabolicModulusChar_def]
  refine (ContinuousMulEquiv.refl _).modulusChar_eq_modulusChar _ _ _ _ _ ?_ u hbp.symm
  rw [HopfIdeal.unipotentRadicalPoints,
    (l.unipotentRadical_parabolicDefiningHopfIdeal_eq_iff).mpr hZ]
  exact (Subgroup.map_id _).trans l.quotientPointsSubgroup_unipotentDefiningHopfIdeal.symm

end Monoid

end TauCeti.HopfIdeal
