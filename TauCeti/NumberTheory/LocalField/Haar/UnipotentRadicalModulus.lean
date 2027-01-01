/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.LocalField.Haar.Dynamic.ParabolicModulus
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Extension
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic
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
`B(F)` normalizes.

## Main definitions

* `TauCeti.HopfIdeal.unipotentRadicalModulusChar B u`: the modulus character of `B(F)` for the unit
  `u`.

## Main results

* `TauCeti.HopfIdeal.conjModulus_unipotentRadicalPoints`: conjugation by `b` scales Haar measure on
  `R_u(B)(F)` by `|det (Ad b | Lie R_u(B))|`.
* `TauCeti.HopfIdeal.unipotentRadicalModulusChar_apply`: the value
  `u ^ (-v(det (Ad b | Lie R_u(B))))`.
* `TauCeti.HopfIdeal.val_unipotentRadicalModulusChar_eq_normalizedAbsoluteValue`: for `u = q` the
  value is `|det (Ad b | Lie R_u(B))|`.
* `TauCeti.HopfIdeal.unipotentRadicalModulusChar_eq_one_of_mem`: the character is trivial on
  `R_u(B)(F)`.
* `TauCeti.HopfIdeal.unipotentRadicalModulusChar_eq_one_of_unipotentRadicalPoints_eq_bot` and
  `TauCeti.HopfIdeal.unipotentRadicalModulusChar_eq_one_of_reductive_identityComponent`: the
  character is trivial if `R_u(B)(F)` is, in particular if the identity component of `B` is
  reductive.
* `TauCeti.HopfIdeal.isSmoothCharacter_unipotentRadicalModulusChar`: the character is smooth.
* `TauCeti.HopfIdeal.sq_unipotentRadicalModulusChar_of_sq_eq`: the character for a square root of
  `q` is a square root of `δ_B`.
* `BialgHom.unipotentRadicalModulusChar_apply_eq_parabolicModulusChar`: for the parabolic subgroup
  `P(λ)` of a cocharacter with smooth `U(λ)` and `R_u(Z(λ)) = 1` it is
  `BialgHom.parabolicModulusChar`.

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
noncomputable def unipotentRadicalModulusChar (u : Aˣ) :
    CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F) →* Aˣ :=
  B.unipotentRadicalPoints.modulusChar
    B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun b ↦ ⟨_, B.conjModulus_unipotentRadicalPoints_eq_zpow b⟩) u

/-- `unipotentRadicalModulusChar` is the modulus character `Subgroup.modulusChar` of the rational
points of the unipotent radical. -/
theorem unipotentRadicalModulusChar_def (u : Aˣ) :
    B.unipotentRadicalModulusChar u =
      B.unipotentRadicalPoints.modulusChar
        B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun b ↦ ⟨_, B.conjModulus_unipotentRadicalPoints_eq_zpow b⟩) u :=
  (rfl)

/-- The modulus character for `u` sends `b` to `u ^ (-v(det (Ad b | Lie R_u(B))))`. -/
theorem unipotentRadicalModulusChar_apply (u : Aˣ)
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    B.unipotentRadicalModulusChar u b =
      u ^ (-(normalizedValuation F (B.unipotentRadicalAdjointDet b)).toAdd) := by
  rw [unipotentRadicalModulusChar_def]
  exact Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ u
    (B.conjModulus_unipotentRadicalPoints_eq_zpow b)

/-- The character for `1` is trivial. -/
@[simp]
theorem unipotentRadicalModulusChar_one : B.unipotentRadicalModulusChar (1 : Aˣ) = 1 := by
  rw [unipotentRadicalModulusChar_def, Subgroup.modulusChar_one]

/-- The modulus character is trivial on the rational points of the unipotent radical. -/
theorem unipotentRadicalModulusChar_eq_one_of_mem (u : Aˣ)
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    (hb : (b : WithConv (G →ₐ[F] F)) ∈ B.unipotentRadicalPoints) :
    B.unipotentRadicalModulusChar u b = 1 := by
  rw [unipotentRadicalModulusChar_apply, B.unipotentRadicalAdjointDet_eq_one_of_mem hb, map_one,
    toAdd_one, neg_zero, zpow_zero]

/-- The modulus character is trivial if the group `R_u(B)(F)` is. -/
theorem unipotentRadicalModulusChar_eq_one_of_unipotentRadicalPoints_eq_bot
    (h : B.unipotentRadicalPoints = ⊥) (u : Aˣ) : B.unipotentRadicalModulusChar u = 1 := by
  have : Subsingleton B.unipotentRadicalPoints := by rw [h]; infer_instance
  rw [unipotentRadicalModulusChar_def, Subgroup.modulusChar_eq_one_of_compactSpace]

/-- The modulus character of a closed subgroup with reductive identity component is trivial. If the
subgroup itself is reductive, so is its identity component, by
`TauCeti.reductiveCommHopfAlgProperty.identityComponent`. -/
theorem unipotentRadicalModulusChar_eq_one_of_reductive_identityComponent
    (hB : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient G B))) (u : Aˣ) :
    B.unipotentRadicalModulusChar u = 1 :=
  B.unipotentRadicalModulusChar_eq_one_of_unipotentRadicalPoints_eq_bot
    (unipotentRadicalPoints_eq_bot <|
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_of_identityComponent
        hB.unipotentRadicalDefiningIdeal_eq_augmentation) u

/-- **The modulus character of a closed subgroup is smooth**: its kernel is open. -/
theorem isSmoothCharacter_unipotentRadicalModulusChar (u : Aˣ) :
    IsSmoothCharacter (B.unipotentRadicalModulusChar u) := by
  rw [unipotentRadicalModulusChar_def]
  exact Subgroup.isSmoothCharacter_modulusChar _ _ _ u

/-- Changing coefficients along `f` replaces `u` by `f u`. -/
theorem unitsMap_comp_unipotentRadicalModulusChar {A' : Type*} [Monoid A'] (f : A →* A')
    (u : Aˣ) :
    (Units.map f).comp (B.unipotentRadicalModulusChar u) =
      B.unipotentRadicalModulusChar (Units.map f u) := by
  simp only [unipotentRadicalModulusChar_def, Subgroup.unitsMap_comp_modulusChar]

/-- Conjugating the subgroup by a rational point `g` transports the modulus character:
`δ_{gBg⁻¹}(g b g⁻¹) = δ_B(b)`. -/
theorem unipotentRadicalModulusChar_conjugate (u : Aˣ) (g : WithConv (G →ₐ[F] F))
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    {b' : CommHopfAlgCat.quotientPointsSubgroup G.obj (B.conjugate g) (CommAlgCat.of F F)}
    (hb : (b' : WithConv (G →ₐ[F] F)) = g * b * g⁻¹) :
    (B.conjugate g).unipotentRadicalModulusChar u b' = B.unipotentRadicalModulusChar u b := by
  rw [unipotentRadicalModulusChar_def, unipotentRadicalModulusChar_def]
  exact (ContinuousAut.conj g).modulusChar_eq_modulusChar _ _ _ _ _
    (Subgroup.ext fun x ↦ by
      simp [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists]) u
    (by rw [hb, ContinuousAut.conj_apply])

end Monoid

section CommMonoid

variable {A : Type*} [CommMonoid A]

/-- The modulus character is multiplicative in the unit `u`. -/
@[simp]
theorem unipotentRadicalModulusChar_mul (u v : Aˣ) :
    B.unipotentRadicalModulusChar (u * v) =
      B.unipotentRadicalModulusChar u * B.unipotentRadicalModulusChar v := by
  simp only [unipotentRadicalModulusChar_def, Subgroup.modulusChar_mul]

/-- The character for `u⁻¹` is the inverse of the character for `u`. For a square root `u` of `q`
this is `δ_B^{-1/2}`. -/
@[simp]
theorem unipotentRadicalModulusChar_inv (u : Aˣ) :
    B.unipotentRadicalModulusChar u⁻¹ = (B.unipotentRadicalModulusChar u)⁻¹ := by
  simp only [unipotentRadicalModulusChar_def, Subgroup.modulusChar_inv]

/-- The character for `u ^ n` is the `n`-th power of the character for `u`. -/
@[simp]
theorem unipotentRadicalModulusChar_pow (u : Aˣ) (n : ℕ) :
    B.unipotentRadicalModulusChar (u ^ n) = B.unipotentRadicalModulusChar u ^ n := by
  simp only [unipotentRadicalModulusChar_def, Subgroup.modulusChar_pow]

/-- **The square root of the modulus character.** If `r` is a square root of `u`, the character for
`r` is a square root of the character for `u`. For `u = q` this is `(δ_B^{1/2})² = δ_B`. -/
theorem sq_unipotentRadicalModulusChar_of_sq_eq {r u : Aˣ} (hr : r ^ 2 = u) :
    B.unipotentRadicalModulusChar r ^ 2 = B.unipotentRadicalModulusChar u := by
  rw [← unipotentRadicalModulusChar_pow, hr]

end CommMonoid

/-- Over a division semiring, the modulus character for `u = q` is `|det (Ad b | Lie R_u(B))|`. -/
theorem val_unipotentRadicalModulusChar_eq_normalizedAbsoluteValue {K : Type*} [DivisionSemiring K]
    {u : Kˣ} (hu : (u : K) = Nat.card 𝓀[F])
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    (B.unipotentRadicalModulusChar u b : K) =
      (normalizedAbsoluteValue F (B.unipotentRadicalAdjointDet b : Fˣ) : K) := by
  rw [unipotentRadicalModulusChar_def, Subgroup.val_modulusChar_eq_conjModulus _ _ _ hu,
    conjModulus_unipotentRadicalPoints]

end TauCeti.HopfIdeal

open TauCeti

/-- **The modulus character of the parabolic subgroup of a cocharacter.** Let `λ` be a cocharacter
of an affine group of finite type over `F` such that `U(λ)` is smooth and the unipotent radical of
the centralizer `Z(λ)` is trivial, for instance because the group is smooth and the identity
component of `Z(λ)` is reductive.
Then the modulus character of `P(λ)`, which is defined by conjugation on `U(λ)(F)`, is the modulus
character of the closed subgroup `P(λ)`. -/
theorem BialgHom.unipotentRadicalModulusChar_apply_eq_parabolicModulusChar {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} (l : G →ₐc[F] LaurentPolynomial F)
    [Algebra.Smooth F (G ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    (hZ : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)) =
      HopfIdeal.augmentation F (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l)))
    {A : Type*} [Monoid A] (u : Aˣ)
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj (parabolicDefiningHopfIdeal l)
      (CommAlgCat.of F F)} {p : parabolic F l} (hbp : (b : WithConv (G →ₐ[F] F)) = p) :
    (parabolicDefiningHopfIdeal l).unipotentRadicalModulusChar u b =
      l.parabolicModulusChar u p := by
  rw [l.parabolicModulusChar_def, HopfIdeal.unipotentRadicalModulusChar_def]
  refine (ContinuousMulEquiv.refl _).modulusChar_eq_modulusChar _ _ _ _ _ ?_ u hbp.symm
  rw [HopfIdeal.unipotentRadicalPoints,
    l.unipotentRadical_parabolicDefiningHopfIdeal_eq_iff.mpr hZ]
  refine Eq.trans ?_ l.quotientPointsSubgroup_unipotentDefiningHopfIdeal.symm
  ext
  simp
