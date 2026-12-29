/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.AdjointDet
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Modulus

/-!
# The modulus character of a dynamic parabolic subgroup and its square root

Let `G` be a smooth affine group over a nonarchimedean local field `K` with residue field of order
`q`, and let `λ` be a cocharacter of `G`, with dynamic parabolic `P(λ)` and dynamic unipotent
subgroup `U(λ)`. Conjugation by `p ∈ P(λ)(K)` scales Haar measure on `U(λ)(K)` by

`mod_U(p) = |det(Ad(p) | Lie U(λ))|_K = q ^ (-v(det(Ad(p) | Lie U(λ))))`.

So for a unit `u` of a monoid `A` there is a character `P(λ)(K) →* Aˣ`, written
`parabolicModulusChar l u` here, with value `u ^ (-v(det(Ad(p) | Lie U(λ))))` at `p`. For `u = q` it
is the modulus character `δ_P` with coefficients in `A`, and for a square root `u` of `q` in `A` it
is the square root `δ_P^{1/2}`. It is smooth and trivial on `U(λ)(K)`. The convention is that
`δ_P(p)` is the factor by which `x ↦ p x p⁻¹` scales Haar measure on `U(λ)(K)`.

If `G` is reductive, `P(λ)` is a parabolic subgroup with unipotent radical `U(λ)`. No reductivity is
used here. For the standard parabolic subgroups of `GL_n`, in terms of matrices, see
`TauCeti.blockModulusChar`.

## Main definitions

* `TauCeti.Cocharacter.parabolicModulusChar l u`: the modulus character of `P(λ)(K)` for the
  unit `u`.

## Main results

* `TauCeti.Cocharacter.conjModulus_unipotent`: `mod_U(p) = |det(Ad(p) | Lie U(λ))|`.
* `TauCeti.Cocharacter.parabolicModulusChar_apply`: the value
  `u ^ (-v(det(Ad(p) | Lie U(λ))))`.
* `TauCeti.Cocharacter.parabolicModulusChar_eq_one_of_mem_unipotent`: the character is trivial on
  `U(λ)(K)`.
* `TauCeti.Cocharacter.isSmoothCharacter_parabolicModulusChar`: the character is smooth.
* `TauCeti.Cocharacter.sq_parabolicModulusChar_of_sq_eq`: the character for a square root of `q` is
  a square root of `δ_P`.
* `TauCeti.Cocharacter.val_parabolicModulusChar_eq_normalizedAbsoluteValue`: over a division
  semiring, `δ_P(p)` is `|det(Ad(p) | Lie U(λ))|`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open ValuativeRel TauCeti.PointTopology

universe u

namespace TauCeti.Cocharacter

section Topology

variable {R H A : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing A]
  [Algebra R A] [TopologicalSpace A] [T1Space A] (l : H →ₐc[R] LaurentPolynomial R)

/-- The points of the dynamic unipotent subgroup are closed in the points of the ambient group. -/
theorem isClosed_unipotent : IsClosed (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact isClosed_quotientPointsSubgroup A (.of R H) l.unipotentDefiningHopfIdeal

/-- The points of the dynamic unipotent subgroup of an affine group of finite type, with values in a
locally compact ring, form a locally compact group. -/
instance locallyCompactSpace_unipotent [IsTopologicalSemiring A] [LocallyCompactSpace A]
    [Algebra.FiniteType R H] : LocallyCompactSpace (unipotent A l) :=
  (isClosed_unipotent l).isClosedEmbedding_subtypeVal.locallyCompactSpace

end Topology

variable {K H : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [_root_.HopfAlgebra K H] [Algebra.Smooth K H]
  (l : H →ₐc[K] LaurentPolynomial K)

/-- **The conjugation modulus of the dynamic unipotent subgroup is the absolute value of the
determinant of the adjoint action**: a rational point `p` of the dynamic parabolic `P(λ)` scales
Haar measure on `U(λ)(K)` by `|det(Ad(p) | Lie U(λ))|` under conjugation. -/
theorem conjModulus_unipotent (p : parabolic K l) :
    (unipotent K l).conjModulus (Subgroup.inclusion parabolic_le_normalizer_unipotent p) =
      normalizedAbsoluteValue K (unipotentAdjointDet l p : Kˣ) := by
  rw [unipotentAdjointDet_apply]
  exact l.unipotentDefiningHopfIdeal.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet
    (BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal l).symm _ _

/-- The conjugation modulus of the dynamic unipotent subgroup is `q ^ (-v(det(Ad(p) | Lie U(λ))))`,
for `q` the order of the residue field. -/
theorem conjModulus_unipotent_eq_zpow (p : parabolic K l) :
    (unipotent K l).conjModulus (Subgroup.inclusion parabolic_le_normalizer_unipotent p) =
      (Nat.card 𝓀[K] : ℚ≥0) ^ (-(normalizedValuation K (unipotentAdjointDet l p)).toAdd) := by
  rw [conjModulus_unipotent, normalizedAbsoluteValue_coe]

section Monoid

variable {A : Type*} [Monoid A]

/-- **The modulus character of a dynamic parabolic subgroup `P(λ)` with coefficients**, over a
nonarchimedean local field `K` with residue field of order `q`: for a unit `u` of `A`, it sends
`p ∈ P(λ)(K)` to `u ^ k` if conjugation by `p` scales Haar measure on `U(λ)(K)` by `q ^ k`. For
`u = q` it is `δ_P`, and for a square root `u` of `q` it is `δ_P^{1/2}`. -/
noncomputable def parabolicModulusChar (u : Aˣ) : parabolic K l →* Aˣ :=
  (unipotent K l).modulusChar parabolic_le_normalizer_unipotent
    (one_lt_natCard_residueField (K := K) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l p⟩) u

/-- `parabolicModulusChar` is the modulus character `Subgroup.modulusChar` of the dynamic unipotent
subgroup. -/
theorem parabolicModulusChar_def (u : Aˣ) :
    parabolicModulusChar l u =
      (unipotent K l).modulusChar parabolic_le_normalizer_unipotent
        (one_lt_natCard_residueField (K := K) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l p⟩) u :=
  (rfl)

/-- The modulus character for `u` sends `p` to `u ^ (-v(det(Ad(p) | Lie U(λ))))`. -/
theorem parabolicModulusChar_apply (u : Aˣ) (p : parabolic K l) :
    parabolicModulusChar l u p =
      u ^ (-(normalizedValuation K (unipotentAdjointDet l p)).toAdd) :=
  Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ u (conjModulus_unipotent_eq_zpow l p)

/-- The character for `1` is trivial. -/
@[simp]
theorem parabolicModulusChar_one : parabolicModulusChar l (1 : Aˣ) = 1 :=
  Subgroup.modulusChar_one _ _ _

/-- The modulus character is trivial on the dynamic unipotent subgroup. -/
theorem parabolicModulusChar_eq_one_of_mem_unipotent (u : Aˣ) {p : parabolic K l}
    (hp : (p : WithConv (H →ₐ[K] K)) ∈ unipotent K l) : parabolicModulusChar l u p = 1 := by
  simp [parabolicModulusChar_apply, unipotentAdjointDet_eq_one_of_mem_unipotent hp]

/-- The modulus character is trivial if `U(λ)(K)` is. For a reductive group this is the case if
`P(λ)` is the whole group, by `TauCeti.reductiveCommHopfAlgProperty.unipotent_eq_bot`. -/
theorem parabolicModulusChar_eq_one_of_unipotent_eq_bot (h : unipotent K l = ⊥) (u : Aˣ) :
    parabolicModulusChar l u = 1 := by
  have : Subsingleton (unipotent K l) := by rw [h]; infer_instance
  exact MonoidHom.ext fun p ↦ Subgroup.modulusChar_apply_eq_one _ _ _ u <| by
    rw [Subgroup.conjModulus_apply, ContinuousAut.modulus_apply_eq_one_of_compactSpace]

/-- **The modulus character of a dynamic parabolic subgroup is smooth**: its kernel is open. -/
theorem isSmoothCharacter_parabolicModulusChar (u : Aˣ) :
    IsSmoothCharacter (parabolicModulusChar l u) :=
  Subgroup.isSmoothCharacter_modulusChar _ _ _ u

/-- Changing coefficients along `f` replaces `u` by `f u`. -/
theorem unitsMap_comp_parabolicModulusChar {B : Type*} [Monoid B] (f : A →* B) (u : Aˣ) :
    (Units.map f).comp (parabolicModulusChar l u) = parabolicModulusChar l (Units.map f u) :=
  Subgroup.unitsMap_comp_modulusChar _ _ _ f u

end Monoid

section CommMonoid

variable {A : Type*} [CommMonoid A]

/-- The modulus character is multiplicative in the unit `u`. -/
@[simp]
theorem parabolicModulusChar_mul (u v : Aˣ) :
    parabolicModulusChar l (u * v) = parabolicModulusChar l u * parabolicModulusChar l v :=
  Subgroup.modulusChar_mul _ _ _ u v

/-- The character for `u⁻¹` is the inverse of the character for `u`. For a square root `u` of `q`
this is `δ_P^{-1/2}`. -/
@[simp]
theorem parabolicModulusChar_inv (u : Aˣ) :
    parabolicModulusChar l u⁻¹ = (parabolicModulusChar l u)⁻¹ :=
  Subgroup.modulusChar_inv _ _ _ u

/-- The character for `u ^ n` is the `n`-th power of the character for `u`. -/
@[simp]
theorem parabolicModulusChar_pow (u : Aˣ) (n : ℕ) :
    parabolicModulusChar l (u ^ n) = parabolicModulusChar l u ^ n :=
  Subgroup.modulusChar_pow _ _ _ u n

/-- **The square root of the modulus character of a dynamic parabolic subgroup.** If `r` is a square
root of `u`, the character for `r` is a square root of the character for `u`. For `u = q` this is
`(δ_P^{1/2})² = δ_P`. -/
theorem sq_parabolicModulusChar_of_sq_eq {r u : Aˣ} (hr : r ^ 2 = u) :
    parabolicModulusChar l r ^ 2 = parabolicModulusChar l u := by
  rw [← parabolicModulusChar_pow, hr]

end CommMonoid

/-- Over a division semiring, the modulus character for `u = q` is `|det(Ad(p) | Lie U(λ))|`. -/
theorem val_parabolicModulusChar_eq_normalizedAbsoluteValue {F : Type*} [DivisionSemiring F]
    {u : Fˣ} (hu : (u : F) = Nat.card 𝓀[K]) (p : parabolic K l) :
    (parabolicModulusChar l u p : F) =
      (normalizedAbsoluteValue K (unipotentAdjointDet l p : Kˣ) : F) :=
  (Subgroup.val_modulusChar_eq_conjModulus _ _ _ hu p).trans <|
    congrArg _ (conjModulus_unipotent l p)

end TauCeti.Cocharacter
