/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.AdjointDet
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.PointTopology.Dynamic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Modulus

/-!
# The modulus character of a dynamic parabolic subgroup and its square root

Let `G` be an affine group over a nonarchimedean local field `K` with residue field of order `q`,
and let `λ` be a cocharacter of `G`, with dynamic parabolic `P(λ)` and dynamic unipotent subgroup
`U(λ)`. Suppose that `U(λ)` is smooth. This holds if `G` is smooth, by the instance
`BialgHom.smooth_quotient_unipotentDefiningHopfIdeal`. Conjugation by `p ∈ P(λ)(K)` scales Haar
measure on `U(λ)(K)` by

`mod_U(p) = |det(Ad(p) | Lie U(λ))|_K = q ^ (-v(det(Ad(p) | Lie U(λ))))`.

So for a unit `u` of a monoid `A` there is a character `P(λ)(K) →* Aˣ`, written
`l.parabolicModulusChar u` here, with value `u ^ (-v(det(Ad(p) | Lie U(λ))))` at `p`. For `u = q` it
is the modulus character `δ_P` with coefficients in `A`, and for a square root `u` of `q` in `A` it
is the square root `δ_P^{1/2}`. It is smooth and trivial on `U(λ)(K)`. The convention is that
`δ_P(p)` is the factor by which `x ↦ p x p⁻¹` scales Haar measure on `U(λ)(K)`.

If `G` is reductive, `P(λ)` is a parabolic subgroup with unipotent radical `U(λ)`. No reductivity is
used here. For the standard parabolic subgroups of `GL_n`, in terms of matrices, see
`TauCeti.blockModulusChar`.

## Main definitions

* `BialgHom.parabolicModulusChar l u`: the modulus character of `P(λ)(K)` for the unit `u`.

## Main results

* `BialgHom.conjModulus_unipotent`: `mod_U(p) = |det(Ad(p) | Lie U(λ))|`.
* `BialgHom.lintegral_unipotent_conj`: the substitution `n ↦ p n p⁻¹` in integrals over `U(λ)(K)`.
* `BialgHom.modularCharacter_unipotent_eq_one`: `U(λ)(K)` is unimodular.
* `BialgHom.parabolicModulusChar_apply`: the value `u ^ (-v(det(Ad(p) | Lie U(λ))))`.
* `BialgHom.parabolicModulusChar_eq_one_of_mem_unipotent`: the character is trivial on
  `U(λ)(K)`.
* `BialgHom.isSmoothCharacter_parabolicModulusChar`: the character is smooth.
* `BialgHom.sq_parabolicModulusChar_of_sq_eq`: the character for a square root of `q` is a
  square root of `δ_P`.
* `BialgHom.val_parabolicModulusChar_eq_normalizedAbsoluteValue`: over a division semiring, `δ_P(p)`
  is `|det(Ad(p) | Lie U(λ))|`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open ValuativeRel TauCeti TauCeti.Cocharacter TauCeti.PointTopology
open scoped ENNReal NNReal

universe u

namespace BialgHom

variable {K H : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H] (l : H →ₐc[K] LaurentPolynomial K)
  [Algebra.Smooth K (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]

/-- **The conjugation modulus of the dynamic unipotent subgroup is the absolute value of the
determinant of the adjoint action**: a rational point `p` of the dynamic parabolic `P(λ)` scales
Haar measure on `U(λ)(K)` by `|det(Ad(p) | Lie U(λ))|` under conjugation. -/
theorem conjModulus_unipotent (p : parabolic K l) :
    (unipotent K l).conjModulus (Subgroup.inclusion parabolic_le_normalizer_unipotent p) =
      normalizedAbsoluteValue K (l.unipotentAdjointDet p : Kˣ) := by
  rw [unipotentAdjointDet_apply]
  exact l.unipotentDefiningHopfIdeal.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet
    (quotientPointsSubgroup_unipotentDefiningHopfIdeal l).symm _ _

/-- The conjugation modulus of the dynamic unipotent subgroup is `q ^ (-v(det(Ad(p) | Lie U(λ))))`,
for `q` the order of the residue field. -/
theorem conjModulus_unipotent_eq_zpow (p : parabolic K l) :
    (unipotent K l).conjModulus (Subgroup.inclusion parabolic_le_normalizer_unipotent p) =
      (Nat.card 𝓀[K] : ℚ≥0) ^ (-(normalizedValuation K (l.unipotentAdjointDet p)).toAdd) := by
  rw [conjModulus_unipotent, normalizedAbsoluteValue_coe]

open MeasureTheory MeasureTheory.Measure in
/-- **Change of variables for conjugation on a dynamic unipotent subgroup.** For `p ∈ P(λ)(K)`, the
substitution `n ↦ p n p⁻¹` multiplies integrals over `U(λ)(K)` by `|det(Ad(p) | Lie U(λ))|⁻¹`. -/
theorem lintegral_unipotent_conj [MeasurableSpace (unipotent K l)] [BorelSpace (unipotent K l)]
    (lam : Measure (unipotent K l)) [lam.IsHaarMeasure] (p : parabolic K l)
    (f : WithConv (H →ₐ[K] K) → ℝ≥0∞) :
    ∫⁻ n : unipotent K l, f (p * n * (p : WithConv (H →ₐ[K] K))⁻¹) ∂lam =
      ((normalizedAbsoluteValue K (l.unipotentAdjointDet p : Kˣ) : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ∫⁻ n : unipotent K l, f n ∂lam := by
  have : SecondCountableTopology (unipotent K l) := by
    rw [← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
    exact (PointTopology.quotientPointsSubgroupContinuousMulEquiv K (.of K H)
      l.unipotentDefiningHopfIdeal).symm.toHomeomorph.secondCountableTopology
  let g := Subgroup.inclusion parabolic_le_normalizer_unipotent p
  have h := mulEquivHaarChar_mul_lintegral_comp lam ((unipotent K l).normalizerConj g) fun n ↦ f n
  have h0 := mulEquivHaarChar_pos ((unipotent K l).normalizerConj g)
  rw [← h, ← l.conjModulus_unipotent p, ← mulEquivHaarChar_normalizerConj_eq_conjModulus,
    ENNReal.inv_mul_cancel_left (by exact_mod_cast h0.ne') ENNReal.coe_ne_top]
  simp [g]

open MeasureTheory.Measure in
/-- **The points of a dynamic unipotent subgroup are a unimodular group.** -/
theorem modularCharacter_unipotent_eq_one :
    (modularCharacter : unipotent K l →* ℝ≥0) = 1 := by
  borelize ↥(unipotent K l)
  ext u : 1
  let p : parabolic K l := ⟨u, unipotent_le_parabolic u.property⟩
  have h : (unipotent K l).normalizerConj (Subgroup.inclusion parabolic_le_normalizer_unipotent p) =
      ContinuousAut.conj u := by
    ext v : 2
    simp [p]
  rw [← MeasureTheory.mulEquivHaarChar_conj, ← h, mulEquivHaarChar_normalizerConj_eq_conjModulus,
    conjModulus_unipotent, l.unipotentAdjointDet_eq_one_of_mem_unipotent u.property]
  simp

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
    l.parabolicModulusChar u =
      (unipotent K l).modulusChar parabolic_le_normalizer_unipotent
        (one_lt_natCard_residueField (K := K) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unipotent_eq_zpow l p⟩) u :=
  (rfl)

/-- The modulus character for `u` sends `p` to `u ^ (-v(det(Ad(p) | Lie U(λ))))`. -/
theorem parabolicModulusChar_apply (u : Aˣ) (p : parabolic K l) :
    l.parabolicModulusChar u p =
      u ^ (-(normalizedValuation K (l.unipotentAdjointDet p)).toAdd) :=
  Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ u (conjModulus_unipotent_eq_zpow l p)

/-- The character for `1` is trivial. -/
@[simp]
theorem parabolicModulusChar_one : l.parabolicModulusChar (1 : Aˣ) = 1 :=
  Subgroup.modulusChar_one _ _ _

/-- The modulus character is trivial on the dynamic unipotent subgroup. -/
theorem parabolicModulusChar_eq_one_of_mem_unipotent (u : Aˣ) {p : parabolic K l}
    (hp : (p : WithConv (H →ₐ[K] K)) ∈ unipotent K l) : l.parabolicModulusChar u p = 1 := by
  rw [parabolicModulusChar_apply, l.unipotentAdjointDet_eq_one_of_mem_unipotent hp, map_one,
    toAdd_one, neg_zero, zpow_zero]

/-- The modulus character is trivial if `U(λ)(K)` is. For a reductive group this is the case if
`P(λ)` is the whole group, by `TauCeti.reductiveCommHopfAlgProperty.unipotent_eq_bot`. -/
theorem parabolicModulusChar_eq_one_of_unipotent_eq_bot (h : unipotent K l = ⊥) (u : Aˣ) :
    l.parabolicModulusChar u = 1 := by
  have : Subsingleton (unipotent K l) := by rw [h]; infer_instance
  exact MonoidHom.ext fun p ↦ Subgroup.modulusChar_apply_eq_one _ _ _ u <| by
    rw [Subgroup.conjModulus_apply, ContinuousAut.modulus_apply_eq_one_of_compactSpace]

/-- **The modulus character of a dynamic parabolic subgroup is smooth**: its kernel is open. -/
theorem isSmoothCharacter_parabolicModulusChar (u : Aˣ) :
    IsSmoothCharacter (l.parabolicModulusChar u) :=
  Subgroup.isSmoothCharacter_modulusChar _ _ _ u

/-- Changing coefficients along `f` replaces `u` by `f u`. -/
theorem unitsMap_comp_parabolicModulusChar {B : Type*} [Monoid B] (f : A →* B) (u : Aˣ) :
    (Units.map f).comp (l.parabolicModulusChar u) = l.parabolicModulusChar (Units.map f u) :=
  Subgroup.unitsMap_comp_modulusChar _ _ _ f u

end Monoid

section CommMonoid

variable {A : Type*} [CommMonoid A]

/-- The modulus character is multiplicative in the unit `u`. -/
@[simp]
theorem parabolicModulusChar_mul (u v : Aˣ) :
    l.parabolicModulusChar (u * v) = l.parabolicModulusChar u * l.parabolicModulusChar v :=
  Subgroup.modulusChar_mul _ _ _ u v

/-- The character for `u⁻¹` is the inverse of the character for `u`. For a square root `u` of `q`
this is `δ_P^{-1/2}`. -/
@[simp]
theorem parabolicModulusChar_inv (u : Aˣ) :
    l.parabolicModulusChar u⁻¹ = (l.parabolicModulusChar u)⁻¹ :=
  Subgroup.modulusChar_inv _ _ _ u

/-- The character for `u ^ n` is the `n`-th power of the character for `u`. -/
@[simp]
theorem parabolicModulusChar_pow (u : Aˣ) (n : ℕ) :
    l.parabolicModulusChar (u ^ n) = l.parabolicModulusChar u ^ n :=
  Subgroup.modulusChar_pow _ _ _ u n

/-- **The square root of the modulus character of a dynamic parabolic subgroup.** If `r` is a square
root of `u`, the character for `r` is a square root of the character for `u`. For `u = q` this is
`(δ_P^{1/2})² = δ_P`. -/
theorem sq_parabolicModulusChar_of_sq_eq {r u : Aˣ} (hr : r ^ 2 = u) :
    l.parabolicModulusChar r ^ 2 = l.parabolicModulusChar u :=
  Subgroup.sq_modulusChar_of_sq_eq _ _ _ hr

end CommMonoid

/-- Over a division semiring, the modulus character for `u = q` is `|det(Ad(p) | Lie U(λ))|`. -/
theorem val_parabolicModulusChar_eq_normalizedAbsoluteValue {F : Type*} [DivisionSemiring F]
    {u : Fˣ} (hu : (u : F) = Nat.card 𝓀[K]) (p : parabolic K l) :
    (l.parabolicModulusChar u p : F) =
      (normalizedAbsoluteValue K (l.unipotentAdjointDet p : Kˣ) : F) :=
  (Subgroup.val_modulusChar_eq_conjModulus _ _ _ hu p).trans <|
    congrArg _ (conjModulus_unipotent l p)

end BialgHom
