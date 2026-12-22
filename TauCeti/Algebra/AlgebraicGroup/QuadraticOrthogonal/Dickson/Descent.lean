/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.FaithfullyFlatDescent
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Congruence.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# The Dickson invariant of a quadratic form that splits after a faithfully flat extension

Let `R` be a commutative ring, `n ≥ 1` and `q` a quadratic form on `R^{2n}`. A matrix
`P ∈ GL_{2n}(A)` over an `R`-algebra `A` *splits* `q` when it carries `q_A` to the standard split
form `q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` (`TauCeti.QuadraticOrthogonal.IsSplitting`), and `q` is
*flat-locally split* when such a `P` exists over a faithfully flat `R`-algebra
(`TauCeti.QuadraticOrthogonal.IsFlatLocallySplit`). This file constructs the Dickson invariant
```text
D_q : O(q) → ℤ/2ℤ
```
of the orthogonal group scheme of a flat-locally split form, by descent from that of the split form
(`TauCeti.QuadraticOrthogonal.splitDicksonMap`).

If `P` splits `q` over `A`, a point `g` of `O(q)` with values in `A` gives the point `P g P⁻¹` of
`O(q_{2n})`, which has a Dickson invariant. A second matrix splitting `q` over `A` differs from `P`
by a point of `O(q_{2n})`, so it changes `P g P⁻¹` by a conjugation, and the Dickson invariant is a
homomorphism to a commutative group. Hence the Dickson invariant of `P g P⁻¹` does not depend on
`P`. For arbitrary `A` it is therefore defined over the faithfully flat `A`-algebra `A ⊗[R] S`,
where `q` splits, and its two pullbacks to the double tensor product agree, so it descends to `A`.

Nothing is assumed of `2`. A binary form `a x² + b x y + c y²` with `a` and `b² - 4ac` units is
flat-locally split, whether or not it is isotropic over `R`: it splits over the free algebra
obtained by adjoining a root of `a t² + b t + c`
(`TauCeti.QuadraticOrthogonal.isFlatLocallySplit_of_isUnit_discrim`).

## Main definitions

* `TauCeti.QuadraticOrthogonal.IsSplitting`, `TauCeti.QuadraticOrthogonal.IsFlatLocallySplit`.
* `TauCeti.QuadraticOrthogonal.splitConj`: conjugation by a matrix splitting `q` over `A`, from the
  `A`-points of `O(q)` to those of `O(q_{2n})`.
* `TauCeti.QuadraticOrthogonal.dicksonMap`: the coordinate morphism `O(ℤ/2ℤ) ⟶ O(O(q))` of the
  Dickson invariant.

## Main results

* `TauCeti.QuadraticOrthogonal.mapDomain_dicksonMap_eq_splitConj`: over every `R`-algebra `A` over
  which some `P` splits `q`, the invariant `D_q(g)` is the Dickson invariant of `P g P⁻¹`.
* `TauCeti.QuadraticOrthogonal.eq_dicksonMap_of_forall_splitConj`: this property characterizes
  `D_q`.
* `TauCeti.QuadraticOrthogonal.dicksonMap_splitForm`: for the split form it is `splitDicksonMap`.
* `TauCeti.QuadraticOrthogonal.det_eq_one_sub_two_mul_dicksonMap_delta`: `det = (-1)^{D_q}`.
* `TauCeti.QuadraticOrthogonal.exists_mapDomain_dicksonMap_eq_mapValue`: `D_q` is surjective
  locally for the faithfully flat topology.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the Dickson invariant of a
  nondegenerate quadratic space of even rank.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (baseChangeForm baseChangeForm_map_mulVec baseChangeForm_baseChangeForm)
open TauCeti.QuadraticForm (splitForm baseChangeForm_splitForm)
open scoped TensorProduct

namespace TauCeti.QuadraticOrthogonal

universe u v w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

/-! ### Splittings -/

section Splitting

variable {R : Type u} [CommRing R] {n : ℕ} (q : QuadraticForm R (Fin (2 * n) → R))

/-- **A splitting of `q` over an `R`-algebra `A`**: an invertible matrix `P` over `A` which carries
`q_A` to the standard split form, `q_{2n}(P x) = q_A(x)`. -/
def IsSplitting {A : Type w} [CommRing A] [Algebra R A] (P : GL (Fin (2 * n)) A) : Prop :=
  ∀ x, splitForm A (2 * n) ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) = baseChangeForm q A x

/-- **A quadratic form is flat-locally split** when it is isometric to the standard split form over
some faithfully flat algebra. -/
def IsFlatLocallySplit : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (P : GL (Fin (2 * n)) S),
    Module.FaithfullyFlat R S ∧ IsSplitting q P

variable {q} {A : Type w} [CommRing A] [Algebra R A]

/-- Unfolding `TauCeti.QuadraticOrthogonal.IsSplitting`. -/
theorem isSplitting_iff {P : GL (Fin (2 * n)) A} :
    IsSplitting q P ↔ ∀ x, splitForm A (2 * n) ((P : Matrix (Fin (2 * n)) (Fin (2 * n)) A) *ᵥ x) =
      baseChangeForm q A x :=
  Iff.rfl

/-- Unfolding `TauCeti.QuadraticOrthogonal.IsFlatLocallySplit`. -/
theorem isFlatLocallySplit_iff :
    IsFlatLocallySplit q ↔ ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (P : GL (Fin (2 * n)) S), Module.FaithfullyFlat R S ∧ IsSplitting q P :=
  Iff.rfl

/-- A form split over a faithfully flat algebra is flat-locally split. -/
theorem IsSplitting.isFlatLocallySplit {S : Type u} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {P : GL (Fin (2 * n)) S} (hP : IsSplitting q P) :
    IsFlatLocallySplit q :=
  ⟨S, inferInstance, inferInstance, P, inferInstance, hP⟩

/-- A splitting over `A` gives one over every algebra receiving a map from `A`. -/
theorem IsSplitting.map {B : Type*} [CommRing B] [Algebra R B] {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (φ : A →ₐ[R] B) :
    IsSplitting q (GeneralLinearGroup.map (φ : A →+* B) P) := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  intro x
  have h := baseChangeForm_map_mulVec hP B x
  rwa [baseChangeForm_baseChangeForm, baseChangeForm_splitForm] at h

/-- The identity matrix splits the split form. -/
theorem isSplitting_one : IsSplitting (splitForm R (2 * n)) (1 : GL (Fin (2 * n)) A) := fun x ↦ by
  rw [Units.val_one, one_mulVec, baseChangeForm_splitForm]

/-- The split form is flat-locally split. -/
theorem isFlatLocallySplit_splitForm : IsFlatLocallySplit (splitForm R (2 * n)) :=
  (isSplitting_one (A := R)).isFlatLocallySplit

/-- **Being flat-locally split is stable under base change.** -/
theorem IsFlatLocallySplit.baseChange (hq : IsFlatLocallySplit q) (S : Type u) [CommRing S]
    [Algebra R S] : IsFlatLocallySplit (baseChangeForm q S) := by
  obtain ⟨T, _, _, P, _, hP⟩ := hq
  obtain ⟨P', h⟩ : ∃ P' : GL (Fin (2 * n)) (S ⊗[R] T), IsSplitting q P' :=
    ⟨_, hP.map (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := T))⟩
  refine ⟨S ⊗[R] T, inferInstance, inferInstance, P', inferInstance, isSplitting_iff.mpr fun x ↦ ?_⟩
  rw [baseChangeForm_baseChangeForm]
  exact h x

/-- A binary form over an algebra, in terms of its coefficients. -/
private theorem baseChangeForm_two_mul_one_apply (q : QuadraticForm R (Fin (2 * 1) → R))
    (x : Fin (2 * 1) → A) :
    baseChangeForm q A x = algebraMap R A (q (Pi.single 0 1)) * x 0 ^ 2 +
      algebraMap R A (QuadraticMap.polar q (Pi.single 0 1) (Pi.single 1 1)) * (x 0 * x 1) +
        algebraMap R A (q (Pi.single 1 1)) * x 1 ^ 2 := by
  rw [QuadraticForm.baseChangeForm_apply]
  simp only [dotProduct, Nat.reduceMul, mulVec, map_apply, QuadraticForm.coefficientMatrix_apply,
    Pi.basisFun_apply, Fin.sum_univ_two, Fin.isValue, not_lt_zero, ↓reduceIte, Fin.lt_one_iff,
    Nat.reduceAdd, zero_ne_one, one_ne_zero, map_zero, zero_mul, zero_add]
  ring

/-- **Nondegenerate binary forms are flat-locally split**: a form `a x² + b x y + c y²` for which
`a` and the discriminant `b² - 4ac` are units splits over the free `R`-algebra of rank two
obtained by adjoining a root of `a t² + b t + c`. -/
theorem isFlatLocallySplit_of_isUnit_discrim {q : QuadraticForm R (Fin (2 * 1) → R)}
    (ha : IsUnit (q (Pi.single 0 1)))
    (hd : IsUnit (QuadraticMap.polar q (Pi.single 0 1) (Pi.single 1 1) ^ 2 -
      4 * q (Pi.single 0 1) * q (Pi.single 1 1))) :
    IsFlatLocallySplit q := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact IsSplitting.isFlatLocallySplit (S := R) (P := 1) fun x ↦ Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := ha
  rw [← hu] at hd
  set b := QuadraticMap.polar q (Pi.single 0 1) (Pi.single 1 1)
  set c := q (Pi.single 1 1)
  obtain ⟨v, huv⟩ : ∃ v : R, u * v = 1 := ⟨_, u.mul_inv⟩
  -- the form is `u (x - t y) (x - t' y)` for `t`, `t'` the roots of `t² + v b t + v c`
  let f : Polynomial R := .X ^ 2 + .C (v * b) * .X + .C (v * c)
  have hf : f.Monic := by
    change (Polynomial.X ^ 2 + Polynomial.C (v * b) * Polynomial.X + Polynomial.C (v * c)).Monic
    monicity!
  have hdeg : f.natDegree = 2 := by
    change (Polynomial.X ^ 2 + Polynomial.C (v * b) * Polynomial.X +
      Polynomial.C (v * c)).natDegree = 2
    compute_degree!
  have := hf.free_adjoinRoot
  have : Nontrivial (AdjoinRoot f) := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
  let S := AdjoinRoot f
  let t : S := AdjoinRoot.root f
  let κ : R →+* S := algebraMap R S
  have ht : t ^ 2 + κ v * κ b * t + κ v * κ c = 0 := by
    have h := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul] at h
    exact h
  have huv' : κ u * κ v = 1 := by rw [← map_mul, huv, map_one]
  let M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) S := !![κ u, -(κ u * t); 1, t + κ v * κ b]
  have hM : IsUnit M.det := by
    have hdet : M.det ^ 2 = κ (b ^ 2 - 4 * u * c) := by
      change (!![κ u, -(κ u * t); 1, t + κ v * κ b] : Matrix (Fin 2) (Fin 2) S).det ^ 2 = _
      rw [Matrix.det_fin_two_of]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      linear_combination 4 * κ u ^ 2 * ht + (κ u * κ v * κ b ^ 2 + κ b ^ 2 - 4 * κ u * κ c) * huv'
    rw [← isUnit_pow_iff two_ne_zero, hdet]
    exact hd.map κ
  refine IsSplitting.isFlatLocallySplit (S := S) (P := M.nonsingInvUnit hM) fun x ↦ ?_
  have hsplit : splitForm S (2 * 1) (M *ᵥ x) = (M *ᵥ x) 0 * (M *ᵥ x) 1 := by
    exact DFunLike.congr_fun (TauCeti.QuadraticForm.splitForm_two S) (M *ᵥ x)
  have h0 : (M *ᵥ x) 0 = κ u * x 0 - κ u * t * x 1 := by
    simp [M, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have h1 : (M *ᵥ x) 1 = x 0 + (t + κ v * κ b) * x 1 := by
    simp [M, mulVec, dotProduct, Fin.sum_univ_two]
  refine hsplit.trans ?_
  rw [h0, h1, baseChangeForm_two_mul_one_apply, ← hu]
  linear_combination -(κ u * x 1 ^ 2) * ht + (κ b * (x 0 * x 1) + κ c * x 1 ^ 2) * huv'

/-- Two splittings of `q` over `A` differ by a point of the split orthogonal group. -/
private theorem IsSplitting.mul_inv_mem {P P' : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (hP' : IsSplitting q P') :
    P' * P⁻¹ ∈ pointsSubgroup R (2 * n) (splitForm R (2 * n)) A := by
  rw [mem_pointsSubgroup_iff]
  intro x
  rw [baseChangeForm_splitForm, Units.val_mul, ← mulVec_mulVec, hP', ← hP, mulVec_mulVec,
    Units.mul_inv, one_mulVec]

/-- Conjugation by a splitting, on matrices. -/
private noncomputable def conjSubgroup {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    pointsSubgroup R (2 * n) q A →* pointsSubgroup R (2 * n) (splitForm R (2 * n)) A :=
  ((MulAut.conj P).toMonoidHom.comp (pointsSubgroup R (2 * n) q A).subtype).codRestrict _ fun g ↦
    (conj_mem_pointsSubgroup_iff P (fun x ↦ by rw [baseChangeForm_splitForm, hP]) _).mpr g.property

/-- **Conjugation by a splitting**: if `P` splits `q` over `A`, then `g ↦ P g P⁻¹` carries the
`A`-points of `O(q)` to those of the split orthogonal group `O(q_{2n})`. -/
noncomputable def splitConj {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (CommAlgCat.of R A) :=
  (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).symm.toMonoidHom.comp
    ((conjSubgroup hP).comp (pointsMulEquiv R (2 * n) q A).toMonoidHom)

/-- The matrix of `splitConj hP p` is `P g P⁻¹`, for `g` the matrix of `p`. -/
@[simp]
theorem coe_pointsMulEquiv_splitConj {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A (splitConj hP p) : GL (Fin (2 * n)) A) =
      P * pointsMulEquiv R (2 * n) q A p * P⁻¹ := by
  rw [splitConj, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    MulEquiv.apply_symm_apply]
  rfl

/-- Conjugation by a splitting is natural in the value algebra. -/
theorem mapValue_splitConj {B : Type*} [CommRing B] [Algebra R B] {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) φ
        (splitConj hP p) =
      splitConj (hP.map φ) (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p) := by
  refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) B).injective (Subtype.ext ?_)
  rw [coe_pointsMulEquiv_mapValue, coe_pointsMulEquiv_splitConj, coe_pointsMulEquiv_splitConj,
    coe_pointsMulEquiv_mapValue, map_mul, map_mul, map_inv]

end Splitting

/-! ### The Dickson invariant over an algebra which splits the form -/

section Local

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  {A : Type w} [CommRing A] [Algebra R A]

/-- The coordinate Hopf algebra of the constant group `ℤ/2ℤ`. -/
local notation3 "ℤ₂" => ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))

/-- The points of `ℤ/2ℤ` commute. -/
private theorem zmodTwo_mul_comm (x y : WithConv (ℤ₂ →ₐ[R] A)) : x * y = y * x := by
  apply (ConstantGroup.zmodTwoPointsEquiv R).injective
  refine Subtype.ext ?_
  rw [ConstantGroup.coe_zmodTwoPointsEquiv_mul, ConstantGroup.coe_zmodTwoPointsEquiv_mul]
  ring

/-- The Dickson invariant of `P g P⁻¹`, for a splitting `P` of `q` over `A`. -/
private noncomputable def localDickson {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A) →* WithConv (ℤ₂ →ₐ[R] A) :=
  (BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom).comp (splitConj hP)

private theorem localDickson_apply {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    localDickson hP p = BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom (splitConj hP p) :=
  rfl

/-- **Conjugation invariance**: the Dickson invariant of `P g P⁻¹` does not depend on the splitting
`P`. -/
private theorem localDickson_congr {P P' : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (hP' : IsSplitting q P') (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    localDickson hP p = localDickson hP' p := by
  -- `P' g P'⁻¹` is the conjugate of `P g P⁻¹` by the point `P' P⁻¹` of `O(q_{2n})`
  set s := (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).symm ⟨P' * P⁻¹, hP.mul_inv_mem hP'⟩
  have hs : splitConj hP' p * s = s * splitConj hP p := by
    refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective (Subtype.ext ?_)
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_pointsMulEquiv_splitConj,
      coe_pointsMulEquiv_splitConj, MulEquiv.apply_symm_apply]
    group
  set D := BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom
  have hD : D (splitConj hP' p) * D s = D (splitConj hP p) * D s := by
    rw [← map_mul, hs, map_mul, zmodTwo_mul_comm]
  have hs' : D s * D s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc D (splitConj hP p) = D (splitConj hP p) * D s * D s⁻¹ := by rw [mul_assoc, hs', mul_one]
    _ = D (splitConj hP' p) := by rw [← hD, mul_assoc, hs', mul_one]

private theorem mapValue_localDickson {B : Type*} [CommRing B] [Algebra R B]
    {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) (φ : A →ₐ[R] B)
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    AlgHom.mapValue (H := ℤ₂) φ (localDickson hP p) =
      localDickson (hP.map φ) (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p) := by
  rw [localDickson_apply, localDickson_apply, ← mapValue_splitConj hP]
  refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.mapDomain_apply_apply,
    BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]

/-! ### Descent -/

variable (hq : IsFlatLocallySplit q)

/-- A faithfully flat `R`-algebra over which `q` splits. -/
private abbrev Cover : Type u := hq.choose

private noncomputable instance : CommRing (Cover hq) := hq.choose_spec.choose

private noncomputable instance : Algebra R (Cover hq) := hq.choose_spec.choose_spec.choose

private instance : Module.FaithfullyFlat R (Cover hq) :=
  hq.choose_spec.choose_spec.choose_spec.choose_spec.1

omit [NeZero n] in
variable (A) in
/-- A splitting of `q` over the scalar extension of the cover to `A`. -/
private theorem exists_isSplitting_cover :
    ∃ P : GL (Fin (2 * n)) (A ⊗[R] Cover hq), IsSplitting q P :=
  ⟨_, IsSplitting.map hq.choose_spec.choose_spec.choose_spec.choose_spec.2
    Algebra.TensorProduct.includeRight⟩

variable (A) in
/-- The Dickson invariant of an `A`-point of `O(q)`, over the cover of `A`. -/
private noncomputable def coverDickson :
    WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A) →*
      WithConv (ℤ₂ →ₐ[R] A ⊗[R] Cover hq) :=
  (localDickson (exists_isSplitting_cover A hq).choose_spec).comp
    (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q)
      (IsScalarTower.toAlgHom R A (A ⊗[R] Cover hq)))

/-- The invariant over the cover satisfies the descent condition. -/
private theorem coverDickson_mem (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    coverDickson A hq p ∈
      AlgHom.descentSubgroup (R := R) (H := ℤ₂) A (A ⊗[R] Cover hq) := by
  rw [AlgHom.mem_descentSubgroup_iff_apply]
  set B := A ⊗[R] Cover hq
  let l : B →ₐ[R] B ⊗[A] B :=
    (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars R
  let r : B →ₐ[R] B ⊗[A] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars R
  have hlr : l.comp (IsScalarTower.toAlgHom R A B) = r.comp (IsScalarTower.toAlgHom R A B) := by
    ext a
    exact ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).commutes a).trans
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).commutes a).symm
  have h : AlgHom.mapValue (H := ℤ₂) l (coverDickson A hq p) =
      AlgHom.mapValue (H := ℤ₂) r (coverDickson A hq p) := by
    rw [coverDickson, MonoidHom.comp_apply, mapValue_localDickson, mapValue_localDickson,
      AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue, hlr]
    exact localDickson_congr _ _ _
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at h
  exact fun x ↦ DFunLike.congr_fun (WithConv.toConv_injective h) x

variable (A) in
/-- The Dickson invariant on the points of `O(q)` with values in `A`. -/
private noncomputable def dicksonPointsHom :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R ℤ₂) (CommAlgCat.of R A) :=
  (AlgHom.faithfullyFlatDescentMulEquiv (R := R) (H := ℤ₂) A
      (A ⊗[R] Cover hq)).symm.toMonoidHom.comp
    ((coverDickson A hq).codRestrict _ (coverDickson_mem hq))

private theorem mapValue_dicksonPointsHom_cover
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    AlgHom.mapValue (H := ℤ₂) (IsScalarTower.toAlgHom R A (A ⊗[R] Cover hq))
      (dicksonPointsHom A hq p) = coverDickson A hq p := by
  have h := congrArg Subtype.val ((AlgHom.faithfullyFlatDescentMulEquiv (R := R) (H := ℤ₂) A
    (A ⊗[R] Cover hq)).apply_symm_apply ⟨coverDickson A hq p, coverDickson_mem hq p⟩)
  rw [AlgHom.faithfullyFlatDescentMulEquiv_apply] at h
  exact h

omit [NeZero n] in
/-- A point of `ℤ/2ℤ` with values in `A` is determined by its scalar extension to the cover. -/
private theorem mapValue_cover_injective :
    Function.Injective (AlgHom.mapValue (H := ℤ₂)
      (IsScalarTower.toAlgHom R A (A ⊗[R] Cover hq))) :=
  AlgHom.mapValue_injective (FaithfulSMul.algebraMap_injective A (A ⊗[R] Cover hq))

/-- Over an algebra which splits `q`, the descended invariant is that of `P g P⁻¹`. -/
private theorem dicksonPointsHom_eq_localDickson {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    dicksonPointsHom A hq p = localDickson hP p := by
  apply mapValue_cover_injective hq
  rw [mapValue_dicksonPointsHom_cover, mapValue_localDickson, coverDickson, MonoidHom.comp_apply]
  exact localDickson_congr _ _ _

private theorem mapValue_dicksonPointsHom {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    AlgHom.mapValue (H := ℤ₂) φ (dicksonPointsHom A hq p) =
      dicksonPointsHom B hq (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p) := by
  apply mapValue_cover_injective hq
  let ψ : A ⊗[R] Cover hq →ₐ[R] B ⊗[R] Cover hq := Algebra.TensorProduct.map φ (AlgHom.id R _)
  have hψ : (IsScalarTower.toAlgHom R B (B ⊗[R] Cover hq)).comp φ =
      ψ.comp (IsScalarTower.toAlgHom R A (A ⊗[R] Cover hq)) := by
    ext a
    simp [ψ, Algebra.TensorProduct.algebraMap_apply]
  rw [mapValue_dicksonPointsHom_cover, AlgHom.mapValue_mapValue, hψ, ← AlgHom.mapValue_mapValue,
    mapValue_dicksonPointsHom_cover, coverDickson, coverDickson, MonoidHom.comp_apply,
    MonoidHom.comp_apply, mapValue_localDickson, AlgHom.mapValue_mapValue, ← hψ,
    ← AlgHom.mapValue_mapValue]
  exact localDickson_congr _ _ _

/-- The Dickson invariant, naturally on the functor of points of `O(q)`. -/
private noncomputable def dicksonPointsMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := coordinateHopfAlgebra R (2 * n) q) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := _root_.CommHopfAlgCat.of R ℤ₂) where
  app A := GrpCat.ofHom (dicksonPointsHom A hq)
  naturality {A B} f := by
    ext p
    -- Evaluate categorical composition before rewriting the functor's action on points.
    change dicksonPointsHom B hq ((HopfAlgebra.pointsFunctor.map f) p) =
      (HopfAlgebra.pointsFunctor.map f) (dicksonPointsHom A hq p)
    exact (congrArg (dicksonPointsHom B hq) (HopfAlgebra.pointsFunctor_map_eq_mapValue f p)).trans
      ((mapValue_dicksonPointsHom hq f.hom p).symm.trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f (dicksonPointsHom A hq p)).symm)

private theorem dicksonPointsMap_app_apply (A : CommAlgCat.{u} R)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) A) :
    (dicksonPointsMap hq).app A p = dicksonPointsHom A hq p :=
  -- The source of the component is `HopfAlgebra.pointsFunctor.obj A` rather than a `GrpCat.of`,
  -- so the component has to be unfolded by elaboration.
  GrpCat.ofHom_apply _ _

/-- **The Dickson invariant of the orthogonal group scheme of a flat-locally split form `q`** of
rank `2n ≥ 2`: the coordinate morphism `O(ℤ/2ℤ) ⟶ O(O(q))` of the homomorphism of group schemes
`D_q : O(q) → ℤ/2ℤ` descended from that of the split form. Over an algebra over which `P`
splits `q`, it is the Dickson invariant of `P g P⁻¹`
(`TauCeti.QuadraticOrthogonal.mapDomain_dicksonMap_eq_splitConj`). -/
noncomputable def dicksonMap :
    _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra R (2 * n) q :=
  CommHopfAlgCat.homOfPointsMap (dicksonPointsMap hq)

private theorem mapDomain_dicksonMap
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p = dicksonPointsHom A hq p := by
  have hp : (CommHopfAlgCat.Hom.mapPointsFunctor (dicksonMap hq)).app (CommAlgCat.of R A) p =
      dicksonPointsHom A hq (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) p.ofConv
        (toConv (AlgHom.id R _))) := by
    rw [dicksonMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
      dicksonPointsMap_app_apply, mapValue_dicksonPointsHom]
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv] at hp
  exact hp

/-- **The Dickson invariant over an algebra which splits `q`**: if `P` splits `q` over `A`, then
`D_q(g)` is the Dickson invariant of the point `P g P⁻¹` of the split orthogonal group, for every
`A`-point `g` of `O(q)`. -/
theorem mapDomain_dicksonMap_eq_splitConj {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p =
      BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom (splitConj hP p) := by
  rw [mapDomain_dicksonMap, dicksonPointsHom_eq_localDickson hq hP, localDickson_apply]

/-- **The Dickson invariant as an idempotent**: over an algebra over which `P` splits `q`, the
indicator function of the nontrivial element of `ℤ/2ℤ` pulls back along `D_q` to the Dickson
invariant of the orthogonal automorphism `P g P⁻¹` of the split even space. -/
theorem dicksonMap_delta_eq_splitEvenDickson {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      splitEvenDickson (splitPointsMulEquiv R n A (splitConj hP p)) := by
  rw [← splitDicksonMap_delta, ← BialgHom.mapDomain_apply_apply, ← BialgHom.mapDomain_apply_apply,
    mapDomain_dicksonMap_eq_splitConj hq hP]

/-- **Characterization of the Dickson invariant**: `D_q` is the only homomorphism `O(q) → ℤ/2ℤ`
whose value on a point `g`, over any algebra over which some `P` splits `q`, is the Dickson
invariant of `P g P⁻¹`. In particular `D_q` does not depend on the cover used to define it. -/
theorem eq_dicksonMap_of_forall_splitConj
    (φ : _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra R (2 * n) q)
    (hφ : ∀ (A : Type u) [CommRing A] [Algebra R A] (P : GL (Fin (2 * n)) A) (hP : IsSplitting q P)
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
        (CommAlgCat.of R A)),
      BialgHom.mapDomain (A := A) φ.hom p =
        BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom (splitConj hP p)) :
    φ = dicksonMap hq := by
  ext x
  -- compare the two morphisms at the generic point, after the faithfully flat extension
  let H := coordinateHopfAlgebra R (2 * n) q
  let ι : H →ₐ[R] H ⊗[R] Cover hq := IsScalarTower.toAlgHom R H _
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective H (H ⊗[R] Cover hq)
  obtain ⟨P, hP⟩ := exists_isSplitting_cover H hq
  have h := (hφ _ P hP (toConv ι)).trans (mapDomain_dicksonMap_eq_splitConj hq hP (toConv ι)).symm
  have hx := DFunLike.congr_fun (congrArg WithConv.ofConv h) x
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply] at hx
  exact hι hx

/-- For the split form, the descended Dickson invariant is
`TauCeti.QuadraticOrthogonal.splitDicksonMap`. -/
theorem dicksonMap_splitForm (h : IsFlatLocallySplit (splitForm R (2 * n))) :
    dicksonMap h = splitDicksonMap R n := by
  refine (eq_dicksonMap_of_forall_splitConj h _ fun A _ _ P hP p ↦ ?_).symm
  have h1 : splitConj (isSplitting_one (A := A)) p = p := by
    refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective (Subtype.ext ?_)
    rw [coe_pointsMulEquiv_splitConj, one_mul, inv_one, mul_one]
  rw [← localDickson_apply hP, localDickson_congr hP isSplitting_one, localDickson_apply, h1]

/-! ### Determinant, kernel and local surjectivity -/

/-- **`det = (-1)^{D_q}` on `O(q)`**: the determinant of a point `g` of `O(q)` with values in any
`R`-algebra is `1 - 2 D_q(g)`. Nothing is assumed of `2`. -/
theorem det_eq_one_sub_two_mul_dicksonMap_delta
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det =
      1 - 2 * p.ofConv
        ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) := by
  let ι : A →ₐ[R] A ⊗[R] Cover hq := IsScalarTower.toAlgHom R A _
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective A (A ⊗[R] Cover hq)
  obtain ⟨P, hP⟩ := exists_isSplitting_cover A hq
  apply hι
  have h := det_eq_one_sub_two_mul_splitDicksonMap_delta
    (splitConj hP (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) ι p))
  rw [splitDicksonMap_delta, ← dicksonMap_delta_eq_splitEvenDickson hq hP,
    coe_pointsMulEquiv_splitConj, coe_pointsMulEquiv_mapValue] at h
  rw [map_sub, map_mul, map_one, map_ofNat]
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] at h
  refine Eq.trans ?_ h
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]
  exact AlgHom.map_det ι _

/-- **When `2` is invertible, `D_q` is determined by `det`**: `D_q(g) = (1 - det g) / 2`. -/
theorem dicksonMap_delta_eq_invOf_two_mul [Invertible (2 : A)]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      ⅟2 * (1 - ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det) := by
  rw [det_eq_one_sub_two_mul_dicksonMap_delta hq]
  simp

/-- A point of `O(q)` lies in the kernel of `D_q` exactly when its Dickson invariant is `0`. -/
theorem mapDomain_dicksonMap_eq_one_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p = 1 ↔
      p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) = 0 := by
  rw [← (ConstantGroup.zmodTwoPointsEquiv R).injective.eq_iff, ← Subtype.coe_inj,
    ConstantGroup.coe_zmodTwoPointsEquiv_one, ConstantGroup.coe_zmodTwoPointsEquiv_apply,
    BialgHom.mapDomain_apply_apply]

/-- Over an algebra which splits `q`, every point of `ℤ/2ℤ` is a value of `D_q`. -/
theorem IsSplitting.mapDomain_dicksonMap_surjective {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P) :
    Function.Surjective (BialgHom.mapDomain (A := A) (dicksonMap hq).hom) := by
  intro x
  obtain ⟨y, hy⟩ := mapDomain_splitDicksonMap_surjective (n := n) x
  have hmem : P⁻¹ * pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A y * P ∈
      pointsSubgroup R (2 * n) q A := by
    rw [← conj_mem_pointsSubgroup_iff (q' := splitForm R (2 * n)) P
      (fun x ↦ by rw [baseChangeForm_splitForm, hP])]
    convert (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A y).property using 1
    group
  refine ⟨(pointsMulEquiv R (2 * n) q A).symm ⟨_, hmem⟩, ?_⟩
  rw [mapDomain_dicksonMap_eq_splitConj hq hP, ← hy]
  congr 1
  refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective (Subtype.ext ?_)
  rw [coe_pointsMulEquiv_splitConj, MulEquiv.apply_symm_apply]
  group

/-- **`D_q` is surjective for the faithfully flat topology**: every point `x` of `ℤ/2ℤ` with values
in an `R`-algebra `A` is, over some faithfully flat `A`-algebra, a value of `D_q`. -/
theorem exists_mapDomain_dicksonMap_eq_mapValue (x : WithConv (ℤ₂ →ₐ[R] A)) :
    ∃ (B : Type max u w) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra A B)
      (_ : IsScalarTower R A B) (_ : Module.FaithfullyFlat A B)
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
        (CommAlgCat.of R B)),
      BialgHom.mapDomain (A := B) (dicksonMap hq).hom p =
        AlgHom.mapValue (H := ℤ₂) (IsScalarTower.toAlgHom R A B) x := by
  obtain ⟨P, hP⟩ := exists_isSplitting_cover A hq
  obtain ⟨p, hp⟩ := hP.mapDomain_dicksonMap_surjective hq
    (AlgHom.mapValue (H := ℤ₂) (IsScalarTower.toAlgHom R A (A ⊗[R] Cover hq)) x)
  exact ⟨A ⊗[R] Cover hq, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, p, hp⟩

end Local

end TauCeti.QuadraticOrthogonal
