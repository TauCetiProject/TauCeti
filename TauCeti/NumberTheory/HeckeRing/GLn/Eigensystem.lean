/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Basic

import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import TauCeti.Algebra.Polynomial.Coeff.Basic

/-!
# Spherical Hecke eigensystems for GL(n)

A Hecke eigensystem assigns values to the spherical generators at the finite places outside
a specified exceptional set. The values of the identity and of the central generator are
respectively one and a unit. The integral Hecke polynomial uses
`TauCeti.glnHeckePolynomial` with the residue cardinality as in [Allen et al., §2.2.5][ACC+].
When these cardinalities are units in the coefficient ring, the polynomials recover the
eigensystem. Keeping the individual generator values also permits coefficients in rings
where residue cardinalities can vanish.

[ACC+]: https://doi.org/10.4007/annals.2023.197.3.2
-/

public section

open IsDedekindDomain NumberField Polynomial
open scoped Ring

namespace TauCeti

/-- A rank-`n` spherical Hecke eigensystem away from `S`, with values in `A`.
The value of the last generator is a unit since the generator is a central double coset. -/
@[ext]
structure HeckeEigensystem (F : Type*) [Field F] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : Type*) [CommRing A] where
  /-- The value of the `i`-th spherical Hecke generator at a place outside `S`. -/
  eigenvalue : {v // v ∉ S} → Fin (n + 1) → A
  /-- The value of the identity operator. -/
  eigenvalue_zero (v) : eigenvalue v 0 = 1
  /-- The value of the central operator is invertible. -/
  isUnit_eigenvalue_last (v) : IsUnit (eigenvalue v (Fin.last n))

namespace HeckeEigensystem

variable {F : Type*} [Field F] {n : ℕ} {S S' S'' : Finset (HeightOneSpectrum (𝓞 F))}
variable {A B D T : Type*} [CommRing A] [CommRing B] [CommRing D] [Semiring T]

attribute [simp] eigenvalue_zero

/-- Evaluate a family of spherical generators using a homomorphism of coefficient rings. -/
def ofRingHom (f : T →+* A) (generators : {v // v ∉ S} → Fin (n + 1) → T)
    (hzero : ∀ v, generators v 0 = 1) (hlast : ∀ v, IsUnit (generators v (Fin.last n))) :
    HeckeEigensystem F n S A where
  eigenvalue v i := f (generators v i)
  eigenvalue_zero v := by rw [hzero, map_one]
  isUnit_eigenvalue_last v := (hlast v).map f

/-- The values of an eigensystem induced by a ring homomorphism. -/
@[simp]
theorem eigenvalue_ofRingHom (f : T →+* A) (generators : {v // v ∉ S} → Fin (n + 1) → T)
    (hzero : ∀ v, generators v 0 = 1) (hlast : ∀ v, IsUnit (generators v (Fin.last n)))
    (v : {v // v ∉ S}) (i : Fin (n + 1)) :
    (ofRingHom f generators hzero hlast : HeckeEigensystem F n S A).eigenvalue v i =
      f (generators v i) := (rfl)

/-- The integral Hecke polynomial at a place outside the exceptional set. -/
noncomputable def heckePoly [NumberField F] (t : HeckeEigensystem F n S A) (v : {v // v ∉ S}) :
    A[X] :=
  glnHeckePolynomial n (v.val.asIdeal.absNorm : A) (t.eigenvalue v)

/-- The Hecke polynomial uses the residue cardinality of the good place. -/
theorem heckePoly_def [NumberField F] (t : HeckeEigensystem F n S A) (v : {v // v ∉ S}) :
    t.heckePoly v = glnHeckePolynomial n (v.val.asIdeal.absNorm : A) (t.eigenvalue v) := (rfl)

/-- The coefficient of degree `n - i` is the signed, residue-cardinality-weighted eigenvalue. -/
theorem coeff_heckePoly [NumberField F] (t : HeckeEigensystem F n S A) (v : {v // v ∉ S})
    (i : Fin (n + 1)) :
    (t.heckePoly v).coeff (n - i) =
      (-1) ^ (i : ℕ) * (v.val.asIdeal.absNorm : A) ^ (i : ℕ).choose 2 * t.eigenvalue v i :=
  coeff_glnHeckePolynomial _ _ _

/-- The coefficient of degree `n` is one, including over the zero ring. -/
@[simp]
theorem coeff_heckePoly_self [NumberField F] (t : HeckeEigensystem F n S A) (v : {v // v ∉ S}) :
    (t.heckePoly v).coeff n = 1 := by
  rw [heckePoly_def, coeff_glnHeckePolynomial_self, eigenvalue_zero]

/-- The Hecke polynomial is monic. -/
theorem monic_heckePoly [NumberField F] (t : HeckeEigensystem F n S A) (v : {v // v ∉ S}) :
    (t.heckePoly v).Monic :=
  monic_glnHeckePolynomial (t.eigenvalue_zero v)

/-- The degree bound holds even when the coefficient ring is trivial. -/
theorem natDegree_heckePoly_le [NumberField F] (t : HeckeEigensystem F n S A)
    (v : {v // v ∉ S}) : (t.heckePoly v).natDegree ≤ n := by
  rw [heckePoly_def]
  exact natDegree_glnHeckePolynomial_le _ _

/-- The Hecke polynomial has degree `n` over a nontrivial coefficient ring. -/
@[simp]
theorem natDegree_heckePoly [NumberField F] [Nontrivial A] (t : HeckeEigensystem F n S A)
    (v : {v // v ∉ S}) :
    (t.heckePoly v).natDegree = n :=
  natDegree_glnHeckePolynomial (by rw [t.eigenvalue_zero]; exact one_ne_zero)

/-- The constant coefficient records the central eigenvalue with its sign and norm factor. -/
@[simp]
theorem coeff_zero_heckePoly [NumberField F] (t : HeckeEigensystem F n S A) (v : {v // v ∉ S}) :
    (t.heckePoly v).coeff 0 =
      (-1) ^ n * (v.val.asIdeal.absNorm : A) ^ n.choose 2 * t.eigenvalue v (Fin.last n) :=
  coeff_zero_glnHeckePolynomial _ _

/-- The rank-two Hecke polynomial has determinant coefficient `qᵥ tᵥ,₂`. -/
theorem heckePoly_two [NumberField F] (t : HeckeEigensystem F 2 S A) (v : {v // v ∉ S}) :
    t.heckePoly v = X ^ 2 - C (t.eigenvalue v 1) * X +
      C ((v.val.asIdeal.absNorm : A) * t.eigenvalue v 2) := by
  rw [heckePoly_def, glnHeckePolynomial_two, eigenvalue_zero, C_1, one_mul]

/-- The constant coefficient is a unit exactly when its residue-cardinality factor is.
In ranks zero and one that factor is one. -/
theorem isUnit_coeff_zero_heckePoly_iff [NumberField F] (t : HeckeEigensystem F n S A)
    (v : {v // v ∉ S}) :
    IsUnit ((t.heckePoly v).coeff 0) ↔ IsUnit ((v.val.asIdeal.absNorm : A) ^ n.choose 2) := by
  rw [coeff_zero_heckePoly, (Commute.all _ _).isUnit_mul_iff, (Commute.all _ _).isUnit_mul_iff]
  simp [(isUnit_one.neg.pow n : IsUnit ((-1 : A) ^ n)), t.isUnit_eigenvalue_last v]

/-- When the residue cardinalities are units, the good-place polynomials determine the
spherical eigenvalues. -/
theorem heckePoly_injective [NumberField F] (hq : ∀ v : {v // v ∉ S},
    IsUnit (v.val.asIdeal.absNorm : A)) :
    Function.Injective (fun t : HeckeEigensystem F n S A ↦ t.heckePoly) := by
  intro t u h
  ext v i
  exact ((hq v).pow _).mul_left_cancel
    (pow_choose_two_mul_eq_of_glnHeckePolynomial_eq (congrFun h v) i)

/-- If the residue cardinalities are units, an eigensystem is equivalent to a family of
polynomials with degree bounded by `n`, coefficient one at `n`, and unit constant coefficient.
The degree-bound formulation includes the zero ring. -/
noncomputable def equivHeckePoly [NumberField F]
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) :
    HeckeEigensystem F n S A ≃
      ({v // v ∉ S} → {p : A[X] // p.natDegree ≤ n ∧ p.coeff n = 1 ∧ IsUnit (p.coeff 0)}) := by
  let weight (v : {v // v ∉ S}) (i : Fin (n + 1)) : A :=
    (-1) ^ (i : ℕ) * (v.val.asIdeal.absNorm : A) ^ (i : ℕ).choose 2
  have hweight (v i) : IsUnit (weight v i) := (isUnit_one.neg.pow _).mul ((hq v).pow _)
  refine Equiv.ofBijective (fun t v ↦ ⟨t.heckePoly v,
    t.natDegree_heckePoly_le v, t.coeff_heckePoly_self v,
    (t.isUnit_coeff_zero_heckePoly_iff v).2 ((hq v).pow _)⟩) ⟨?_, ?_⟩
  · intro t u h
    exact heckePoly_injective hq (funext fun v ↦ congrArg Subtype.val (congrFun h v))
  · intro p
    let t : HeckeEigensystem F n S A :=
      { eigenvalue := fun v i ↦ (weight v i)⁻¹ʳ * (p v).val.coeff (n - i)
        eigenvalue_zero := fun v ↦ by simpa [weight] using (p v).property.2.1
        isUnit_eigenvalue_last := fun v ↦ by
          simpa only [Fin.val_last, Nat.sub_self] using
            ((hweight v (Fin.last n)).ringInverse.mul (p v).property.2.2) }
    refine ⟨t, funext fun v ↦ Subtype.ext ?_⟩
    refine eq_of_natDegree_le_of_coeff_fin_eq (t.natDegree_heckePoly_le v) (p v).property.1 ?_
    intro j
    have h (i : Fin (n + 1)) :
        (t.heckePoly v).coeff (n - i) = (p v).val.coeff (n - i) := by
      rw [t.coeff_heckePoly]
      exact Ring.mul_inverse_cancel_left _ _ (hweight v i)
    simpa only [Fin.val_rev, Nat.add_sub_add_right, Nat.sub_sub_self j.is_le] using h j.rev

/-- The forward polynomial equivalence is evaluation of the Hecke polynomial. -/
@[simp]
theorem equivHeckePoly_apply [NumberField F]
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A))
    (t : HeckeEigensystem F n S A) (v : {v // v ∉ S}) :
    (equivHeckePoly hq t v).val = t.heckePoly v := (rfl)

/-- Recover a generator value by dividing its polynomial coefficient by the signed norm factor. -/
theorem eigenvalue_equivHeckePoly_symm [NumberField F]
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A))
    (p : {v // v ∉ S} → {p : A[X] // p.natDegree ≤ n ∧ p.coeff n = 1 ∧ IsUnit (p.coeff 0)})
    (v : {v // v ∉ S}) (i : Fin (n + 1)) :
    ((equivHeckePoly hq).symm p).eigenvalue v i =
      ((-1) ^ (i : ℕ) * (v.val.asIdeal.absNorm : A) ^ (i : ℕ).choose 2)⁻¹ʳ *
        (p v).val.coeff (n - i) := by
  have h := congrArg (fun g ↦ (g v).val.coeff (n - i)) ((equivHeckePoly hq).apply_symm_apply p)
  simp only [equivHeckePoly_apply, coeff_heckePoly] at h
  rw [← h, Ring.inverse_mul_cancel_left _ _ ((isUnit_one.neg.pow _).mul ((hq v).pow _))]

/-- Transport an eigensystem along a ring homomorphism. -/
def map (t : HeckeEigensystem F n S A) (f : A →+* B) : HeckeEigensystem F n S B :=
  ofRingHom f t.eigenvalue t.eigenvalue_zero t.isUnit_eigenvalue_last

/-- Coefficient transport evaluates each eigenvalue by the ring homomorphism. -/
@[simp]
theorem eigenvalue_map (t : HeckeEigensystem F n S A) (f : A →+* B)
    (v : {v // v ∉ S}) (i : Fin (n + 1)) :
    (t.map f).eigenvalue v i = f (t.eigenvalue v i) := (rfl)

/-- Transport along the identity ring homomorphism preserves the eigensystem. -/
@[simp]
theorem map_id (t : HeckeEigensystem F n S A) : t.map (RingHom.id A) = t := by
  ext v i
  rfl

/-- Successive coefficient transports agree with transport along the composite. -/
@[simp]
theorem map_map (t : HeckeEigensystem F n S A) (f : A →+* B) (g : B →+* D) :
    (t.map f).map g = t.map (g.comp f) := by
  ext v i
  rfl

/-- Formation of Hecke polynomials commutes with coefficient transport. -/
@[simp]
theorem heckePoly_map [NumberField F] (t : HeckeEigensystem F n S A) (f : A →+* B)
    (v : {v // v ∉ S}) :
    (t.map f).heckePoly v = (t.heckePoly v).map f := by
  simp only [heckePoly_def, map_glnHeckePolynomial, map_natCast]
  congr 1

/-- Restrict an eigensystem to the places outside a larger exceptional set. -/
def restrict (t : HeckeEigensystem F n S A) (h : S ⊆ S') : HeckeEigensystem F n S' A where
  eigenvalue v := t.eigenvalue ⟨v, fun hv ↦ v.property (h hv)⟩
  eigenvalue_zero _ := t.eigenvalue_zero _
  isUnit_eigenvalue_last _ := t.isUnit_eigenvalue_last _

/-- Restriction keeps the values at the remaining good places. -/
@[simp]
theorem eigenvalue_restrict (t : HeckeEigensystem F n S A) (h : S ⊆ S') (v : {v // v ∉ S'})
    (i : Fin (n + 1)) :
    (t.restrict h).eigenvalue v i = t.eigenvalue ⟨v, fun hv ↦ v.property (h hv)⟩ i := (rfl)

/-- Restricting to the same exceptional set preserves the eigensystem. -/
@[simp]
theorem restrict_rfl (t : HeckeEigensystem F n S A) : t.restrict (le_refl S) = t := by
  ext v i
  rfl

/-- Successive restrictions agree with restriction to the largest exceptional set. -/
@[simp]
theorem restrict_restrict (t : HeckeEigensystem F n S A) (h : S ⊆ S') (h' : S' ⊆ S'') :
    (t.restrict h).restrict h' = t.restrict (h.trans h') := by
  ext v i
  rfl

/-- Restriction and coefficient transport commute. -/
@[simp]
theorem map_restrict (t : HeckeEigensystem F n S A) (f : A →+* B) (h : S ⊆ S') :
    (t.restrict h).map f = (t.map f).restrict h := by
  ext v i
  rfl

/-- Restriction keeps the Hecke polynomial at each remaining place. -/
@[simp]
theorem heckePoly_restrict [NumberField F] (t : HeckeEigensystem F n S A) (h : S ⊆ S')
    (v : {v // v ∉ S'}) :
    (t.restrict h).heckePoly v = t.heckePoly ⟨v, fun hv ↦ v.property (h hv)⟩ := (rfl)

/-- Local unit scalars twist the value of the `i`-th generator by the `i`-th power.
This is the effect of an unramified determinant character on spherical eigenvalues. -/
instance : MulAction ({v // v ∉ S} → Aˣ) (HeckeEigensystem F n S A) where
  smul c t :=
    { eigenvalue := fun v i ↦ (c v : A) ^ (i : ℕ) * t.eigenvalue v i
      eigenvalue_zero := by simp
      isUnit_eigenvalue_last v := ((c v).isUnit.pow _).mul (t.isUnit_eigenvalue_last v) }
  one_smul t := by
    ext v i
    -- Reduce the newly defined action to its coordinate expression.
    change ((1 : Aˣ) : A) ^ (i : ℕ) * t.eigenvalue v i = t.eigenvalue v i
    simp
  mul_smul c d t := by
    ext v i
    -- Reduce the newly defined action to its coordinate expression.
    change (((c v * d v : Aˣ) : A) ^ (i : ℕ)) * t.eigenvalue v i =
      (c v : A) ^ (i : ℕ) * ((d v : A) ^ (i : ℕ) * t.eigenvalue v i)
    simp [mul_pow, mul_assoc]

/-- A local scalar twist multiplies the `i`-th eigenvalue by the `i`-th power of that scalar. -/
@[simp]
theorem eigenvalue_smul (c : {v // v ∉ S} → Aˣ) (t : HeckeEigensystem F n S A)
    (v : {v // v ∉ S}) (i : Fin (n + 1)) :
    (c • t).eigenvalue v i = (c v : A) ^ (i : ℕ) * t.eigenvalue v i := (rfl)

/-- A local scalar twist scales the roots of the Hecke polynomial. -/
@[simp]
theorem heckePoly_smul [NumberField F] (c : {v // v ∉ S} → Aˣ) (t : HeckeEigensystem F n S A)
    (v : {v // v ∉ S}) :
    (c • t).heckePoly v = (t.heckePoly v).scaleRoots (c v : A) := by
  nontriviality A
  simp only [heckePoly_def]
  rw [← glnHeckePolynomial_pow_mul_eq_scaleRoots (t.eigenvalue_zero v ▸ one_ne_zero)]
  congr 1

/-- Coefficient transport carries local twisting units to their images. -/
@[simp]
theorem map_smul (t : HeckeEigensystem F n S A) (c : {v // v ∉ S} → Aˣ) (f : A →+* B) :
    (c • t).map f = (fun v ↦ Units.map f.toMonoidHom (c v)) • t.map f := by
  ext v i
  simp

/-- Restriction carries local twisting units to the units at the remaining places. -/
@[simp]
theorem restrict_smul (t : HeckeEigensystem F n S A) (c : {v // v ∉ S} → Aˣ) (h : S ⊆ S') :
    (c • t).restrict h =
      (fun v : {v // v ∉ S'} ↦ c ⟨v, fun hv ↦ v.property (h hv)⟩) • t.restrict h := by
  ext v i
  simp

/-- An integer norm twist scales the roots at `v` by `qᵥ⁻ˢ`. -/
noncomputable def normTwist [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (s : ℤ) :
    HeckeEigensystem F n S A :=
  (fun v ↦ (hq v).unit ^ (-s)) • t

/-- The norm twist scales the `i`-th eigenvalue by the `i`-th power of `qᵥ⁻ˢ`. -/
@[simp]
theorem eigenvalue_normTwist [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (s : ℤ)
    (v : {v // v ∉ S}) (i : Fin (n + 1)) :
    (t.normTwist hq s).eigenvalue v i =
      ((↑((hq v).unit ^ (-s)) : A) ^ (i : ℕ)) * t.eigenvalue v i :=
  (eigenvalue_smul _ t v i)

/-- The polynomial of a norm twist is the corresponding root scaling. -/
@[simp]
theorem heckePoly_normTwist [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (s : ℤ) (v : {v // v ∉ S}) :
    (t.normTwist hq s).heckePoly v = (t.heckePoly v).scaleRoots (↑((hq v).unit ^ (-s)) : A) :=
  (heckePoly_smul _ t v)

/-- Coefficient transport preserves an integer norm twist. -/
@[simp]
theorem map_normTwist [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (s : ℤ) (f : A →+* B) :
    (t.normTwist hq s).map f =
      (t.map f).normTwist (fun v ↦ by simpa only [map_natCast] using (hq v).map f) s := by
  simp only [normTwist, map_smul, map_zpow]
  congr 1
  funext v
  congr 1
  apply Units.ext
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, IsUnit.unit_spec,
    map_natCast]

/-- Enlarging the exceptional set of an integer norm twist preserves the remaining norm factors. -/
@[simp]
theorem restrict_normTwist [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (s : ℤ) (h : S ⊆ S') :
    (t.normTwist hq s).restrict h =
      (t.restrict h).normTwist (fun v ↦ hq ⟨v, fun hv ↦ v.property (h hv)⟩) s := by
  rw [normTwist, restrict_smul, normTwist]

/-- The contragredient reverses the coordinates and divides by the central eigenvalue.
The inverse double coset of the `i`-th generator is obtained from the `(n-i)`-th generator
by multiplying by the inverse central coset. -/
noncomputable def dual (t : HeckeEigensystem F n S A) : HeckeEigensystem F n S A where
  eigenvalue v i := t.eigenvalue v i.rev * (t.eigenvalue v (Fin.last n))⁻¹ʳ
  eigenvalue_zero v := by
    rw [Fin.rev_zero, Ring.mul_inverse_cancel _ (t.isUnit_eigenvalue_last v)]
  isUnit_eigenvalue_last v := by
    simpa only [Fin.rev_last, eigenvalue_zero, one_mul] using
      (t.isUnit_eigenvalue_last v).ringInverse

/-- The coordinate formula for the contragredient eigensystem. -/
@[simp]
theorem eigenvalue_dual (t : HeckeEigensystem F n S A) (v : {v // v ∉ S}) (i : Fin (n + 1)) :
    t.dual.eigenvalue v i = t.eigenvalue v i.rev * (t.eigenvalue v (Fin.last n))⁻¹ʳ := (rfl)

/-- Taking the contragredient twice recovers the original eigensystem. -/
@[simp]
theorem dual_dual (t : HeckeEigensystem F n S A) : t.dual.dual = t := by
  ext v i
  simp only [eigenvalue_dual, Fin.rev_rev, Fin.rev_last, eigenvalue_zero, one_mul]
  rw [Ring.inverse_inverse (t.isUnit_eigenvalue_last v),
    Ring.inverse_mul_cancel_right _ _ (t.isUnit_eigenvalue_last v)]

/-- Coefficient transport commutes with taking the contragredient. -/
@[simp]
theorem map_dual (t : HeckeEigensystem F n S A) (f : A →+* B) : t.dual.map f = (t.map f).dual := by
  ext v i
  simp [map_mul, (t.isUnit_eigenvalue_last v).map_ringInverse f]

/-- Restriction commutes with taking the contragredient. -/
@[simp]
theorem restrict_dual (t : HeckeEigensystem F n S A) (h : S ⊆ S') :
    t.dual.restrict h = (t.restrict h).dual := by
  ext v i
  simp

/-- The integral reciprocal identity for the Hecke polynomial of a contragredient. -/
theorem C_coeff_zero_mul_heckePoly_dual_comp [NumberField F] (t : HeckeEigensystem F n S A)
    (v : {v // v ∉ S}) :
    C ((t.heckePoly v).coeff 0) *
        (t.dual.heckePoly v).comp (C ((v.val.asIdeal.absNorm : A) ^ (n - 1)) * X) =
      C ((v.val.asIdeal.absNorm : A) ^ (n * (n - 1))) * (t.heckePoly v).reflect n := by
  simp only [heckePoly_def]
  have h : t.dual.eigenvalue v =
      fun i ↦ t.eigenvalue v i.rev * (t.eigenvalue v (Fin.last n))⁻¹ʳ :=
    funext (t.eigenvalue_dual v)
  rw [h]
  exact C_coeff_zero_mul_glnHeckePolynomial_rev_mul_comp _
    (Ring.mul_inverse_cancel _ (t.isUnit_eigenvalue_last v))

/-- The reciprocal eigensystem for converting between geometric and arithmetic Frobenius.
The contragredient's roots carry a factor `qᵥ^(n-1)`, which the norm twist removes. -/
noncomputable def recip [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) : HeckeEigensystem F n S A :=
  t.dual.normTwist hq (n - 1 : ℕ)

/-- The reciprocal reverses the coordinates, divides by the central eigenvalue and applies
the norm twist of exponent `n - 1`. -/
@[simp]
theorem eigenvalue_recip [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (v : {v // v ∉ S})
    (i : Fin (n + 1)) :
    (t.recip hq).eigenvalue v i = (↑(((hq v).unit ^ (n - 1))⁻¹) : A) ^ (i : ℕ) *
      (t.eigenvalue v i.rev * (t.eigenvalue v (Fin.last n))⁻¹ʳ) := by
  simp only [recip, eigenvalue_normTwist, eigenvalue_dual, zpow_neg, zpow_natCast]

/-- The polynomial of the reciprocal eigensystem is the normalized reflection of the
original polynomial. The reflection takes the degree parameter `n` even over the zero ring. -/
theorem heckePoly_recip [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (v : {v // v ∉ S}) :
    (t.recip hq).heckePoly v = C ((t.heckePoly v).coeff 0)⁻¹ʳ * (t.heckePoly v).reflect n := by
  nontriviality A
  let u := (hq v).unit ^ (n - 1)
  have hp := (t.isUnit_coeff_zero_heckePoly_iff v).2 ((hq v).pow (n.choose 2))
  have h := t.C_coeff_zero_mul_heckePoly_dual_comp v
  refine eq_of_natDegree_le_of_coeff_fin_eq ((t.recip hq).natDegree_heckePoly_le v)
    ((natDegree_C_mul_le _ _).trans (natDegree_reflect_le.trans
      (max_le le_rfl (t.natDegree_heckePoly_le v)))) fun i ↦ ?_
  have hi := congrArg (fun p : A[X] ↦ p.coeff i) h
  simp only [coeff_C_mul, comp_C_mul_X_coeff, coeff_reflect] at hi ⊢
  rw [recip, heckePoly_normTwist, zpow_neg, zpow_natCast, coeff_scaleRoots, natDegree_heckePoly]
  have hu (j : ℕ) :
      (u : A) ^ j = ((v.val.asIdeal.absNorm : A) ^ (n - 1)) ^ j := by
    simp only [u, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hpow : (u : A) ^ n = (v.val.asIdeal.absNorm : A) ^ (n * (n - 1)) := by
    rw [hu, ← pow_mul, Nat.mul_comm (n - 1) n]
  rw [← hu, ← hpow, mul_comm ((t.dual.heckePoly v).coeff i) _] at hi
  rw [mul_comm ((t.dual.heckePoly v).coeff i) _]
  have hcancel : (u : A) ^ n * (↑u⁻¹ : A) ^ (n - (i : ℕ)) = (u : A) ^ (i : ℕ) := by
    have hunit : u ^ n * u⁻¹ ^ (n - (i : ℕ)) = u ^ (i : ℕ) := by
      rw [← pow_mul_pow_sub u i.is_le, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
      congrArg (fun a : Aˣ ↦ (a : A)) hunit
  apply (hp.mul (u.isUnit.pow n)).mul_left_cancel
  let p := t.heckePoly v
  let d := (t.dual.heckePoly v).coeff i
  calc
    p.coeff 0 * (u : A) ^ n * ((↑u⁻¹ : A) ^ (n - (i : ℕ)) * d) =
        p.coeff 0 * ((u : A) ^ (i : ℕ) * d) := by
      rw [← hcancel]
      ac_rfl
    _ = (u : A) ^ n * p.coeff (revAt n i) := hi
    _ = p.coeff 0 * (u : A) ^ n * ((p.coeff 0)⁻¹ʳ * p.coeff (revAt n i)) := by
      rw [mul_comm (p.coeff 0) _, mul_assoc, Ring.mul_inverse_cancel_left _ _ hp]

/-- Applying Frobenius reversal twice recovers the original eigensystem. -/
@[simp]
theorem recip_recip [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) :
    (t.recip hq).recip hq = t := by
  apply heckePoly_injective hq
  funext v
  dsimp only
  have h := t.heckePoly_recip hq v
  have hzero : ((t.recip hq).heckePoly v).coeff 0 = ((t.heckePoly v).coeff 0)⁻¹ʳ := by
    simp [h, coeff_reflect]
  have hp := (t.isUnit_coeff_zero_heckePoly_iff v).2 ((hq v).pow (n.choose 2))
  rw [heckePoly_recip, hzero, Ring.inverse_inverse hp, h, reflect_C_mul, reflect_reflect,
    ← mul_assoc, ← C_mul, Ring.mul_inverse_cancel _ hp, C_1, one_mul]

/-- Coefficient transport commutes with taking the reciprocal eigensystem. -/
@[simp]
theorem map_recip [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (f : A →+* B) :
    (t.recip hq).map f = (t.map f).recip
      (fun v ↦ by simpa only [map_natCast] using (hq v).map f) := by
  rw [recip, map_normTwist, map_dual, recip]

/-- Restriction commutes with taking the reciprocal eigensystem. -/
@[simp]
theorem restrict_recip [NumberField F] (t : HeckeEigensystem F n S A)
    (hq : ∀ v : {v // v ∉ S}, IsUnit (v.val.asIdeal.absNorm : A)) (h : S ⊆ S') :
    (t.recip hq).restrict h =
      (t.restrict h).recip (fun v ↦ hq ⟨v, fun hv ↦ v.property (h hv)⟩) := by
  rw [recip, restrict_normTwist, restrict_dual, recip]

end HeckeEigensystem

end TauCeti
