/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basis
public import TauCeti.Algebra.NilHecke.Scalars
public import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase
public import Mathlib.RingTheory.Idempotents

/-!
# The divided-power idempotent of the nilHecke algebra

The element `eₙ = x₁^(n-1) x₂^(n-2) ⋯ xₙ₋₁ ∂_(w₀)` of the presented nilHecke algebra, where
`∂_(w₀)` is the crossing of the longest permutation, is
`TauCeti.NilHeckeAlgebra.dividedPowerIdempotent`. It is an idempotent over every commutative
coefficient ring, because the longest divided difference sends the descending staircase
monomial `x^δ = x₁^(n-1) ⋯ xₙ₋₁` to one and is linear over the symmetric polynomials `Λₙ`.
On two strands it is `x₁ ∂₁`.

An element `z` with `z eₙ = z` acts on a polynomial `f` as multiplication of `z x^δ` by the
symmetric polynomial `∂_(w₀) f`. Consequently the left ideal `NHₙ eₙ` is isomorphic to the
polynomial representation, by evaluation at `x^δ`
(`TauCeti.NilHeckeAlgebra.dividedPowerModuleEquiv`), and the corner ring `eₙ NHₙ eₙ` is
isomorphic to `Λₙ`, by `s ↦ s eₙ` (`TauCeti.NilHeckeAlgebra.cornerRingEquiv`). The projective
module `NHₙ eₙ` is the one whose class gives the divided powers in the categorification of
quantum groups.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the idempotent and the isomorphism of `NHₙ eₙ` with the polynomial module.
* R. Rouquier, *2-Kac–Moody algebras*, §4.1.1.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The nilHecke divided-power idempotent `eₙ = x₁^(n-1) x₂^(n-2) ⋯ xₙ₋₁ ∂_(w₀)`: the
descending staircase monomial in the dots, followed by the crossing of the longest
permutation. -/
def dividedPowerIdempotent : NilHeckeAlgebra R n :=
  polynomialMap R n (∏ i : Fin n, X i ^ (n - (i.val + 1))) * dPerm Fin.revPerm

theorem dividedPowerIdempotent_def :
    dividedPowerIdempotent R n =
      polynomialMap R n (∏ i : Fin n, X i ^ (n - (i.val + 1))) * dPerm Fin.revPerm :=
  (rfl)

/-- On polynomials, the divided-power idempotent applies the longest divided difference and
multiplies by the descending staircase monomial. -/
@[simp]
theorem polynomialRepresentation_dividedPowerIdempotent :
    polynomialRepresentation R n (dividedPowerIdempotent R n) =
      LinearMap.mulLeft (symmetricSubalgebra (Fin n) R)
          (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))) *
        demazurePerm R Fin.revPerm := by
  ext f : 1
  simp [dividedPowerIdempotent, mul_apply_eq_comp]

/-- `eₙ` is an idempotent of the nilHecke algebra. -/
theorem isIdempotentElem_dividedPowerIdempotent :
    IsIdempotentElem (dividedPowerIdempotent R n) := by
  apply polynomialRepresentation_injective
  rw [map_mul, polynomialRepresentation_dividedPowerIdempotent]
  exact isIdempotentElem_mulLeft_staircase_demazurePerm_revPerm R n

/-- `eₙ` fixes the descending staircase monomial. -/
theorem dividedPowerIdempotent_smul_staircase :
    dividedPowerIdempotent R n • (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))) =
      ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)) := by
  simp

/-- On two strands, the divided-power idempotent is `x₁ ∂₁`. -/
theorem dividedPowerIdempotent_two : dividedPowerIdempotent R 2 = x 0 * d 0 := by
  have h : (Fin.revPerm : Equiv.Perm (Fin 2)) = BraidGroup.transposition 0 := by
    rw [BraidGroup.transposition_eq_swap]
    ext i
    fin_cases i <;>
      simp [Equiv.swap_apply_def, Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]
  simp [dividedPowerIdempotent, h, Fin.prod_univ_two]

variable {R n}

/-- An element absorbing `eₙ` on the right acts on a polynomial `f` through its value at the
staircase monomial, scaled by the symmetric polynomial `∂_(w₀) f`. -/
theorem smul_eq_demazurePerm_mul_smul_staircase {z : NilHeckeAlgebra R n}
    (hz : z * dividedPowerIdempotent R n = z) (f : MvPolynomial (Fin n) R) :
    z • f = demazurePerm R Fin.revPerm f *
      z • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)) := by
  set s : symmetricSubalgebra (Fin n) R :=
    ⟨demazurePerm R Fin.revPerm f, isSymmetric_demazurePerm_revPerm f⟩
  have hs : dividedPowerIdempotent R n • f =
      s • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)) := by
    simp [s, Subalgebra.smul_def, mul_comm]
  calc z • f = (z * dividedPowerIdempotent R n) • f := by rw [hz]
    _ = _ := by rw [mul_smul, hs, smul_comm, Subalgebra.smul_def, smul_eq_mul]

/-- The corner `eₙ a eₙ` is the symmetric polynomial `∂_(w₀)(a • x^δ)` times `eₙ`, where `x^δ`
is the descending staircase monomial. -/
theorem dividedPowerIdempotent_mul_mul_dividedPowerIdempotent (a : NilHeckeAlgebra R n) :
    dividedPowerIdempotent R n * a * dividedPowerIdempotent R n =
      polynomialMap R n (demazurePerm R Fin.revPerm
          (a • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)))) *
        dividedPowerIdempotent R n := by
  have hz : dividedPowerIdempotent R n * a * dividedPowerIdempotent R n *
      dividedPowerIdempotent R n = dividedPowerIdempotent R n * a * dividedPowerIdempotent R n := by
    rw [mul_assoc _ (dividedPowerIdempotent R n), (isIdempotentElem_dividedPowerIdempotent R n).eq]
  apply polynomialRepresentation_injective
  ext f : 1
  rw [← smul_eq_polynomialRepresentation, smul_eq_demazurePerm_mul_smul_staircase hz]
  simp only [mul_smul, smul_eq_polynomialRepresentation, map_mul,
    polynomialRepresentation_dividedPowerIdempotent, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    polynomialRepresentation_polynomialMap_apply, demazurePerm_revPerm_staircase, mul_one]
  ring

private theorem injective_smul_staircase :
    Function.Injective ((LinearMap.toSpanSingleton (NilHeckeAlgebra R n) _
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)))).comp
        (Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨z, hz⟩ h
  have hze : z * dividedPowerIdempotent R n = z := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [smul_eq_mul, mul_assoc, (isIdempotentElem_dividedPowerIdempotent R n).eq]
  have h0 : z • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)) = 0 := by
    simpa using h
  rw [Submodule.mk_eq_zero]
  apply polynomialRepresentation_injective
  ext f : 1
  rw [← smul_eq_polynomialRepresentation, smul_eq_demazurePerm_mul_smul_staircase hze, h0]
  simp

private theorem surjective_smul_staircase :
    Function.Surjective ((LinearMap.toSpanSingleton (NilHeckeAlgebra R n) _
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)))).comp
        (Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}).subtype) := by
  intro f
  refine ⟨⟨polynomialMap R n f * dPerm Fin.revPerm * dividedPowerIdempotent R n,
    Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩, ?_⟩
  simp [mul_smul]

variable (R n) in
/-- The left ideal `NHₙ eₙ` is isomorphic, as a left module, to the polynomial representation,
by evaluation at the descending staircase monomial. -/
def dividedPowerModuleEquiv :
    Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n} ≃ₗ[NilHeckeAlgebra R n]
      MvPolynomial (Fin n) R :=
  LinearEquiv.ofBijective _ ⟨injective_smul_staircase, surjective_smul_staircase⟩

@[simp]
theorem dividedPowerModuleEquiv_apply
    (z : Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}) :
    dividedPowerModuleEquiv R n z =
      (z : NilHeckeAlgebra R n) • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)) :=
  (rfl)

/-- The inverse of `dividedPowerModuleEquiv` sends `f` to `f ∂_(w₀) eₙ`. -/
@[simp]
theorem coe_dividedPowerModuleEquiv_symm_apply (f : MvPolynomial (Fin n) R) :
    ((dividedPowerModuleEquiv R n).symm f : NilHeckeAlgebra R n) =
      polynomialMap R n f * dPerm Fin.revPerm * dividedPowerIdempotent R n := by
  have hmem : polynomialMap R n f * dPerm Fin.revPerm * dividedPowerIdempotent R n ∈
      Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n} :=
    Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have h : (dividedPowerModuleEquiv R n).symm f = ⟨_, hmem⟩ :=
    (dividedPowerModuleEquiv R n).symm_apply_eq.mpr (by simp [mul_smul])
  rw [h]

private theorem algebraMap_mul_dividedPowerIdempotent_mem_corner
    (s : symmetricSubalgebra (Fin n) R) :
    algebraMap (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) s *
        dividedPowerIdempotent R n ∈ Subsemigroup.corner (dividedPowerIdempotent R n) := by
  have he := (isIdempotentElem_dividedPowerIdempotent R n).eq
  refine (Subsemigroup.mem_corner_iff (isIdempotentElem_dividedPowerIdempotent R n)).mpr ⟨?_, ?_⟩
  · rw [← mul_assoc, ← Algebra.commutes, mul_assoc, he]
  · rw [mul_assoc, he]

variable (R n) in
/-- The corner algebra `eₙ NHₙ eₙ` is isomorphic to the symmetric polynomials, by
`s ↦ s eₙ`. -/
def cornerRingEquiv :
    symmetricSubalgebra (Fin n) R ≃+* (isIdempotentElem_dividedPowerIdempotent R n).Corner where
  toFun s := ⟨_, algebraMap_mul_dividedPowerIdempotent_mem_corner s⟩
  invFun z := ⟨demazurePerm R Fin.revPerm (z.val •
      ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))),
    isSymmetric_demazurePerm_revPerm _⟩
  left_inv s := by
    apply Subtype.ext
    simpa using demazurePerm_revPerm_mul_staircase s.property
  right_inv z := by
    obtain ⟨_, a, rfl⟩ := z
    apply Subtype.ext
    simp only [algebraMap_symmetricSubalgebra_apply]
    rw [dividedPowerIdempotent_mul_mul_dividedPowerIdempotent]
    congr 2
    simp only [mul_smul, smul_eq_polynomialRepresentation,
      polynomialRepresentation_dividedPowerIdempotent, mul_apply_eq_comp, LinearMap.mulLeft_apply,
      demazurePerm_revPerm_staircase, mul_one, polynomialRepresentation_polynomialMap_apply]
    exact demazurePerm_revPerm_mul_staircase (isSymmetric_demazurePerm_revPerm _)
  -- Mathlib gives the ring structure of a corner no coercion lemmas; its multiplication and
  -- addition are those of the ambient ring by definition, which `change` records.
  map_mul' s t := by
    apply Subtype.ext
    change algebraMap _ _ (s * t) * dividedPowerIdempotent R n =
      (algebraMap _ _ s * dividedPowerIdempotent R n) *
        (algebraMap _ _ t * dividedPowerIdempotent R n)
    rw [map_mul, mul_assoc, mul_assoc (algebraMap _ _ s), ← mul_assoc (dividedPowerIdempotent R n),
      ← Algebra.commutes, mul_assoc, (isIdempotentElem_dividedPowerIdempotent R n).eq]
  map_add' s t := by
    apply Subtype.ext
    change algebraMap _ _ (s + t) * dividedPowerIdempotent R n =
      algebraMap _ _ s * dividedPowerIdempotent R n + algebraMap _ _ t * dividedPowerIdempotent R n
    rw [map_add, add_mul]

@[simp]
theorem coe_cornerRingEquiv_apply (s : symmetricSubalgebra (Fin n) R) :
    (cornerRingEquiv R n s).val =
      algebraMap (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) s *
        dividedPowerIdempotent R n :=
  (rfl)

@[simp]
theorem coe_cornerRingEquiv_symm_apply (z : (isIdempotentElem_dividedPowerIdempotent R n).Corner) :
    ((cornerRingEquiv R n).symm z : MvPolynomial (Fin n) R) =
      demazurePerm R Fin.revPerm
        (z.val • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))) :=
  (rfl)

end TauCeti.NilHeckeAlgebra
