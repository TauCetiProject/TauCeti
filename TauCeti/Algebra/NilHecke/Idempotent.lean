/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Grading
public import TauCeti.Algebra.NilHecke.Scalars
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase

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

variable {R n} in
/-- The divided-power idempotent is homogeneous of degree zero. -/
theorem dividedPowerIdempotent_mem_gradedPiece :
    dividedPowerIdempotent R n ∈ gradedPiece R n 0 := by
  rw [dividedPowerIdempotent_def]
  have hp := polynomialMap_mem_gradedPiece (isWeightedHomogeneous_staircase R (2 : ℤ) n)
  have hd := dPerm_mem_gradedPiece (R := R) (Fin.revPerm : Equiv.Perm (Fin n))
  simpa [permCoxeterSystem_length_revPerm, nsmul_eq_mul, mul_comm] using
    SetLike.mul_mem_graded hp hd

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

/-- `eₙ` acts on a polynomial `f` as the symmetric polynomial `∂_(w₀) f` times the descending
staircase monomial. -/
theorem dividedPowerIdempotent_smul (f : MvPolynomial (Fin n) R) :
    dividedPowerIdempotent R n • f = demazurePerm R Fin.revPerm f *
      ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)) := by
  simp [mul_apply_eq_comp, mul_comm]

/-- On two strands, the divided-power idempotent is `x₁ ∂₁`. -/
theorem dividedPowerIdempotent_two : dividedPowerIdempotent R 2 = x 0 * d 0 := by
  have h : (Fin.revPerm : Equiv.Perm (Fin 2)) = BraidGroup.transposition 0 := by
    rw [BraidGroup.transposition_eq_swap]
    ext i
    fin_cases i <;>
      simp [Equiv.swap_apply_def, Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]
  simp [dividedPowerIdempotent, h, Fin.prod_univ_two]

variable {R n}

/-- The crossing of the longest permutation is a left multiple of every crossing. -/
theorem dPerm_revPerm_eq_mul (r : Fin (n - 1)) :
    (dPerm Fin.revPerm : NilHeckeAlgebra R n) =
      dPerm (Fin.revPerm * BraidGroup.transposition r) * d r := by
  have hr := (isLongest_permCoxeterSystem_revPerm n).isRightDescent r
  rw [CoxeterSystem.isRightDescent_iff, permCoxeterSystem_simple] at hr
  have hs : (permCoxeterSystem n).length (BraidGroup.transposition r) = 1 := by
    rw [← permCoxeterSystem_simple, CoxeterSystem.length_simple]
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n)) * BraidGroup.transposition r *
      BraidGroup.transposition r = Fin.revPerm := by
    rw [mul_assoc, BraidGroup.transposition_eq_swap, Equiv.swap_mul_self, mul_one]
  rw [← dPerm_transposition, dPerm_mul_dPerm, hinv, ite_eq_left (by omega)]

/-- `eₙ` is a left multiple of every crossing. -/
theorem exists_dividedPowerIdempotent_eq_mul_d (r : Fin (n - 1)) :
    ∃ w, dividedPowerIdempotent R n = w * d r :=
  ⟨_, by rw [dividedPowerIdempotent_def, dPerm_revPerm_eq_mul r, ← mul_assoc]⟩

/-- Right multiplication by a crossing kills `eₙ`. -/
@[simp]
theorem dividedPowerIdempotent_mul_d (r : Fin (n - 1)) : dividedPowerIdempotent R n * d r = 0 := by
  obtain ⟨w, hw⟩ := exists_dividedPowerIdempotent_eq_mul_d (R := R) r
  rw [hw, mul_assoc, d_mul_self, mul_zero]

/-- Modulo the right ideal generated by the crossings, a polynomial in the dots followed by a
permutation crossing is the divided difference of the polynomial. This is stated for an arbitrary
additive map `Z` vanishing on that right ideal. -/
theorem map_polynomialMap_mul_dPerm_mul {M : Type*} [AddCommGroup M] (Z : NilHeckeAlgebra R n →+ M)
    (hZ : ∀ r a, Z (d r * a) = 0) (w : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R)
    (a : NilHeckeAlgebra R n) :
    Z (polynomialMap R n f * dPerm w * a) =
      Z (polynomialMap R n (demazurePerm R w⁻¹ f) * a) := by
  have hstep (r : Fin (n - 1)) (g : MvPolynomial (Fin n) R) (b : NilHeckeAlgebra R n) :
      Z (polynomialMap R n g * (d r * b)) =
        Z (polynomialMap R n (demazure R (BraidGroup.strand_ne_strandSucc r) g) * b) := by
    have h := congrArg (fun z => Z (z * b)) (d_mul_polynomialMap r
      (rename (Equiv.swap (BraidGroup.strand r) (BraidGroup.strandSucc r)) g))
    simp only [mul_assoc, hZ, add_mul, map_add, demazure_rename_swap, map_neg, neg_mul,
      rename_leftInverse (Equiv.swap_apply_self _ _) g] at h
    exact add_neg_eq_zero.mp h.symm
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [dPerm_wordProd ω hω, ← CoxeterSystem.wordProd_reverse,
    demazurePerm_wordProd R ((CoxeterSystem.isReduced_reverse_iff _ _).mpr hω)]
  clear hω
  induction ω generalizing f with
  | nil => simp
  | cons r ω ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, mul_assoc, hstep, ← mul_assoc, ih]
    simp [mul_apply_eq_comp]

/-- `eₙ` is congruent to one modulo the right ideal generated by the crossings: every additive map
vanishing on that right ideal takes the same value at `eₙ` and at `1`. -/
theorem map_dividedPowerIdempotent {M : Type*} [AddCommGroup M] (Z : NilHeckeAlgebra R n →+ M)
    (hZ : ∀ r a, Z (d r * a) = 0) : Z (dividedPowerIdempotent R n) = Z 1 := by
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := Fin.revPerm_symm
  simpa [dividedPowerIdempotent_def, hinv, demazurePerm_revPerm_staircase] using
    map_polynomialMap_mul_dPerm_mul Z hZ Fin.revPerm (∏ i : Fin n, X i ^ (n - (i.val + 1))) 1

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
    rw [dividedPowerIdempotent_smul, Subalgebra.smul_def, smul_eq_mul]
  calc z • f = (z * dividedPowerIdempotent R n) • f := by rw [hz]
    _ = _ := by rw [mul_smul, hs, smul_comm, Subalgebra.smul_def, smul_eq_mul]

/-- The corner `eₙ a eₙ` is the symmetric polynomial `∂_(w₀)(a • x^δ)` times `eₙ`, where `x^δ`
is the descending staircase monomial. -/
theorem dividedPowerIdempotent_mul_mul_dividedPowerIdempotent (a : NilHeckeAlgebra R n) :
    dividedPowerIdempotent R n * a * dividedPowerIdempotent R n =
      polynomialMap R n (demazurePerm R Fin.revPerm
          (a • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)))) *
        dividedPowerIdempotent R n := by
  let he := isIdempotentElem_dividedPowerIdempotent R n
  have hz : dividedPowerIdempotent R n * a * dividedPowerIdempotent R n *
      dividedPowerIdempotent R n = dividedPowerIdempotent R n * a * dividedPowerIdempotent R n := by
    simpa only [IsIdempotentElem.val_compress] using he.corner_val_mul (he.compress a)
  apply polynomialRepresentation_injective
  ext f : 1
  rw [← smul_eq_polynomialRepresentation, smul_eq_demazurePerm_mul_smul_staircase hz]
  simp [mul_smul]
  ring

private theorem injective_smul_staircase :
    Function.Injective ((LinearMap.toSpanSingleton (NilHeckeAlgebra R n) _
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)))).comp
        (Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨z, hz⟩ h
  have hze : z * dividedPowerIdempotent R n = z :=
    (mem_span_singleton_iff_mul_eq_self (isIdempotentElem_dividedPowerIdempotent R n)).1 hz
  have h0 : z • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)) = 0 := by
    simpa using h
  rw [Submodule.mk_eq_zero]
  apply polynomialRepresentation_injective
  ext f : 1
  rw [← smul_eq_polynomialRepresentation, smul_eq_demazurePerm_mul_smul_staircase hze, h0]
  simp

variable (R n) in
/-- The left ideal `NHₙ eₙ` is isomorphic, as a left module, to the polynomial representation,
by evaluation at the descending staircase monomial. -/
def dividedPowerModuleEquiv :
    Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n} ≃ₗ[NilHeckeAlgebra R n]
      MvPolynomial (Fin n) R :=
  let evaluation := (LinearMap.toSpanSingleton (NilHeckeAlgebra R n) _
    (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1)))).comp
      (Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n}).subtype
  let inverse (f : MvPolynomial (Fin n) R) :
      Submodule.span (NilHeckeAlgebra R n) {dividedPowerIdempotent R n} :=
    ⟨polynomialMap R n f * dPerm Fin.revPerm * dividedPowerIdempotent R n,
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩
  have h : Function.RightInverse inverse evaluation := by
    intro f
    simp [evaluation, inverse, mul_smul]
  { evaluation with
    invFun := inverse
    left_inv z := injective_smul_staircase (h (evaluation z))
    right_inv := h }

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
      polynomialMap R n f * dPerm Fin.revPerm * dividedPowerIdempotent R n :=
  (rfl)

variable (R n) in
/-- The corner algebra `eₙ NHₙ eₙ` is isomorphic to the symmetric polynomials, by its algebra
map `s ↦ s eₙ`. -/
def cornerRingEquiv :
    symmetricSubalgebra (Fin n) R ≃+* (isIdempotentElem_dividedPowerIdempotent R n).Corner :=
  -- Instance search finds the symmetric scalars acting through `polynomialDotModule`; the corner
  -- algebra structure needs the module structure of `algebraSymmetricSubalgebra`.
  letI : Module (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) := Algebra.toModule
  { algebraMap (symmetricSubalgebra (Fin n) R) (isIdempotentElem_dividedPowerIdempotent R n).Corner
    with
    invFun z := ⟨demazurePerm R Fin.revPerm (z.val •
        ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))),
      isSymmetric_demazurePerm_revPerm _⟩
    left_inv s := by
      apply Subtype.ext
      dsimp only
      -- The corner subtype in the ring-hom record needs default transparency for rewriting.
      erw [IsIdempotentElem.Corner.val_algebraMap, Algebra.smul_def,
        algebraMap_symmetricSubalgebra_apply]
      simpa [mul_smul] using demazurePerm_revPerm_mul_staircase s.property
    right_inv z := by
      apply Subtype.ext
      -- The corner subtype in the ring-hom record needs default transparency for rewriting.
      erw [IsIdempotentElem.Corner.val_algebraMap, Algebra.smul_def,
        algebraMap_symmetricSubalgebra_apply]
      simpa using (dividedPowerIdempotent_mul_mul_dividedPowerIdempotent z.val).symm }

@[simp]
theorem coe_cornerRingEquiv_apply (s : symmetricSubalgebra (Fin n) R) :
    (cornerRingEquiv R n s).val =
      algebraMap (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) s *
        dividedPowerIdempotent R n := by
  let : Module (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) := Algebra.toModule
  exact (IsIdempotentElem.Corner.val_algebraMap s).trans (Algebra.smul_def _ _)

@[simp]
theorem coe_cornerRingEquiv_symm_apply (z : (isIdempotentElem_dividedPowerIdempotent R n).Corner) :
    ((cornerRingEquiv R n).symm z : MvPolynomial (Fin n) R) =
      demazurePerm R Fin.revPerm
        (z.val • ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ (n - (i.val + 1))) :=
  (rfl)

end TauCeti.NilHeckeAlgebra
