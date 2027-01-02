/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Algebra.Jordan.Peirce
public import TauCeti.Algebra.Jordan.Spectral.Basic
import Mathlib.Algebra.Order.Invertible
import TauCeti.Algebra.Jordan.Quadratic
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Associative forms and the Peirce decomposition

A bilinear map is associative here when each left multiplication is self-adjoint for it.
Pairing with a member of a complete system then recovers the corresponding coefficient
weighted by the self-pairing of that member.

For an idempotent `p`, the Peirce spaces are mutually orthogonal when two is invertible.
The identity `associativeForm_mul_self_of_isIdempotentElem` expresses `B p (y * y)` using
only the one and half components of `y`. For a positive definite form over an ordered
ring, this pairing vanishes exactly when `y` lies in the zero space.
The self-pairing of the half component is given by `associativeForm_peirceHalf_self`.

See Faraut and Korányi, *Analysis on Symmetric Cones*, Theorem III.2.1.
-/

public section

namespace TauCeti.Jordan

/-- Associativity forces symmetry in the presence of a unit and a commutative product. -/
theorem associativeForm_comm {R J M : Type*} [CommSemiring R] [NonAssocCommSemiring J]
    [Module R J] [AddCommMonoid M] [Module R M] {B : J →ₗ[R] J →ₗ[R] M}
    (hB : ∀ a b c, B (a * b) c = B b (a * c)) (x y : J) : B x y = B y x := by
  simpa only [mul_one] using (hB x 1 y).trans
    ((congrArg (B 1) (mul_comm x y)).trans (hB y 1 x).symm)

/-- Pairing a member with a linear combination extracts its coefficient times its weight. -/
theorem IsCompleteSystem.associativeForm_apply_sum_smul {ι R J M : Type*} [Fintype ι]
    [CommSemiring R] [NonAssocSemiring J] [Module R J] [SMulCommClass R J J]
    [AddCommMonoid M] [Module R M] {p : ι → J} (hp : IsCompleteSystem p)
    {B : J →ₗ[R] J →ₗ[R] M} (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (a : ι → R) (i : ι) : B (p i) (∑ j, a j • p j) = a i • B (p i) (p i) := by
  simpa only [(hp.isIdempotentElem i).eq, hp.mul_sum_smul, map_smul] using
    hB (p i) (p i) (∑ j, a j • p j)

/-- Pairing with a square evaluates the quadratic form of left multiplication. -/
theorem associativeForm_mul_self {R J M : Type*} [CommSemiring R]
    [NonUnitalNonAssocCommSemiring J] [Module R J] [AddCommMonoid M] [Module R M]
    {B : J →ₗ[R] J →ₗ[R] M} (hB : ∀ a b c, B (a * b) c = B b (a * c)) (x y : J) :
    B x (y * y) = B (x * y) y := by
  rw [← hB, mul_comm y x]

section Peirce

variable {R J M : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J] [AddCommGroup M] [Module R M] {B : J →ₗ[R] J →ₗ[R] M}
  [Invertible (2 : R)] [IsCommJordan J]

/-- Only the one and half components contribute to the pairing of an idempotent with a
square. The identity holds with values in an arbitrary module. -/
theorem associativeForm_mul_self_of_isIdempotentElem
    (hB : ∀ a b c, B (a * b) c = B b (a * c)) {p : J} (hp : IsIdempotentElem p) (y : J) :
    B p (y * y) = B (peirceOne R p y) (peirceOne R p y) +
      ⅟(2 : R) • B (peirceHalf R p y) (peirceHalf R p y) := by
  have h₁ := peirceOne_mem_peirceSpace (R := R) hp.eq y
  have h₂ := peirceHalf_mem_peirceSpace (R := R) hp.eq y
  have h₀ := peirceZero_mem_peirceSpace (R := R) hp.eq y
  rw [peirceSpace_def] at h₁ h₂ h₀
  have hL : LinearMap.IsAdjointPair B B (LinearMap.mulLeft R p) (LinearMap.mulLeft R p) :=
    isSelfAdjoint_mulLeft hB p
  have hu := isUnit_of_invertible (⅟(2 : R))
  have h₁₂ := hL.apply_eq_zero_of_mem_genEigenspace
    (by rw [one_sub_invOf_two]; exact hu.isSMulRegular M) h₁ h₂
  have h₁₀ := hL.apply_eq_zero_of_mem_genEigenspace (by simp) h₁ h₀
  have h₂₁ := hL.apply_eq_zero_of_mem_genEigenspace
    (by rw [← neg_sub, one_sub_invOf_two]; exact hu.neg.isSMulRegular M) h₂ h₁
  have h₂₀ := hL.apply_eq_zero_of_mem_genEigenspace
    (by rw [sub_zero]; exact hu.isSMulRegular M) h₂ h₀
  rw [associativeForm_mul_self hB]
  calc
    B (p * y) y = B (peirceOne R p y + ⅟(2 : R) • peirceHalf R p y)
        (peirceOne R p y + peirceHalf R p y + peirceZero R p y) := by
      rw [peirceOne_add_peirceHalf_add_peirceZero, ← LinearMap.mulLeft_apply R p y,
        mulLeft_eq_peirceOne_add_invOf_two_smul_peirceHalf]
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
    _ = _ := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h₁₂, h₁₀,
        h₂₁, h₂₀, smul_zero, add_zero, zero_add]

/-- For an associative bilinear map and an idempotent `p`, the self-pairing of the half
Peirce component of `b` is four times the difference of `B b (p * b)` and `B (p * b) (p * b)`. -/
theorem associativeForm_peirceHalf_self (hB : ∀ a b c, B (a * b) c = B b (a * c))
    {p : J} (hp : IsIdempotentElem p) (b : J) :
    B (peirceHalf R p b) (peirceHalf R p b) = (4 : R) • (B b (p * b) - B (p * b) (p * b)) := by
  have hadj (y : J) : B (peirceHalf R p b) y = B b (peirceHalf R p y) := by
    simp only [peirceHalf_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hB]
  rw [hadj, peirceHalf_of_mem_peirceSpace_invOf_two (peirceHalf_mem_peirceSpace hp.eq b)]
  simp only [peirceHalf_apply, map_sub, map_smul, smul_sub, hB]

end Peirce

section Positivity

variable {K J : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
  [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
  {B : J →ₗ[K] J →ₗ[K] K}

/-- Equality in Peirce positivity detects when the root belongs to the zero space. -/
theorem associativeForm_mul_self_eq_zero_iff_mem_peirceSpace_zero
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    {p : J} (hp : IsIdempotentElem p) (y : J) :
    B p (y * y) = 0 ↔ y ∈ peirceSpace K p 0 := by
  constructor
  · intro h
    rw [associativeForm_mul_self_of_isIdempotentElem hB hp, smul_eq_mul] at h
    have hn (z : J) : 0 ≤ B z z := hpos.nonneg z
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg_left (hn _)
      (mul_nonneg (invOf_nonneg.mpr zero_le_two) (hn _))).mp h
    have hy₁ : peirceOne K p y = 0 := hpos.anisotropic.eq_zero_iff.mp h₁
    have hy₂ : peirceHalf K p y = 0 := hpos.anisotropic.eq_zero_iff.mp
      ((mul_eq_zero.mp h₂).resolve_left (Invertible.ne_zero _))
    have hd := peirceOne_add_peirceHalf_add_peirceZero (R := K) p y
    rw [hy₁, hy₂, zero_add, zero_add] at hd
    exact hd ▸ peirceZero_mem_peirceSpace (R := K) hp.eq y
  · intro hy
    rw [associativeForm_mul_self hB, mem_peirceSpace.mp hy, zero_smul, LinearMap.map_zero₂]

end Positivity

/-- A nonnegative pairing with a member implies its individual coefficient is nonnegative. -/
theorem IsCompleteSystem.nonneg_of_associativeForm_sum_smul_nonneg {ι K J : Type*} [Fintype ι]
    [CommSemiring K] [LinearOrder K] [IsStrictOrderedRing K] [NonAssocSemiring J] [Module K J]
    [SMulCommClass K J J] {p : ι → J} (hp : IsCompleteSystem p) {B : J →ₗ[K] J →ₗ[K] K}
    (hB : ∀ a b c, B (a * b) c = B b (a * c))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) {a : ι → K} {i : ι}
    (h : 0 ≤ B (p i) (∑ j, a j • p j)) : 0 ≤ a i := by
  rw [hp.associativeForm_apply_sum_smul hB, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_left h (hpos _ (hp.nonzero i))

end TauCeti.Jordan
