/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic

/-!
# The FLM cocycle of an even integral lattice

This is a modified port of Fedor K. Popov's Apache-2.0 files
`VOA/Maintained/Foundations/Foundations/LatticeCocycle.lean` and
`LatticeAlgebraTwisted.lean` at Lean_VOA commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`. It uses {name}`TauCeti.IntegralLattice` and
{name}`TauCeti.twistedMonoidAlgebra` rather than introducing another lattice carrier or product.

For a basis `B`, the ordered Gram exponent is
`coc(x,y) = ∑ i, ∑ j, if j < i then ⟪B i, B j⟫ xᵢ yⱼ else 0`. Its sign is a normalized
bimultiplicative factor set. Evenness is used only to identify its commutator with the lattice
pairing.

The cocycle and multiplication results are Theorem 3.25 and the discussion on printed
pp. 147--149 of Popov--Rastelli, *Vertex Operator Algebras in Lean*, v1.1. The charge-cochain
comparison below is additional: it supplies the basis-change and isometry requirement of
TauCetiRoadmap `VertexOperatorAlgebrasAndTensorCategories`, Section 0.3c.
-/

public section

namespace TauCeti.IntegralLattice

open Module
open scoped BigOperators

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable (R : Type*) [CommRing R]
variable (L : IntegralLattice V) {n : ℕ} (B : Basis (Fin n) ℤ L)

/-! ## The ordered Gram exponent -/

/-- The ordered Gram exponent of the FLM cocycle in the basis `B`. -/
noncomputable def cocycleExponent (x y : L) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if j < i then L.integralForm (B i) (B j) else 0) * B.repr x i * B.repr y j

/-- The ordered Gram exponent is additive in its first variable. -/
theorem cocycleExponent_add_left (x x' y : L) :
    cocycleExponent L B (x + x') y = cocycleExponent L B x y + cocycleExponent L B x' y := by
  simp only [cocycleExponent, map_add, FunLike.coe_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The ordered Gram exponent is additive in its second variable. -/
theorem cocycleExponent_add_right (x y y' : L) :
    cocycleExponent L B x (y + y') = cocycleExponent L B x y + cocycleExponent L B x y' := by
  simp only [cocycleExponent, map_add, FunLike.coe_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem cocycleExponent_zsmul_left (a : ℤ) (x y : L) :
    cocycleExponent L B (a • x) y = a * cocycleExponent L B x y := by
  simp only [cocycleExponent, map_zsmul, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem cocycleExponent_zsmul_right (a : ℤ) (x y : L) :
    cocycleExponent L B x (a • y) = a * cocycleExponent L B x y := by
  simp only [cocycleExponent, map_zsmul, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The ordered exponent, bundled as an integral bilinear form. -/
noncomputable def cocycleExponentBilin : LinearMap.BilinForm ℤ L :=
  LinearMap.mk₂ ℤ (cocycleExponent L B)
    (cocycleExponent_add_left L B) (cocycleExponent_zsmul_left L B)
    (cocycleExponent_add_right L B) (cocycleExponent_zsmul_right L B)

@[simp]
theorem cocycleExponentBilin_apply (x y : L) :
    cocycleExponentBilin L B x y = cocycleExponent L B x y := by
  exact LinearMap.mk₂_apply (R := ℤ) (cocycleExponent L B) x y

@[simp]
theorem cocycleExponent_zero_left (y : L) : cocycleExponent L B 0 y = 0 := by
  simp [cocycleExponent]

@[simp]
theorem cocycleExponent_zero_right (x : L) : cocycleExponent L B x 0 = 0 := by
  simp [cocycleExponent]

/-- The ordered exponent on two basis vectors is the strictly lower-triangular Gram entry. -/
@[simp]
theorem cocycleExponent_basis (i j : Fin n) :
    cocycleExponent L B (B i) (B j) =
      if j < i then L.integralForm (B i) (B j) else 0 := by
  classical
  simp only [cocycleExponent, Basis.repr_self]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Finsupp.single_eq_of_ne hj']
    · simp
  · intro i' _ hi'
    simp [Finsupp.single_eq_of_ne hi']
  · simp

/-- The integral form expanded in the coordinates of `B`. -/
theorem integralForm_eq_sum_repr (x y : L) :
    L.integralForm x y =
      ∑ i : Fin n, ∑ j : Fin n,
        B.repr x i * B.repr y j * L.integralForm (B i) (B j) := by
  conv_lhs => rw [← B.sum_repr x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  conv_lhs => rw [← B.sum_repr y]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The sum of the two ordered exponents is the form minus its diagonal part. -/
theorem cocycleExponent_add_swap (x y : L) :
    cocycleExponent L B x y + cocycleExponent L B y x =
      L.integralForm x y -
        ∑ i : Fin n, L.integralForm (B i) (B i) * B.repr x i * B.repr y i := by
  have hswap : cocycleExponent L B y x =
      ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then L.integralForm (B i) (B j) else 0) * B.repr x i * B.repr y j := by
    rw [cocycleExponent, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_left h, L.isSymm_integralForm.eq]
      ring
    · simp [h]
  have hdiag : (∑ i : Fin n,
      L.integralForm (B i) (B i) * B.repr x i * B.repr y i) =
      ∑ i : Fin n, ∑ j : Fin n,
        if j = i then L.integralForm (B i) (B j) * B.repr x i * B.repr y j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]
  rw [cocycleExponent, hswap, integralForm_eq_sum_repr L B x y, hdiag]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : j = i
  · subst hij
    rw [ite_eq_left rfl, ite_eq_right (lt_irrefl j)]
    ring
  · rw [ite_eq_right hij]
    rcases lt_trichotomy j i with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬i < j)]
      ring
    · exact absurd h hij
    · rw [ite_eq_right (by omega : ¬j < i), ite_eq_left h]
      ring

/-! ## The sign cocycle -/

/-- The FLM sign cocycle with values in the units of an arbitrary commutative ring. -/
noncomputable def flmCocycle (x y : L) : Rˣ :=
  (-1 : Rˣ) ^ cocycleExponent L B x y

/-- The FLM cocycle is multiplicative in its first variable. -/
theorem flmCocycle_add_left (x x' y : L) :
    flmCocycle R L B (x + x') y = flmCocycle R L B x y * flmCocycle R L B x' y := by
  simp only [flmCocycle, cocycleExponent_add_left, zpow_add]

/-- The FLM cocycle is multiplicative in its second variable. -/
theorem flmCocycle_add_right (x y y' : L) :
    flmCocycle R L B x (y + y') = flmCocycle R L B x y * flmCocycle R L B x y' := by
  simp only [flmCocycle, cocycleExponent_add_right, zpow_add]

@[simp]
theorem flmCocycle_zero_left (y : L) : flmCocycle R L B 0 y = 1 := by
  simp [flmCocycle]

@[simp]
theorem flmCocycle_zero_right (x : L) : flmCocycle R L B x 0 = 1 := by
  simp [flmCocycle]

/-- Every value of the FLM cocycle is a sign. -/
theorem flmCocycle_sq (x y : L) : flmCocycle R L B x y * flmCocycle R L B x y = 1 := by
  simp only [flmCocycle, ← zpow_add, ← two_mul, zpow_mul]
  simp

/-- The multiplicative `2`-cocycle identity. -/
theorem flmCocycle_cocycle (x y z : L) :
    flmCocycle R L B (x + y) z * flmCocycle R L B x y =
      flmCocycle R L B y z * flmCocycle R L B x (y + z) := by
  rw [flmCocycle_add_left, flmCocycle_add_right]
  ac_rfl

/-- The FLM sign commutator is the sign of the integral pairing. -/
theorem flmCocycle_mul_swap (hL : L.IsEven) (x y : L) :
    flmCocycle R L B x y * flmCocycle R L B y x =
      (-1 : Rˣ) ^ L.integralForm x y := by
  rw [flmCocycle, flmCocycle, ← zpow_add, cocycleExponent_add_swap L B]
  have hdiag : Even (∑ i : Fin n,
      L.integralForm (B i) (B i) * B.repr x i * B.repr y i) := by
    rw [even_iff_two_dvd]
    refine Finset.dvd_sum fun i _ ↦ ?_
    have hi : 2 ∣ L.integralForm (B i) (B i) := by
      rw [← even_iff_two_dvd]
      simpa only [integralNorm_apply] using (isEven_iff_basis L B).mp hL i
    exact (hi.mul_right _).mul_right _
  rw [zpow_sub]
  simp [hdiag.neg_one_zpow]

/-- Quotient form of the FLM commutator identity. -/
theorem flmCocycle_commutator (hL : L.IsEven) (x y : L) :
    flmCocycle R L B x y * (flmCocycle R L B y x)⁻¹ =
      (-1 : Rˣ) ^ L.integralForm x y := by
  rw [inv_eq_of_mul_eq_one_left (flmCocycle_sq R L B y x)]
  exact flmCocycle_mul_swap R L B hL x y

/-! ## Native factor sets and twisted group algebras -/

/-- The FLM cocycle as a function on the multiplicative copy of the lattice. -/
noncomputable def flmFactorSet (x y : Multiplicative L) : Rˣ :=
  flmCocycle R L B x.toAdd y.toAdd

noncomputable instance flmFactorSet_isFactorSet : IsFactorSet (flmFactorSet R L B) where
  cocycle x y z := by
    simpa only [flmFactorSet, toAdd_mul] using
      flmCocycle_cocycle R L B x.toAdd y.toAdd z.toAdd
  one_left x := by simp [flmFactorSet]

/-- The FLM-twisted group algebra, implemented by Tau Ceti's native twisted-algebra API. -/
noncomputable abbrev FLMTwistedGroupAlgebra :=
  twistedMonoidAlgebra R (Multiplicative L) (flmFactorSet R L B)

/-- The product of two basis charges is the basis charge at their sum, scaled by the FLM sign. -/
theorem flm_of_mul_of (x y : L) :
    (TwistedMonoidAlgebra.of (.ofAdd x) : FLMTwistedGroupAlgebra R L B) *
        TwistedMonoidAlgebra.of (.ofAdd y) =
      (flmCocycle R L B x y : R) • TwistedMonoidAlgebra.of (.ofAdd (x + y)) := by
  simp [flmFactorSet]

/-- On an even lattice, basis charges commute up to the sign of their integral pairing. -/
theorem flm_of_commute (hL : L.IsEven) (x y : L) :
    (TwistedMonoidAlgebra.of (.ofAdd x) : FLMTwistedGroupAlgebra R L B) *
        TwistedMonoidAlgebra.of (.ofAdd y) =
      ((((-1 : Rˣ) ^ L.integralForm x y).val) •
        (TwistedMonoidAlgebra.of (.ofAdd y) * TwistedMonoidAlgebra.of (.ofAdd x))) := by
  rw [flm_of_mul_of, flm_of_mul_of, add_comm]
  have hc : flmCocycle R L B x y =
      (-1 : Rˣ) ^ L.integralForm x y * flmCocycle R L B y x := by
    calc
      flmCocycle R L B x y =
          (flmCocycle R L B x y * (flmCocycle R L B y x)⁻¹) *
            flmCocycle R L B y x := by simp
      _ = (-1 : Rˣ) ^ L.integralForm x y * flmCocycle R L B y x := by
        rw [flmCocycle_commutator R L B hL]
  rw [hc]
  change ((((-1 : Rˣ) ^ L.integralForm x y).val * (flmCocycle R L B y x).val) •
      TwistedMonoidAlgebra.of (Multiplicative.ofAdd (y + x))) = _
  rw [mul_smul]

/-! ## Explicit charge cochains -/

/-- The integral quadratic polynomial `z choose 2`, valid also for negative `z`. -/
def intChooseTwo (z : ℤ) : ℤ := z * (z - 1) / 2

@[simp]
theorem intChooseTwo_zero : intChooseTwo 0 = 0 := by
  rfl

theorem two_mul_intChooseTwo (z : ℤ) : 2 * intChooseTwo z = z * (z - 1) := by
  exact Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self z)

theorem intChooseTwo_add (x y : ℤ) :
    intChooseTwo (x + y) = intChooseTwo x + intChooseTwo y + x * y := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  rw [mul_add, mul_add, two_mul_intChooseTwo, two_mul_intChooseTwo, two_mul_intChooseTwo]
  ring

/-- The diagonal part of the explicit charge exponent. -/
noncomputable def chargeDiagonal (d : LinearMap.BilinForm ℤ L) (x : L) : ℤ :=
  ∑ i : Fin n, d (B i) (B i) * intChooseTwo (B.repr x i)

/-- The strictly lower-triangular part of the explicit charge exponent. -/
noncomputable def chargeOffDiagonal (d : LinearMap.BilinForm ℤ L) (x : L) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if j < i then d (B i) (B j) else 0) * B.repr x i * B.repr x j

/-- An explicit integral quadratic refinement of a bilinear form, relative to an ordered basis. -/
noncomputable def chargeExponent (d : LinearMap.BilinForm ℤ L) (x : L) : ℤ :=
  chargeDiagonal L B d x + chargeOffDiagonal L B d x

/-- The polarization of `chargeExponent`. -/
noncomputable def chargePolar (d : LinearMap.BilinForm ℤ L) (x y : L) : ℤ :=
  chargeExponent L B d (x + y) - chargeExponent L B d x - chargeExponent L B d y

theorem chargeExponent_add (d : LinearMap.BilinForm ℤ L) (x y : L) :
    chargeExponent L B d (x + y) =
      chargeExponent L B d x + chargeExponent L B d y + chargePolar L B d x y := by
  simp only [chargePolar]
  ring

theorem chargeDiagonal_add (d : LinearMap.BilinForm ℤ L) (x y : L) :
    chargeDiagonal L B d (x + y) = chargeDiagonal L B d x + chargeDiagonal L B d y +
      ∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y i := by
  simp only [chargeDiagonal, map_add, add_apply, intChooseTwo_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem chargeOffDiagonal_add (d : LinearMap.BilinForm ℤ L) (x y : L) :
    chargeOffDiagonal L B d (x + y) =
      chargeOffDiagonal L B d x + chargeOffDiagonal L B d y +
        ∑ i : Fin n, ∑ j : Fin n,
          (if j < i then d (B i) (B j) else 0) *
            (B.repr x i * B.repr y j + B.repr y i * B.repr x j) := by
  simp only [chargeOffDiagonal, map_add, add_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

noncomputable def chargeOrdered (d : LinearMap.BilinForm ℤ L) (x y : L) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if j < i then d (B i) (B j) else 0) * B.repr x i * B.repr y j

/-- The coordinate expression for the polarization of the charge exponent. -/
noncomputable def chargePolarRaw (d : LinearMap.BilinForm ℤ L) (x y : L) : ℤ :=
  (∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y i) +
    chargeOrdered L B d x y + chargeOrdered L B d y x

theorem chargePolarRaw_eq_ordered (d : LinearMap.BilinForm ℤ L) (x y : L) :
    chargePolarRaw L B d x y =
      (∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y i) +
        chargeOrdered L B d x y + chargeOrdered L B d y x := by
  rw [chargePolarRaw]

theorem chargeOrdered_basis (d : LinearMap.BilinForm ℤ L) (i j : Fin n) :
    chargeOrdered L B d (B i) (B j) = if j < i then d (B i) (B j) else 0 := by
  simp [chargeOrdered, Finsupp.single_apply]

theorem chargeOrdered_add_left (d : LinearMap.BilinForm ℤ L) (x x' y : L) :
    chargeOrdered L B d (x + x') y =
      chargeOrdered L B d x y + chargeOrdered L B d x' y := by
  simp only [chargeOrdered, map_add, add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem chargeOrdered_add_right (d : LinearMap.BilinForm ℤ L) (x y y' : L) :
    chargeOrdered L B d x (y + y') =
      chargeOrdered L B d x y + chargeOrdered L B d x y' := by
  simp only [chargeOrdered, map_add, add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem chargeOrdered_zsmul_left (d : LinearMap.BilinForm ℤ L) (a : ℤ) (x y : L) :
    chargeOrdered L B d (a • x) y = a * chargeOrdered L B d x y := by
  simp only [chargeOrdered, map_zsmul, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem chargeOrdered_zsmul_right (d : LinearMap.BilinForm ℤ L) (a : ℤ) (x y : L) :
    chargeOrdered L B d x (a • y) = a * chargeOrdered L B d x y := by
  simp only [chargeOrdered, map_zsmul, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem chargePolar_eq (d : LinearMap.BilinForm ℤ L) (x y : L) :
    chargePolar L B d x y = chargePolarRaw L B d x y := by
  rw [chargePolar, chargeExponent, chargeExponent, chargeExponent,
    chargeDiagonal_add, chargeOffDiagonal_add, chargePolarRaw_eq_ordered]
  have hcross : (∑ i : Fin n, ∑ j : Fin n,
      (if j < i then d (B i) (B j) else 0) *
        (B.repr x i * B.repr y j + B.repr y i * B.repr x j)) =
      chargeOrdered L B d x y + chargeOrdered L B d y x := by
    rw [chargeOrdered, chargeOrdered, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcross]
  ring

theorem chargePolarRaw_add_left (d : LinearMap.BilinForm ℤ L) (x x' y : L) :
    chargePolarRaw L B d (x + x') y =
      chargePolarRaw L B d x y + chargePolarRaw L B d x' y := by
  rw [chargePolarRaw, chargePolarRaw, chargePolarRaw, chargeOrdered_add_left,
    chargeOrdered_add_right]
  simp only [map_add, add_apply]
  have hd : (∑ i : Fin n, d (B i) (B i) * (B.repr x i + B.repr x' i) * B.repr y i) =
      (∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y i) +
        ∑ i : Fin n, d (B i) (B i) * B.repr x' i * B.repr y i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hd]
  ring

theorem chargePolarRaw_add_right (d : LinearMap.BilinForm ℤ L) (x y y' : L) :
    chargePolarRaw L B d x (y + y') =
      chargePolarRaw L B d x y + chargePolarRaw L B d x y' := by
  rw [chargePolarRaw, chargePolarRaw, chargePolarRaw, chargeOrdered_add_right,
    chargeOrdered_add_left]
  simp only [map_add, add_apply]
  have hd : (∑ i : Fin n, d (B i) (B i) * B.repr x i * (B.repr y i + B.repr y' i)) =
      (∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y i) +
        ∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y' i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hd]
  ring

theorem chargePolarRaw_zsmul_left (d : LinearMap.BilinForm ℤ L) (a : ℤ) (x y : L) :
    chargePolarRaw L B d (a • x) y = a * chargePolarRaw L B d x y := by
  rw [chargePolarRaw, chargePolarRaw, chargeOrdered_zsmul_left,
    chargeOrdered_zsmul_right, mul_add]
  simp only [map_zsmul, smul_apply, smul_eq_mul]
  have hd : (∑ i : Fin n, d (B i) (B i) * (a * B.repr x i) * B.repr y i) =
      a * ∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hd]
  ring

theorem chargePolarRaw_zsmul_right (d : LinearMap.BilinForm ℤ L) (a : ℤ) (x y : L) :
    chargePolarRaw L B d x (a • y) = a * chargePolarRaw L B d x y := by
  rw [chargePolarRaw, chargePolarRaw, chargeOrdered_zsmul_right,
    chargeOrdered_zsmul_left, mul_add]
  simp only [map_zsmul, smul_apply, smul_eq_mul]
  have hd : (∑ i : Fin n, d (B i) (B i) * B.repr x i * (a * B.repr y i)) =
      a * ∑ i : Fin n, d (B i) (B i) * B.repr x i * B.repr y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hd]
  ring

/-- The polarization of the explicit charge exponent, bundled as a bilinear form. -/
noncomputable def chargePolarBilin (d : LinearMap.BilinForm ℤ L) : LinearMap.BilinForm ℤ L :=
  LinearMap.mk₂ ℤ (chargePolarRaw L B d)
    (chargePolarRaw_add_left L B d) (chargePolarRaw_zsmul_left L B d)
    (chargePolarRaw_add_right L B d) (chargePolarRaw_zsmul_right L B d)

theorem chargePolarBilin_apply (d : LinearMap.BilinForm ℤ L) (x y : L) :
    chargePolarBilin L B d x y = chargePolar L B d x y := by
  rw [chargePolar_eq]
  exact LinearMap.mk₂_apply (R := ℤ) (chargePolarRaw L B d) x y

theorem bilin_eq_sum (d : LinearMap.BilinForm ℤ L) (x y : L) :
    d x y = ∑ i : Fin n, ∑ j : Fin n, d (B i) (B j) * B.repr x i * B.repr y j := by
  rw [← d.sum_repr_mul_repr_mul B x y]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul]
  ring

/-- If a bilinear form is symmetric modulo two, its explicit charge polarization cancels it
modulo two. -/
theorem even_add_chargePolar (d : LinearMap.BilinForm ℤ L)
    (hsym : ∀ x y, Even (d x y + d y x)) (x y : L) :
    Even (d x y + chargePolar L B d x y) := by
  let f : LinearMap.BilinForm ℤ L := d + chargePolarBilin L B d
  have hb (i j : Fin n) : Even (f (B i) (B j)) := by
    obtain hji | hEq | hij := lt_trichotomy j i
    · simp [f, chargePolarBilin_apply, chargePolar_eq, chargePolarRaw_eq_ordered,
        chargeOrdered_basis,
        Finsupp.single_apply, eq_comm, hji, hji.ne', hji.not_gt]
    · subst j
      simp [f, chargePolarBilin_apply, chargePolar_eq, chargePolarRaw_eq_ordered,
        chargeOrdered_basis,
        Finsupp.single_apply, eq_comm]
    · simpa [f, chargePolarBilin_apply, chargePolar_eq, chargePolarRaw_eq_ordered,
        chargeOrdered_basis,
        Finsupp.single_apply, eq_comm, hij, hij.ne, hij.not_gt] using
          hsym (B i) (B j)
  rw [← chargePolarBilin_apply]
  change Even (f x y)
  rw [bilin_eq_sum L B f x y, even_iff_two_dvd]
  refine Finset.dvd_sum fun i _ ↦ ?_
  refine Finset.dvd_sum fun j _ ↦ ?_
  exact ((even_iff_two_dvd.mp (hb i j)).mul_right _).mul_right _

theorem even_diagonal_sum (hL : L.IsEven) (x y : L) : Even (∑ i : Fin n,
    L.integralForm (B i) (B i) * B.repr x i * B.repr y i) := by
  rw [even_iff_two_dvd]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have hi : 2 ∣ L.integralForm (B i) (B i) := by
    rw [← even_iff_two_dvd]
    simpa only [integralNorm_apply] using (isEven_iff_basis L B).mp hL i
  exact (hi.mul_right _).mul_right _

theorem even_cocycleExponentBilin_sub_add_swap {m : ℕ} (C : Basis (Fin m) ℤ L)
    (hL : L.IsEven) (x y : L) : Even
      ((cocycleExponentBilin L B - cocycleExponentBilin L C) x y +
        (cocycleExponentBilin L B - cocycleExponentBilin L C) y x) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
    cocycleExponentBilin_apply, cocycleExponentBilin_apply, cocycleExponentBilin_apply,
    cocycleExponentBilin_apply, sub_add_sub_comm, cocycleExponent_add_swap,
    cocycleExponent_add_swap]
  have hB := even_diagonal_sum L B hL x y
  have hC := even_diagonal_sum L C hL x y
  convert hC.sub hB using 1
  ring

theorem neg_one_zpow_eq_of_even_sub (a b : ℤ) (h : Even (a - b)) :
    (-1 : Rˣ) ^ a = (-1 : Rˣ) ^ b := by
  calc
    (-1 : Rˣ) ^ a = (-1 : Rˣ) ^ (b + (a - b)) := by ring_nf
    _ = (-1 : Rˣ) ^ b * (-1 : Rˣ) ^ (a - b) := by rw [zpow_add]
    _ = (-1 : Rˣ) ^ b := by rw [h.neg_one_zpow, mul_one]

variable {m : ℕ} (C : Basis (Fin m) ℤ L)

/-- The explicit charge cochain comparing the FLM signs attached to two ordered bases. -/
noncomputable def basisChargeCochain (x : L) : Rˣ :=
  (-1 : Rˣ) ^ chargeExponent L B
    (cocycleExponentBilin L B - cocycleExponentBilin L C) x

/-- The explicit basis-change cochain is normalized. -/
@[simp]
theorem basisChargeCochain_zero : basisChargeCochain R L B C 0 = 1 := by
  simp [basisChargeCochain, chargeExponent, chargeDiagonal, chargeOffDiagonal]

/-- Two FLM cocycles on the same even lattice differ by the explicit charge coboundary. -/
theorem flmCocycle_mul_basisChargeCochain (hL : L.IsEven) (x y : L) :
    flmCocycle R L B x y * basisChargeCochain R L B C (x + y) =
      flmCocycle R L C x y *
        (basisChargeCochain R L B C x * basisChargeCochain R L B C y) := by
  let d := cocycleExponentBilin L B - cocycleExponentBilin L C
  have heven : Even (d x y + chargePolar L B d x y) :=
    even_add_chargePolar L B d
      (even_cocycleExponentBilin_sub_add_swap L B C hL) x y
  have hsub : Even
      ((cocycleExponent L B x y + chargeExponent L B d (x + y)) -
        (cocycleExponent L C x y +
          (chargeExponent L B d x + chargeExponent L B d y))) := by
    have hq := chargeExponent_add L B d x y
    convert heven using 1
    change cocycleExponent L B x y + chargeExponent L B d (x + y) -
        (cocycleExponent L C x y +
          (chargeExponent L B d x + chargeExponent L B d y)) =
      (cocycleExponent L B x y - cocycleExponent L C x y) + chargePolar L B d x y
    rw [hq]
    ring
  simp only [flmCocycle, basisChargeCochain, ← zpow_add]
  exact neg_one_zpow_eq_of_even_sub R _ _ hsub

/-- The native twisted group algebras attached to two ordered bases are explicitly isomorphic. -/
noncomputable def flmBasisChangeEquiv (hL : L.IsEven) :
    FLMTwistedGroupAlgebra R L B ≃ₐ[R] FLMTwistedGroupAlgebra R L C :=
  TwistedMonoidAlgebra.equivOfCoboundary
    (flmFactorSet R L C) (flmFactorSet R L B)
    (fun x ↦ basisChargeCochain R L B C x.toAdd)
    (fun x y ↦ by
      simpa only [flmFactorSet, toAdd_mul] using
        flmCocycle_mul_basisChargeCochain R L B C hL x.toAdd y.toAdd)

@[simp]
theorem flmBasisChangeEquiv_of (hL : L.IsEven) (x : L) :
    flmBasisChangeEquiv R L B C hL
        (TwistedMonoidAlgebra.of (.ofAdd x)) =
      (basisChargeCochain R L B C x : R) • TwistedMonoidAlgebra.of (.ofAdd x) := by
  exact TwistedMonoidAlgebra.equivOfCoboundary_of ..

/-! ## Transport by lattice isometries -/

universe v

variable {W : Type v} [AddCommGroup W] [Module ℚ W]
variable (M : IntegralLattice W)

/-- Transporting both arguments and the ordered basis along a lattice isometry preserves the
ordered Gram exponent. -/
@[simp]
theorem cocycleExponent_carrierBasisEquiv (e : Isometry L M) (x y : L) :
    cocycleExponent M (e.carrierBasisEquiv (Fin n) B) (e.carrierEquiv x) (e.carrierEquiv y) =
      cocycleExponent L B x y := by
  simp [cocycleExponent, Isometry.carrierBasisEquiv_apply]

/-- Transporting the ordered basis along a lattice isometry preserves the FLM cocycle. -/
@[simp]
theorem flmCocycle_carrierBasisEquiv (e : Isometry L M) (x y : L) :
    flmCocycle R M (e.carrierBasisEquiv (Fin n) B) (e.carrierEquiv x) (e.carrierEquiv y) =
      flmCocycle R L B x y := by
  simp only [flmCocycle]
  rw [cocycleExponent_carrierBasisEquiv]

/-- An isometry induces an equivalence of the native FLM twisted group algebras after transporting
the ordered basis. -/
noncomputable def flmIsometryEquiv (e : Isometry L M) :
    FLMTwistedGroupAlgebra R L B ≃ₐ[R]
      FLMTwistedGroupAlgebra R M (e.carrierBasisEquiv (Fin n) B) :=
  TwistedMonoidAlgebra.domCongr (AddEquiv.toMultiplicative e.carrierEquiv.toAddEquiv)
    (fun x y ↦ by
      change flmCocycle R L B x.toAdd y.toAdd =
        flmCocycle R M (e.carrierBasisEquiv (Fin n) B)
          (e.carrierEquiv x.toAdd) (e.carrierEquiv y.toAdd)
      simpa only [flmFactorSet] using
        (flmCocycle_carrierBasisEquiv R L B M e x.toAdd y.toAdd).symm)

@[simp]
theorem flmIsometryEquiv_of (e : Isometry L M) (x : L) :
    flmIsometryEquiv R L B M e (TwistedMonoidAlgebra.of (.ofAdd x)) =
      TwistedMonoidAlgebra.of (.ofAdd (e.carrierEquiv x)) := by
  exact TwistedMonoidAlgebra.domCongr_of ..

variable {m : ℕ} (C' : Basis (Fin m) ℤ M)

/-- An isometry followed by an arbitrary choice of ordered target basis induces an FLM algebra
equivalence. Its cochain is the explicit charge cochain from the transported source basis to the
target basis. -/
noncomputable def flmIsometryBasisEquiv (e : Isometry L M) (hL : L.IsEven) :
    FLMTwistedGroupAlgebra R L B ≃ₐ[R] FLMTwistedGroupAlgebra R M C' :=
  (flmIsometryEquiv R L B M e).trans
    (flmBasisChangeEquiv R M (e.carrierBasisEquiv (Fin n) B) C'
      (e.isEven_iff.mp hL))

/-- On a basis charge, the isometry-and-basis equivalence is multiplication by the explicit
charge cochain followed by transport of the lattice charge. -/
@[simp]
theorem flmIsometryBasisEquiv_of (e : Isometry L M) (hL : L.IsEven) (x : L) :
    flmIsometryBasisEquiv R L B M C' e hL (TwistedMonoidAlgebra.of (.ofAdd x)) =
      (basisChargeCochain R M (e.carrierBasisEquiv (Fin n) B) C'
        (e.carrierEquiv x) : R) •
        TwistedMonoidAlgebra.of (.ofAdd (e.carrierEquiv x)) := by
  rw [flmIsometryBasisEquiv, AlgEquiv.trans_apply, flmIsometryEquiv_of,
    flmBasisChangeEquiv_of]

end TauCeti.IntegralLattice
