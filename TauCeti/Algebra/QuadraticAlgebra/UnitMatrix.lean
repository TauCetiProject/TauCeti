/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.PeriodMatrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The group of quadratic multiplication matrices

For `ω² = a + bω`, multiplication by `t + sω` on row coordinates in `(ω, 1)` is the matrix
`!![t + b*s, a*s; s, t]`. Its determinant is the norm, so the matrices of this shape in `GL₂(R)`
form a group canonically isomorphic to `(QuadraticAlgebra R a b)ˣ`. The bottom row supplies the
inverse of this isomorphism. No field or reducedness hypothesis is needed: residue algebras at
ramified primes are included.

For the monic polynomial `X² + BX + C`, take `a = -C` and `b = -B`. Over `R = ZMod N`, this is
the finite matrix group used to act on quadratic division points. The coefficient-change law
for `periodUnitMatrix` identifies reduction of actual integral units inside this group; it does
not replace their image by the scalar signs. The same coefficient change on matrices,
`periodMatrixGroupMap`, reduces level-`N'` multiplication matrices modulo `N ∣ N'`. Over
`(a, b) = (0, 0)`, `unipotentPeriodMatrixHom` embeds `Multiplicative R` as the lower-triangular
unipotent matrices `!![1, 0; s, 1]`.

## References

* D. H. Shin, *Generation of class fields by Siegel-Ramachandra invariants*, §2.
-/

public section

noncomputable section

open Matrix

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- The period representation on units. Its value is an invertible multiplication matrix. -/
def periodUnitMatrix : (QuadraticAlgebra R a b)ˣ →* GL (Fin 2) R :=
  Units.map periodMulMatrixHom

/-- The matrix underlying the representation of a unit is its multiplication matrix. -/
@[simp]
theorem coe_periodUnitMatrix (u : (QuadraticAlgebra R a b)ˣ) :
    (periodUnitMatrix u : Matrix (Fin 2) (Fin 2) R) =
      (u : QuadraticAlgebra R a b).periodMulMatrix :=
  periodMulMatrixHom_apply _

/-- The unit representation is faithful, including over rings with zero divisors. -/
theorem periodUnitMatrix_injective :
    Function.Injective (periodUnitMatrix : (QuadraticAlgebra R a b)ˣ → GL (Fin 2) R) :=
  Units.map_injective (by
    simpa only [Function.Injective, periodMulMatrixHom_apply] using
      (periodMulMatrix_injective (a := a) (b := b)))

/-- The unit representation preserves negation. -/
@[simp]
theorem periodUnitMatrix_neg (u : (QuadraticAlgebra R a b)ˣ) :
    periodUnitMatrix (-u) = -periodUnitMatrix u := by
  apply Units.ext
  simp only [coe_periodUnitMatrix, Units.val_neg, periodMulMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The group of invertible quadratic multiplication matrices. -/
def periodMatrixGroup (a b : R) : Subgroup (GL (Fin 2) R) :=
  (periodUnitMatrix : (QuadraticAlgebra R a b)ˣ →* GL (Fin 2) R).range

/-- Quadratic multiplication matrices commute, so subgroups of unit images admit group
quotients without a separate normality hypothesis. -/
instance : IsMulCommutative (periodMatrixGroup a b) :=
  inferInstanceAs (IsMulCommutative
    (periodUnitMatrix : (QuadraticAlgebra R a b)ˣ →* GL (Fin 2) R).range)

/-- Entrywise negation preserves invertible quadratic multiplication matrices. -/
instance : Neg (periodMatrixGroup a b) where
  neg g := ⟨-g.val, by
    rcases g.property with ⟨u, hu⟩
    exact ⟨-u, by rw [periodUnitMatrix_neg, hu]⟩⟩

/-- Coercing `-g` from `periodMatrixGroup a b` to `GL (Fin 2) R` negates in `GL (Fin 2) R`. -/
@[simp]
theorem coe_neg_periodMatrixGroup (g : periodMatrixGroup a b) :
    ((-g : periodMatrixGroup a b) : GL (Fin 2) R) = -(g : GL (Fin 2) R) :=
  (by rfl)

/-- Distributive negation on invertible quadratic multiplication matrices. -/
instance : HasDistribNeg (periodMatrixGroup a b) :=
  Subtype.coe_injective.hasDistribNeg _ coe_neg_periodMatrixGroup (periodMatrixGroup a b).coe_mul

/-- An invertible matrix is a quadratic multiplication matrix exactly when its entries satisfy
the two linear equations imposed by its bottom row. -/
@[simp]
theorem mem_periodMatrixGroup_iff {M : GL (Fin 2) R} :
    M ∈ periodMatrixGroup a b ↔
      M 0 0 = M 1 1 + b * M 1 0 ∧ M 0 1 = a * M 1 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp [coe_periodUnitMatrix, periodMulMatrix_eq]
  · intro h
    let z : QuadraticAlgebra R a b := ⟨M 1 1, M 1 0⟩
    have hz : z.periodMulMatrix = (M : Matrix (Fin 2) (Fin 2) R) := by
      rw [periodMulMatrix_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [z, h.1, h.2]
    have hu : IsUnit z := isUnit_periodMulMatrix_iff z |>.mp (hz ▸ M.isUnit)
    exact ⟨hu.unit, Units.ext (by simpa using hz)⟩

/-- **The multiplication matrices are the centralizer of `ω`.** An invertible matrix is a
quadratic multiplication matrix exactly when it commutes with `!![b, a; 1, 0]`, the matrix of
multiplication by `ω` on row coordinates in `(ω, 1)`. This holds over any commutative ring; compare
`QuadraticAlgebra.mem_cartan_iff_commute` for the column convention in the basis `(1, ω)`. -/
theorem mem_periodMatrixGroup_iff_commute {M : GL (Fin 2) R} :
    M ∈ periodMatrixGroup a b ↔ Commute (M : Matrix (Fin 2) (Fin 2) R) !![b, a; 1, 0] := by
  rw [mem_periodMatrixGroup_iff, Commute, SemiconjBy]
  constructor
  · rintro ⟨h₁, h₂⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂] <;> ring
  · intro h
    have h₁₀ : M 1 0 * b + M 1 1 = M 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
    have h₁₁ : M 1 0 * a = M 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
    exact ⟨by linear_combination -h₁₀, by linear_combination -h₁₁⟩

/-- The units of the quadratic algebra are exactly the invertible period matrices. -/
def periodUnitMatrixEquiv : (QuadraticAlgebra R a b)ˣ ≃* periodMatrixGroup a b :=
  MonoidHom.ofInjective periodUnitMatrix_injective

/-- The equivalence uses the specified period representation, not an arbitrary identification. -/
@[simp]
theorem coe_periodUnitMatrixEquiv (u : (QuadraticAlgebra R a b)ˣ) :
    (periodUnitMatrixEquiv u : GL (Fin 2) R) = periodUnitMatrix u :=
  (by rfl)

/-- `periodUnitMatrixEquiv` commutes with negation. -/
@[simp]
theorem periodUnitMatrixEquiv_neg (u : (QuadraticAlgebra R a b)ˣ) :
    periodUnitMatrixEquiv (-u) = -periodUnitMatrixEquiv u := by
  apply Subtype.ext
  simp

/-- The bottom row gives the algebra element underlying the inverse equivalence. -/
@[simp]
theorem coe_periodUnitMatrixEquiv_symm (M : periodMatrixGroup a b) :
    ((periodUnitMatrixEquiv.symm M : (QuadraticAlgebra R a b)ˣ) : QuadraticAlgebra R a b) =
      ⟨(M : GL (Fin 2) R) 1 1, (M : GL (Fin 2) R) 1 0⟩ := by
  obtain ⟨u, rfl⟩ := periodUnitMatrixEquiv.surjective M
  simp [periodMulMatrix_eq]

/-- A quadratic multiplication matrix is determined by its bottom row. -/
theorem periodMatrixGroup.ext {M M' : periodMatrixGroup a b}
    (h₁₀ : (M : GL (Fin 2) R) 1 0 = (M' : GL (Fin 2) R) 1 0)
    (h₁₁ : (M : GL (Fin 2) R) 1 1 = (M' : GL (Fin 2) R) 1 1) : M = M' := by
  apply periodUnitMatrixEquiv.symm.injective
  apply Units.ext
  rw [coe_periodUnitMatrixEquiv_symm, coe_periodUnitMatrixEquiv_symm, h₁₀, h₁₁]

/-- A quadratic multiplication matrix is determined by its bottom row `![0, 1] ᵥ* M`. -/
theorem periodMatrixGroup.ext_of_vecMul_eq {M M' : periodMatrixGroup a b}
    (h : ![0, 1] ᵥ* ((M : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      ![0, 1] ᵥ* ((M' : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) : M = M' :=
  periodMatrixGroup.ext
    (by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun h 0)
    (by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun h 1)

/-- Coefficient change on the algebra's units is the entrywise coefficient change on matrices. -/
@[simp]
theorem periodUnitMatrix_mapRingHom {S : Type*} [CommRing S] (f : R →+* S)
    (u : (QuadraticAlgebra R a b)ˣ) :
    periodUnitMatrix (Units.map (mapRingHom f a b :
      QuadraticAlgebra R a b →* QuadraticAlgebra S (f a) (f b)) u) =
      GeneralLinearGroup.map f (periodUnitMatrix u) := by
  apply Units.ext
  simpa only [coe_periodUnitMatrix, GeneralLinearGroup.map, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply] using
    (periodMulMatrix_mapRingHom f (u : QuadraticAlgebra R a b))

/-- **Coefficient change on multiplication matrices.** A ring homomorphism `f : R →+* S` sending
`a, b` to `a', b'` maps the multiplication matrices for `ω² = a + bω` entrywise to the
multiplication matrices for `ω² = a' + b'ω`. Over `R = ZMod N'` and `S = ZMod N` with `N ∣ N'`,
this is reduction of level-`N'` multiplication matrices modulo `N`. -/
def periodMatrixGroupMap {S : Type*} [CommRing S] (f : R →+* S) {a' b' : S} (ha : f a = a')
    (hb : f b = b') : periodMatrixGroup a b →* periodMatrixGroup a' b' :=
  ((GeneralLinearGroup.map f).comp (periodMatrixGroup a b).subtype).codRestrict _ fun M ↦ by
    obtain ⟨h₁, h₂⟩ := mem_periodMatrixGroup_iff.mp M.property
    simp [GeneralLinearGroup.map_apply, h₁, h₂, ← ha, ← hb]

/-- The matrix underlying `periodMatrixGroupMap f ha hb M` is the entrywise image of `M`. -/
@[simp]
theorem coe_periodMatrixGroupMap {S : Type*} [CommRing S] (f : R →+* S) {a' b' : S}
    (ha : f a = a') (hb : f b = b') (M : periodMatrixGroup a b) :
    (periodMatrixGroupMap f ha hb M : GL (Fin 2) S) = GeneralLinearGroup.map f M :=
  (rfl)

/-- `periodMatrixGroupMap` corresponds to coefficient change on units under
`periodUnitMatrixEquiv`. -/
theorem periodMatrixGroupMap_periodUnitMatrixEquiv {S : Type*} [CommRing S] (f : R →+* S)
    {a' b' : S} (ha : f a = a') (hb : f b = b') (u : (QuadraticAlgebra R a b)ˣ) :
    (periodMatrixGroupMap f ha hb (periodUnitMatrixEquiv u) : GL (Fin 2) S) =
      periodUnitMatrix (Units.map (mapRingHom f a b :
        QuadraticAlgebra R a b →* QuadraticAlgebra S (f a) (f b)) u) :=
  (periodUnitMatrix_mapRingHom f u).symm

/-- Counting the matrix group is the same as counting units in the actual quadratic algebra. -/
theorem card_periodMatrixGroup :
    Nat.card (periodMatrixGroup a b) = Nat.card (QuadraticAlgebra R a b)ˣ :=
  Nat.card_congr periodUnitMatrixEquiv.toEquiv.symm

/-- A coordinate formula for the order of the group, suitable for finite residue-ring
computations. It counts exactly the pairs whose norm is a unit. -/
theorem card_periodMatrixGroup_eq_card_norm_units :
    Nat.card (periodMatrixGroup a b) =
      Nat.card {p : R × R // IsUnit (p.1 ^ 2 + b * p.1 * p.2 - a * p.2 ^ 2)} := by
  rw [card_periodMatrixGroup]
  refine Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans
    (Equiv.subtypeEquiv (equivProd a b) ?_))
  intro z
  exact isUnit_iff_norm_isUnit.trans (by simp [norm_def, equivProd, sq, mul_assoc])

variable (R) in
/-- Over `(a, b) = (0, 0)` (where `ω² = 0`), the unipotent unit `1 + sω` has multiplication
matrix `!![1, 0; s, 1]`, giving `Multiplicative R →* periodMatrixGroup (0 : R) (0 : R)`. -/
def unipotentPeriodMatrixHom : Multiplicative R →* periodMatrixGroup (0 : R) (0 : R) where
  toFun s := periodUnitMatrixEquiv
    { val := ⟨1, s.toAdd⟩
      inv := ⟨1, -s.toAdd⟩
      val_inv := by ext <;> simp
      inv_val := by ext <;> simp }
  map_one' := by rw [← map_one periodUnitMatrixEquiv]; congr 1; apply Units.ext; ext <;> simp
  map_mul' s t := by
    rw [← map_mul periodUnitMatrixEquiv]; congr 1; apply Units.ext; ext <;> simp [add_comm]

/-- Underlying `2 × 2` matrix of `unipotentPeriodMatrixHom R s`. -/
@[simp]
theorem coe_unipotentPeriodMatrixHom (s : Multiplicative R) :
    (((unipotentPeriodMatrixHom R s :
        periodMatrixGroup (0 : R) (0 : R)) : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![1, 0; s.toAdd, 1] := by
  simp [unipotentPeriodMatrixHom, periodMulMatrix_eq]

/-- `periodUnitMatrixEquiv.symm` sends `unipotentPeriodMatrixHom R s` to the unit `1 + sω`. -/
theorem val_periodUnitMatrixEquiv_symm_unipotentPeriodMatrixHom (s : Multiplicative R) :
    ((periodUnitMatrixEquiv.symm (unipotentPeriodMatrixHom R s) :
      (QuadraticAlgebra R 0 0)ˣ) : QuadraticAlgebra R 0 0) = ⟨1, s.toAdd⟩ := by
  simp

end QuadraticAlgebra
