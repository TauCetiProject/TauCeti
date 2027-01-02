/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.TensorProduct
import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic

/-!
# The semiring of regular-form classes

Orthogonal sum and tensor product make the isometry classes of regular finite-dimensional
quadratic forms over a field of characteristic different from two into a commutative semiring.
The essential compatibility is the isometry distributing tensor product over orthogonal product.

The rank is compatible with both operations, so it is packaged as a semiring homomorphism to the
natural numbers. This is the dimension map from which parity invariants can be obtained by
composition.

## Main results

* `TauCeti.instCommSemiringRegularFormClass`: the commutative semiring structure.
* `TauCeti.RegularFormClass.rankHom`: rank as a semiring homomorphism to `ℕ`.
* `TauCeti.RegularFormClass.mk_const_one`: the diagonal form `⟨1, …, 1⟩` of rank `n` is the
  image `n⟨1⟩` of `n` in the semiring.
* `TauCeti.RegularFormClass.mk_rankOne_add_mk_rankOne`: if `⟨a, b⟩` represents the unit `c`, then
  `⟨a⟩ + ⟨b⟩ = ⟨c⟩ + ⟨a b c⟩`.
* `TauCeti.RegularFormClass.one_add_mk_rankOne_mul_one_add_mk_rankOne`: if `⟨x, z⟩` represents the
  unit `e`, then `⟨1, x⟩ ⊗ ⟨1, z⟩ ≅ ⟨1, e⟩ ⊗ ⟨1, x z⟩`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter II, §1.
-/

public section

open QuadraticMap QuadraticForm

namespace TauCeti

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-! ### Distributivity -/

/-- Tensor product distributes over concatenation of presentations, up to isometry of the
presented forms. -/
theorem equivalent_presentedForm_tmul_append (p q r : RegularFormPresentation K) :
    (presentedForm (p.tmul (q.append r))).Equivalent
      (presentedForm ((p.tmul q).append (p.tmul r))) :=
  QuadraticMap.Equivalent.trans (equivalent_presentedForm_tmul p (q.append r)) <|
    QuadraticMap.Equivalent.trans
      (QuadraticMap.Equivalent.tmul
        (⟨QuadraticMap.IsometryEquiv.refl (presentedForm p)⟩ :
          (presentedForm p).Equivalent (presentedForm p))
        (equivalent_presentedForm_append_prod q r)) <|
      QuadraticMap.Equivalent.trans
        (⟨QuadraticForm.IsometryEquiv.tmulProd (presentedForm p) (presentedForm q)
            (presentedForm r)⟩ :
          ((presentedForm p).tmul ((presentedForm q).prod (presentedForm r))).Equivalent
            (((presentedForm p).tmul (presentedForm q)).prod
              ((presentedForm p).tmul (presentedForm r)))) <|
        QuadraticMap.Equivalent.trans
          (QuadraticMap.Equivalent.prod
            (QuadraticMap.Equivalent.symm (equivalent_presentedForm_tmul p q))
            (QuadraticMap.Equivalent.symm (equivalent_presentedForm_tmul p r)))
          (QuadraticMap.Equivalent.symm
            (equivalent_presentedForm_append_prod (p.tmul q) (p.tmul r)))

omit [Invertible (2 : K)] in
/-- Tensoring a presentation with the empty presentation gives the empty class. -/
private lemma mk_tmul_zero (p : RegularFormPresentation K) :
    Quotient.mk (regularFormSetoid K) (p.tmul ⟨0, Fin.elim0⟩) =
      (0 : RegularFormClass K) := by
  rw [RegularFormClass.zero_def]
  apply congrArg (Quotient.mk (regularFormSetoid K))
  let h : (p.tmul ⟨0, Fin.elim0⟩).1 = 0 := by simp
  refine Sigma.ext (x := p.tmul ⟨0, Fin.elim0⟩) (y := ⟨0, Fin.elim0⟩) h ?_
  let hf : (Fin (p.tmul ⟨0, Fin.elim0⟩).1 → Kˣ) = (Fin 0 → Kˣ) :=
    congrArg (fun n ↦ Fin n → Kˣ) h
  apply (cast_eq_iff_heq (e := hf)).mp
  exact Subsingleton.elim _ _

/-! ### The commutative semiring -/

/-- Orthogonal sum and tensor product make regular-form classes a commutative semiring. -/
instance instCommSemiringRegularFormClass : CommSemiring (RegularFormClass K) := by
  let hmul_add (x y z : RegularFormClass K) : x * (y + z) = x * y + x * z := by
    refine Quotient.inductionOn₃ x y z fun p q r ↦ ?_
    rw [RegularFormClass.mk_add_mk, RegularFormClass.mk_mul_mk,
      RegularFormClass.mk_mul_mk, RegularFormClass.mk_mul_mk,
      RegularFormClass.mk_add_mk]
    exact RegularFormClass.mk_eq_mk_iff.mpr (equivalent_presentedForm_tmul_append p q r)
  let hmul_zero (x : RegularFormClass K) : x * 0 = 0 := by
    refine Quotient.inductionOn x fun p ↦ ?_
    rw [RegularFormClass.zero_def, RegularFormClass.mk_mul_mk]
    exact mk_tmul_zero p
  exact {
    left_distrib := hmul_add
    right_distrib := fun x y z ↦ by
      rw [mul_comm (x + y), hmul_add, mul_comm z x, mul_comm z y]
    zero_mul := fun x ↦ by rw [mul_comm, hmul_zero]
    mul_zero := hmul_zero
  }

omit [Invertible (2 : K)] in
/-- **The binary relation**: if the binary form `⟨a, b⟩` takes the unit value `c` at `(u, v)`,
then `⟨a, b⟩ ≅ ⟨c, a b c⟩`, so `⟨a⟩ + ⟨b⟩ = ⟨c⟩ + ⟨a b c⟩`. For `u = v = 1` this is the relation
`⟨a⟩ + ⟨b⟩ = ⟨a + b⟩ + ⟨a b (a + b)⟩` of the Witt ring. -/
theorem RegularFormClass.mk_rankOne_add_mk_rankOne {a b c : Kˣ} (u v : K)
    (h : (a : K) * u ^ 2 + b * v ^ 2 = c) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ b⟩ =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a * b * c⟩ := by
  simp only [← mk_binary, mk_eq_mk_iff, presentedForm_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Units.val_mul]
  exact ⟨(isometryEquivBinaryNormalForm (a : K) b u v c h).symm⟩

/-- If the binary form `⟨x, z⟩` takes the unit value `e` at `(u, v)`, then
`⟨1, x⟩ ⊗ ⟨1, z⟩ ≅ ⟨1, e⟩ ⊗ ⟨1, x z⟩`. -/
theorem RegularFormClass.one_add_mk_rankOne_mul_one_add_mk_rankOne {x z e : Kˣ} (u v : K)
    (h : (x : K) * u ^ 2 + z * v ^ 2 = e) :
    (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x⟩) *
        (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ z⟩) =
      (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ e⟩) *
        (1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x * z⟩) := by
  have hsum := mk_rankOne_add_mk_rankOne u v h
  rw [← mk_rankOne_mul_mk_rankOne (x * z), ← mk_rankOne_mul_mk_rankOne x z] at hsum
  rw [← mk_rankOne_mul_mk_rankOne x z]
  calc _ = 1 + (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ z⟩) +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ x⟩ *
          Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ z⟩ := by ring
    _ = _ := by rw [hsum]; ring

/-! ### Rank -/

/-- The rank of a regular-form class, as a semiring homomorphism. Orthogonal sum adds ranks and
tensor product multiplies them. -/
def RegularFormClass.rankHom : RegularFormClass K →+* ℕ where
  toFun := RegularFormClass.rank
  map_zero' := RegularFormClass.rank_zero
  map_one' := RegularFormClass.rank_one
  map_add' := RegularFormClass.rank_add
  map_mul' := RegularFormClass.rank_mul

/-- Applying the rank homomorphism computes the rank. -/
@[simp]
theorem RegularFormClass.rankHom_apply (x : RegularFormClass K) :
    RegularFormClass.rankHom x = x.rank := (rfl)

/-- The sum of `n` squares `n⟨1⟩` has rank `n`. -/
@[simp]
theorem RegularFormClass.rank_natCast (n : ℕ) : (n : RegularFormClass K).rank = n := by
  rw [← RegularFormClass.rankHom_apply, map_natCast, Nat.cast_id]

/-- The sum of `n` squares `n⟨1⟩` has rank `n`, for a numeral `n ≥ 2`. -/
@[simp]
theorem RegularFormClass.rank_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : RegularFormClass K).rank = ofNat(n) :=
  RegularFormClass.rank_natCast n

/-! ### Sums of squares -/

/-- The diagonal form `⟨1, …, 1⟩` of rank `n` is the sum of `n` squares `n⟨1⟩`. -/
@[simp]
theorem RegularFormClass.mk_const_one (n : ℕ) :
    Quotient.mk (regularFormSetoid K) ⟨n, fun _ => 1⟩ = (n : RegularFormClass K) := by
  rw [RegularFormClass.mk_const, RegularFormClass.mk_rankOne_one, nsmul_one]

end TauCeti
