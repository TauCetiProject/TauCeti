/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.RingTheory.Valuation.Center.Basic
public import Mathlib.RingTheory.FiniteType
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# The centre of a place on a ring

Let `F` be a field over `k` and `B` a commutative ring with an algebra structure on `F`, for
instance the coordinate ring of an affine curve with function field `F`. A place `P` of `F ∣ k`
is *finite on `B`* if its valuation ring contains the image of `B`. It then has a centre on `B`, the
prime ideal of the elements that vanish at `P`; in the language of valuation subrings this is
`ValuationSubring.IsCenteredAt`.

## Main results

* `TauCeti.Place.ord_pos_iff_mem_of_isCenteredAt`: the functions of `B` with a zero at `P` are the
  members of the centre.
* `TauCeti.Place.exists_algHom_isCenteredAt_ker`: a place of degree one that is finite on `B` is
  centred at the kernel of an algebra map `B →ₐ[k] k`, that is, at a rational point.
* `TauCeti.Place.finite_setOf_not_forall_mem_integers`: only finitely many places of a function
  field are not finite on a given `k`-algebra of finite type.
-/

public section

namespace TauCeti.Place

variable {k F B : Type*} [Field k] [Field F] [Algebra k F] [CommRing B] [Algebra B F]

/-- A function of `B`, nonzero in `F`, has a zero at a place centred at `p` if and only if it
belongs to `p`. -/
theorem ord_pos_iff_mem_of_isCenteredAt {P : Place k F} {p : Ideal B}
    (hP : P.integers.IsCenteredAt p) {b : B} (hb : algebraMap B F b ≠ 0) :
    0 < P.ord (algebraMap B F b) ↔ b ∈ p := by
  rw [P.integers_def] at hP
  rw [← P.valuation_lt_one_iff_ord_pos hb, hP.apply_algebraMap_lt_one_iff]

variable [Algebra k B] [IsScalarTower k B F]

/-- A place of degree one that is finite on a `k`-algebra `B` is centred at the kernel of an algebra
map `B →ₐ[k] k`: evaluation at the place. -/
theorem exists_algHom_isCenteredAt_ker (P : Place k F) (hP : P.degree = 1)
    (hB : ∀ b : B, algebraMap B F b ∈ P.integers) :
    ∃ χ : B →ₐ[k] k, P.integers.IsCenteredAt (RingHom.ker (χ : B →+* k)) := by
  let : Algebra B P.integers := P.integersAlgebra hB
  have : IsScalarTower B P.integers F := P.isScalarTower_integers hB
  have : IsScalarTower k B P.integers := .of_algebraMap_eq fun c ↦ Subtype.ext <| by
    rw [P.coe_algebraMap_constants, P.coe_algebraMap_integersAlgebra hB,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨((P.residueFieldEquivOfDegreeEqOne hP).symm : P.ResidueField →ₐ[k] k).comp
    (P.eval.comp (IsScalarTower.toAlgHom k B P.integers)), hB, fun b ↦ ?_⟩
  rw [← P.coe_algebraMap_integersAlgebra hB, ValuationSubring.coe_mem_nonunits_iff,
    ← IsLocalRing.residue_eq_zero_iff]
  simp

variable (B) in
/-- Only finitely many places of a function field `F` are not finite on a `k`-algebra `B` of finite
type. -/
theorem finite_setOf_not_forall_mem_integers [Algebra.FiniteType k B] (hF : IsFunctionField k F) :
    {P : Place k F | ¬∀ b : B, algebraMap B F b ∈ P.integers}.Finite := by
  -- such a place is a pole of a member of a finite generating set of `B`
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := B)
  refine (S.finite_toSet.biUnion fun b _ ↦
    finite_setOf_ord_neg hF (algebraMap B F b)).subset fun P hP ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  by_contra! h
  refine hP fun b ↦ ?_
  induction hS ▸ Algebra.mem_top (R := k) (x := b) using Algebra.adjoin_induction with
  | mem b hb => exact P.mem_integers_iff_ord_nonneg.mpr (h b hb)
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply]
    exact P.algebraMap_mem_integers c
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

end TauCeti.Place
