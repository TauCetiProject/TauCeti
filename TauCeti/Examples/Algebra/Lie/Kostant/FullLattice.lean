/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.RankOne
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.Straightening
public import TauCeti.Examples.LinearAlgebra.RootSystem.Component.BaseChange
import TauCeti.Algebra.Lie.UniversalEnveloping.Commutation
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootCollection.Basic

/-!
# The full-lattice Kostant basis for no roots, two roots and A₁ × A₁

These examples evaluate `RootPairing.ChevalleyLieAlgebra.kostantFormBasis`, for a supplied table of
Chevalley constants, in three cases.

* Without roots, the basis consists of the products of binomial coefficients of the Cartan vectors.
* With two roots, in the order lowering, toral, raising, it is the rank-one basis
  `RootPairing.ChevalleyLieAlgebra.rankOneKostantBasis`.
* For A₁ × A₁ with simple roots `α` and `β`, the misordered product `F_α E_β E_α` is the
  difference of two basis vectors.
-/

public section

open Module RootPairing RootPairing.ChevalleyLieAlgebra TauCeti.Associative
  TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace TauCeti.Examples.KostantFullLattice

attribute [local instance] TauCeti.moduleNNRat

section General

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {r : ℕ}

/-- Without roots the basis vectors are the products of toral binomials. -/
example [IsEmpty ι] (c : P.ChevalleyConstants) (bY : Basis (Fin r) ℤ Y) (a : Fin r → ℕ) :
    (kostantFormBasis c bY (Equiv.emptySum ι (Fin r)).symm a :
      _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) =
      (List.ofFn fun j ↦ Ring.choose
        (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))) (a j)).prod := by
  simp [SubmonoidClass.coe_list_prod, List.map_ofFn, Function.comp_def]

/-- The enumeration of two roots and `r` toral directions in the order lowering root, toral
directions, raising root. -/
noncomputable def rankOneEnumeration (t : Fin 2 ≃ ι) : Fin (r + 2) ≃ ι ⊕ Fin r :=
  Equiv.ofBijective (Fin.cons (.inl (t 0)) (Fin.snoc .inr (.inl (t 1)) : Fin (r + 1) → ι ⊕ Fin r))
    ⟨by
      rw [Fin.cons_injective_iff, Fin.snoc_injective_iff]
      refine ⟨?_, Sum.inr_injective, by simp⟩
      rintro ⟨k, hk⟩
      induction k using Fin.lastCases <;> simp at hk,
    by
      rintro (i | j)
      · obtain ⟨k, rfl⟩ := t.surjective i
        fin_cases k
        · exact ⟨0, by simp⟩
        · exact ⟨(Fin.last r).succ, by simp⟩
      · exact ⟨j.castSucc.succ, by simp⟩⟩

@[simp]
theorem rankOneEnumeration_zero (t : Fin 2 ≃ ι) :
    rankOneEnumeration (r := r) t 0 = .inl (t 0) :=
  (Equiv.ofBijective_apply _ _ _).trans (Fin.cons_zero _ _)

@[simp]
theorem rankOneEnumeration_castSucc_succ (t : Fin 2 ≃ ι) (j : Fin r) :
    rankOneEnumeration t j.castSucc.succ = .inr j :=
  (Equiv.ofBijective_apply _ _ _).trans ((Fin.cons_succ _ _ _).trans (Fin.snoc_castSucc _ _ _))

@[simp]
theorem rankOneEnumeration_last (t : Fin 2 ≃ ι) :
    rankOneEnumeration t (Fin.last (r + 1)) = .inl (t 1) := by
  rw [← Fin.succ_last]
  exact (Equiv.ofBijective_apply _ _ _).trans ((Fin.cons_succ _ _ _).trans (Fin.snoc_last _ _))

/-- With two roots and the order lowering, toral, raising, the basis is the rank-one basis. -/
theorem kostantFormBasis_rankOneEnumeration [Finite ι] (c : P.ChevalleyConstants)
    (bY : Basis (Fin r) ℤ Y) (t : Fin 2 ≃ ι) (p : (ℕ × (Fin r → ℕ)) × ℕ) :
    kostantFormBasis c bY (rankOneEnumeration t)
        (Fin.cons p.1.1 (Fin.snoc p.1.2 p.2 : Fin (r + 1) → ℕ)) =
      rankOneKostantBasis c bY t p := by
  have hlast : (Fin.cons p.1.1 (Fin.snoc p.1.2 p.2 : Fin (r + 1) → ℕ) : Fin (r + 2) → ℕ)
      (Fin.last (r + 1)) = p.2 := by
    rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  apply Subtype.ext
  rw [coe_rankOneKostantBasis, rankOneKostantMonomial_def, kostantFormBasis_apply,
    SubmonoidClass.coe_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons, List.ofFn_succ',
    List.prod_concat]
  simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, hlast,
    Fin.succ_last, rankOneEnumeration_zero, rankOneEnumeration_castSucc_succ,
    rankOneEnumeration_last, coe_kostantGenerator_inl, coe_kostantGenerator_inr, mul_assoc]

end General

/-! ### A₁ × A₁ -/

section Product

open RootComponents

variable (c : datum.ChevalleyConstants)

local notation "x[" i "]" =>
  _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c (i : Fin 4))
local notation "h[" j "]" => _root_.UniversalEnvelopingAlgebra.ι ℚ
  ((1 : ℚ) ⊗ₜ[ℤ] cartan c (Pi.basisFun ℤ (Fin 2) j))

/-- The basis vectors for A₁ × A₁, with the roots `α, -α, β, -β` before the toral directions. -/
theorem coe_kostantFormBasis_datum (a : Fin 6 → ℕ) :
    (kostantFormBasis c (Pi.basisFun ℤ (Fin 2)) (finSumFinEquiv (m := 4) (n := 2)).symm a :
      _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) =
      dividedPower (a 0) x[0] * dividedPower (a 1) x[1] * dividedPower (a 2) x[2] *
        dividedPower (a 3) x[3] * Ring.choose h[0] (a 4) * Ring.choose h[1] (a 5) := by
  have h0 : (finSumFinEquiv (m := 4) (n := 2)).symm 0 = .inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 4) (n := 2)).symm 1 = .inl 1 := rfl
  have h2 : (finSumFinEquiv (m := 4) (n := 2)).symm 2 = .inl 2 := rfl
  have h3 : (finSumFinEquiv (m := 4) (n := 2)).symm 3 = .inl 3 := rfl
  have h4 : (finSumFinEquiv (m := 4) (n := 2)).symm 4 = .inr 0 := rfl
  have h5 : (finSumFinEquiv (m := 4) (n := 2)).symm 5 = .inr 1 := rfl
  rw [kostantFormBasis_apply, SubmonoidClass.coe_list_prod, List.map_ofFn]
  simp [List.ofFn_succ, h0, h1, h2, h3, h4, h5, mul_assoc]

/-- The misordered product `F_α E_β E_α` has the integral expansion `E_α F_α E_β - E_β H_α`. -/
theorem lowering_mul_other_mul_raising :
    x[1] * x[2] * x[0] =
      (kostantFormBasis c (Pi.basisFun ℤ (Fin 2)) (finSumFinEquiv (m := 4) (n := 2)).symm
          ![1, 1, 1, 0, 0, 0] -
        kostantFormBasis c (Pi.basisFun ℤ (Fin 2)) (finSumFinEquiv (m := 4) (n := 2)).symm
          ![0, 0, 1, 0, 1, 0] :
        _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)) := by
  have hcoroot : datum.coroot 0 = Pi.basisFun ℤ (Fin 2) 0 := by
    rw [coroot_datum, Pi.basisFun_apply]
    decide
  -- The two components commute, the opposite roots give the coroot, and `β` pairs to zero with it.
  have hcomm : x[2] * x[0] = x[0] * x[2] := by
    refine (commute_ι_root_ι_root c ?_ ?_).eq
    · simp only [Set.mem_range, root_datum]
      decide
    · simp only [root_datum]
      decide
  have hopp : x[0] * x[1] = x[1] * x[0] + (1 : ℤ) • h[0] := by
    apply mul_eq_mul_add_zsmul_of_lie_eq (RingHom.id _)
    rw [LieAlgebra.ExtendScalars.bracket_tmul, root_lie_root_of_add_eq_zero c
      (by simp only [root_datum]; decide), hcoroot, mul_one, one_smul]
  have htoral : h[0] * x[2] = x[2] * h[0] := by
    refine (commute_of_lie_eq_zero (AlgHom.id ℚ _) ?_).eq
    rw [LieAlgebra.ExtendScalars.bracket_tmul, cartan_lie_root, ← hcoroot,
      datum.root_coroot_eq_pairing, pairing_datum]
    simp
  rw [coe_kostantFormBasis_datum, coe_kostantFormBasis_datum]
  simp only [Matrix.cons_val, dividedPower_zero, dividedPower_one, Ring.choose_zero_right,
    Ring.choose_one_right, one_mul, mul_one]
  rw [mul_assoc, hcomm, ← mul_assoc, hopp, add_mul, one_smul, htoral, add_sub_cancel_right]

end Product

end TauCeti.Examples.KostantFullLattice
