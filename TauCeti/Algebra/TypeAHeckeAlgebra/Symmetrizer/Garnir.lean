/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Eigenspace
public import TauCeti.GroupTheory.Coxeter.Parabolic.Product

/-!
# The parabolic shuffle identity for Garnir relations

For two standard parabolic subgroups `W_J` and `W_K`, the weighted sum over the set product
`W_J W_K` can be expanded from either side. Consequently, multiplying the weighted parabolic sum
`C_J(a)` by the weighted shuffle sum in `W_K` is a left multiple of `C_K(a)`. For the row and
belt subgroups this is the algebraic identity used in Murphy's Garnir straightening argument.

The subgroups need not be nested. The shuffle representatives are minimal for the other
parabolic subgroup, and all products in the expansions are length additive. Thus the identity
holds for every weight `a`, over every commutative coefficient ring, without dividing by a
quantum factorial or assuming the Hecke quadratic equation for `a`. In particular it remains
valid at singular parameters. The PBW coefficient formula records that each element of the
set product occurs exactly once.

At a root of the Hecke quadratic, the shuffle product also retains the right eigenvalue
equations for row generators distant from the belt. The final factorization theorem therefore
retains these outside row factors in a larger parabolic symmetrizer, without dividing by a
quantum factorial. Identifying these terms with strictly higher Murphy shapes is a further
straightening step.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

open scoped Pointwise

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ} {W : Type*} [Group W]
  (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (J K : Set (Fin (n - 1)))
  [Finite (cs.parabolic J)]
  [Fintype {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i}]

/-- Expanding the row shuffle gives the weighted PBW sum over the set product `W_J W_K`.
Each element occurs once because the parabolic factorization is unique and length additive. -/
theorem parabolicEigenSum_mul_sum_eq_sum_parabolic_mul_parabolic
    [Fintype {w : W // w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)}]
    (a : R) :
    parabolicEigenSum (q := q) cs J a *
      (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
        a ^ cs.length (y.val : W) • Tw q cs y.val) =
      ∑ z : {w : W // w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)},
        a ^ cs.length (z : W) • Tw q cs z := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  rw [parabolicEigenSum_eq_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp_rw [fun (x : cs.parabolic J)
    (y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i}) ↦
      smul_Tw_mul_smul_Tw_of_length_eq_add (q := q) cs a
        (cs.length_mul_of_forall_not_isLeftDescent x.property y.property)]
  have h := Fintype.sum_equiv (cs.parabolicProdEquivMulParabolic J K)
    (fun p ↦ a ^ cs.length ((p.1 : W) * p.2.val) •
      Tw q cs ((p.1 : W) * p.2.val))
    (fun z ↦ a ^ cs.length (z : W) • Tw q cs z) (fun p ↦ by simp)
  simpa only [Fintype.sum_prod_type] using h

/-- The parabolic shuffle identity: both sides are the weighted PBW sum over `W_J W_K`.
At `a = q`, row and belt subgroups give the algebraic Garnir identity. -/
theorem parabolicEigenSum_mul_sum_eq_sum_mul_parabolicEigenSum [Finite (cs.parabolic K)]
    [Fintype {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)}] (a : R) :
    parabolicEigenSum (q := q) cs J a *
        (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
          a ^ cs.length (y.val : W) • Tw q cs y.val) =
      (∑ x : {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)},
        a ^ cs.length (x.val : W) • Tw q cs x.val) * parabolicEigenSum cs K a := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofFinite (cs.parabolic K)
  let _ := Fintype.ofEquiv _ (cs.parabolicProdEquivMulParabolic J K)
  rw [parabolicEigenSum_mul_sum_eq_sum_parabolic_mul_parabolic, parabolicEigenSum_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [fun (x : {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)})
    (y : cs.parabolic K) ↦ smul_Tw_mul_smul_Tw_of_length_eq_add (q := q) cs a
      (cs.length_mul_of_isMinimalCosetRep x.property y.property)]
  conv_rhs => rw [Finset.sum_comm]
  have h := Fintype.sum_equiv (cs.minimalCosetRepProdParabolicEquivMulParabolic J K)
    (fun p ↦ a ^ cs.length ((p.1.val : W) * p.2) •
      Tw q cs ((p.1.val : W) * p.2))
    (fun z ↦ a ^ cs.length (z : W) • Tw q cs z) (fun p ↦ by simp)
  simpa only [Fintype.sum_prod_type] using h.symm

/-- Each PBW element in the row shuffle product occurs once, with coefficient `a ^ length w`;
all coefficients outside `W_J W_K` vanish. -/
@[simp]
theorem basisTw_repr_parabolicEigenSum_mul_sum (a : R) (w : W)
    [Decidable (w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W))] :
    (basisTw q cs).repr
        (parabolicEigenSum cs J a *
          (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
            a ^ cs.length (y.val : W) • Tw q cs y.val)) w =
      if w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)
        then a ^ cs.length w else 0 := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofEquiv _ (cs.parabolicProdEquivMulParabolic J K)
  rw [parabolicEigenSum_mul_sum_eq_sum_parabolic_mul_parabolic, basisTw_repr_sum_subtype]

/-- The row shuffle product lies in the two-sided ideal of the belt symmetrizer, integrally:
no invertibility assumption on a symmetrizer normalization is required. -/
theorem parabolicEigenSum_mul_sum_mem_span [Finite (cs.parabolic K)] (a : R) :
    parabolicEigenSum (q := q) cs J a *
        (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
          a ^ cs.length (y.val : W) • Tw q cs y.val) ∈
      TwoSidedIdeal.span {parabolicEigenSum cs K a} := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  rw [parabolicEigenSum_mul_sum_eq_sum_mul_parabolicEigenSum]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)

end TauCeti.TypeAHeckeAlgebra

namespace CoxeterSystem

open TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ} {W : Type*} [Group W]
  (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (J K : Set (Fin (n - 1)))
  [Finite (cs.parabolic J)]
  [Fintype {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i}]

/-- A Garnir shuffle retains the row factors supported away from the belt. More generally,
if every generator of `L` is either in `K` or in `J` and distant from `K`, the row shuffle
product is a left multiple of `C_L(a)`. This holds integrally for either Hecke root. -/
theorem exists_mul_parabolicEigenSum_eq_parabolicEigenSum_mul_sum
    [Finite (cs.parabolic K)] (L : Set (Fin (n - 1))) [Finite (cs.parabolic L)]
    {a : R} (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1)
    (hL : ∀ i ∈ L, i ∈ K ∨ i ∈ J ∧
      ∀ j ∈ K, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    ∃ z, z * parabolicEigenSum cs L a =
      parabolicEigenSum (q := q) cs J a *
        (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
          a ^ cs.length (y.val : W) • Tw q cs y.val) := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  apply exists_mul_parabolicEigenSum_of_forall_mul_T_eq_smul cs
  intro i hi
  rcases hL i hi with hiK | ⟨hiJ, hiK⟩
  · rw [parabolicEigenSum_mul_sum_eq_sum_mul_parabolicEigenSum,
      mul_assoc, parabolicEigenSum_mul_T cs K ha hiK, mul_smul_comm]
  · have hc : Commute (T (R := R) q i)
        (∑ y : {v : cs.parabolic K // ∀ j ∈ J, ¬ cs.IsLeftDescent (v : W) j},
          a ^ cs.length (y.val : W) • Tw q cs y.val) := by
      apply Commute.sum_right
      intro y _
      apply Commute.smul_right
      have hmem := Tw_mem_parabolic (q := q) cs y.val.property
      rw [parabolic_def] at hmem
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hmem
      rintro _ ⟨j, hj, rfl⟩
      exact commute_T (hiK j hj)
    rw [mul_assoc, ← hc.eq, ← mul_assoc, parabolicEigenSum_mul_T cs J ha hiJ,
      smul_mul_assoc]

end CoxeterSystem
