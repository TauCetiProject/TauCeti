/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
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

For tableau straightening, this identity is combined with the identification of the belt terms
and the inclusion of the belt symmetrizer in a strictly higher shape ideal.

## References

* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), proof of Lemma 3.12.
-/

public section

open scoped Pointwise

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ} {W : Type*} [Group W]
  (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (J K : Set (Fin (n - 1)))
  [Fintype (cs.parabolic J)] [Fintype (cs.parabolic K)]

open scoped Classical in
omit [Fintype (cs.parabolic J)] in
/-- Expanding the row shuffle gives the weighted PBW sum over the set product `W_J W_K`.
Each element occurs once because the parabolic factorization is unique and length additive. -/
theorem parabolicEigenSum_mul_sum_eq_sum_parabolicProduct [Finite (cs.parabolic J)]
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
  have hterm (x : cs.parabolic J)
      (y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i}) :
      (a ^ cs.length (x : W) • Tw q cs x) *
          (a ^ cs.length (y.val : W) • Tw q cs y.val) =
        a ^ cs.length ((x : W) * y.val) • Tw q cs ((x : W) * y.val) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      Tw_mul_Tw cs (cs.length_mul_of_forall_not_isLeftDescent x.property y.property),
      ← pow_add, cs.length_mul_of_forall_not_isLeftDescent x.property y.property]
  simp_rw [hterm]
  have h := Fintype.sum_equiv (cs.parabolicProductEquiv J K)
    (fun p ↦ a ^ cs.length ((p.1 : W) * p.2.val) •
      Tw q cs ((p.1 : W) * p.2.val))
    (fun z ↦ a ^ cs.length (z : W) • Tw q cs z) (fun p ↦ by simp)
  simpa only [Fintype.sum_prod_type] using h

open scoped Classical in
/-- The parabolic shuffle identity: both sides are the weighted PBW sum over `W_J W_K`.
At `a = q`, row and belt subgroups give the algebraic Garnir identity. -/
theorem parabolicEigenSum_mul_sum_eq_sum_mul_parabolicEigenSum (a : R) :
    parabolicEigenSum (q := q) cs J a *
        (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
          a ^ cs.length (y.val : W) • Tw q cs y.val) =
      (∑ x : {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)},
        a ^ cs.length (x.val : W) • Tw q cs x.val) * parabolicEigenSum cs K a := by
  classical
  let _ := Fintype.ofEquiv _ (cs.parabolicProductEquiv J K)
  rw [parabolicEigenSum_mul_sum_eq_sum_parabolicProduct, parabolicEigenSum_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hterm (x : {u : cs.parabolic J // cs.IsMinimalCosetRep K (u : W)})
      (y : cs.parabolic K) :
      (a ^ cs.length (x.val : W) • Tw q cs x.val) *
          (a ^ cs.length (y : W) • Tw q cs y) =
        a ^ cs.length ((x.val : W) * y) • Tw q cs ((x.val : W) * y) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      Tw_mul_Tw cs (cs.length_mul_of_isMinimalCosetRep x.property y.property),
      ← pow_add, cs.length_mul_of_isMinimalCosetRep x.property y.property]
  simp_rw [hterm]
  conv_rhs => rw [Finset.sum_comm]
  have h := Fintype.sum_equiv (cs.parabolicProductEquivRight J K)
    (fun p ↦ a ^ cs.length ((p.1.val : W) * p.2) •
      Tw q cs ((p.1.val : W) * p.2))
    (fun z ↦ a ^ cs.length (z : W) • Tw q cs z) (fun p ↦ by simp)
  simpa only [Fintype.sum_prod_type] using h.symm

open scoped Classical in
omit [Fintype (cs.parabolic J)] in
/-- Each PBW element in the row shuffle product occurs once, with coefficient `a ^ length w`;
all coefficients outside `W_J W_K` vanish. -/
@[simp]
theorem basisTw_repr_parabolicEigenSum_mul_sum [Finite (cs.parabolic J)] (a : R) (w : W) :
    (basisTw q cs).repr
        (parabolicEigenSum cs J a *
          (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
            a ^ cs.length (y.val : W) • Tw q cs y.val)) w =
      if w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)
        then a ^ cs.length w else 0 := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofEquiv _ (cs.parabolicProductEquiv J K)
  rw [parabolicEigenSum_mul_sum_eq_sum_parabolicProduct, map_sum]
  have hrepr (z : W) : (basisTw q cs).repr (Tw q cs z) w = if z = w then 1 else 0 := by
    rw [← coe_basisTw, Module.Basis.repr_self_apply]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    hrepr, smul_eq_mul]
  by_cases hw : w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)
  · rw [ite_eq_left hw, Finset.sum_eq_single (⟨w, hw⟩ :
        {w : W // w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)})]
    · simp
    · intro z _ hz
      have hne : (z : W) ≠ w := fun h ↦ hz (Subtype.ext h)
      simp [hne]
    · simp
  · have hne (z : {w : W //
        w ∈ (cs.parabolic J : Set W) * (cs.parabolic K : Set W)}) : (z : W) ≠ w :=
      fun h ↦ hw (h ▸ z.property)
    simp [hw, hne]

open scoped Classical in
omit [Fintype (cs.parabolic J)] in
/-- The row shuffle product lies in the two-sided ideal of the belt symmetrizer, integrally:
no invertibility assumption on a symmetrizer normalization is required. -/
theorem parabolicEigenSum_mul_sum_mem_span [Finite (cs.parabolic J)] (a : R) :
    parabolicEigenSum (q := q) cs J a *
        (∑ y : {v : cs.parabolic K // ∀ i ∈ J, ¬ cs.IsLeftDescent (v : W) i},
          a ^ cs.length (y.val : W) • Tw q cs y.val) ∈
      TwoSidedIdeal.span {parabolicEigenSum cs K a} := by
  let _ := Fintype.ofFinite (cs.parabolic J)
  rw [parabolicEigenSum_mul_sum_eq_sum_mul_parabolicEigenSum]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)

end TauCeti.TypeAHeckeAlgebra
