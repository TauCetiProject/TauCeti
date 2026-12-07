/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.CyclicVector
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent
import TauCeti.Algebra.SkewMonoidAlgebra.Division
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Cyclic presentations of difference modules

Express the first iterate beyond a cyclic basis in that basis. The resulting monic skew
polynomial generates the left annihilator of the cyclic vector in the skew Laurent operator ring.
The cyclic module is thus the quotient by that principal left ideal. The coefficient at exponent
zero is nonzero over a nontrivial coefficient ring. Over a valued field the two end
coefficients therefore contribute the endpoints of the Newton polygon.

The presentation uses `IsCyclicVector.basis` and `FrobeniusModuleCat.skewLaurentEquivalence`.
For the difference-equation presentation, see Ramis, Sauloy and Zhang,
*Local analytic classification of q-difference equations*, §2.1.1.
-/

open CategoryTheory Module Multiplicative SkewMonoidAlgebra

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.FrobeniusModuleCat

variable {K : Type*} [CommRing K] [MulSemiringAction (Multiplicative ℤ) K]

attribute [local instance] skewLaurentNatAction

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "Diff" => FrobeniusModuleCat (σ : K →+* K)
local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

variable {n : ℕ}

private theorem skewLaurentObjAddEquiv_symm_single_natCast_smul
    (M : Diff) (i : ℕ) (a : K) (x : (skewLaurentEquivalence K).functor.obj M) :
    M.skewLaurentObjAddEquiv.symm (single (ofAdd (i : ℤ)) a • x) =
      a • (M.frobenius^[i]) (M.skewLaurentObjAddEquiv.symm x) := by
  have hpow (j : ℕ) :
      M.skewLaurentObjAddEquiv.symm ((shiftUnit K : D) ^ j • x) =
        M.frobenius^[j] (M.skewLaurentObjAddEquiv.symm x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul, skewLaurentObjAddEquiv_symm_shiftUnit_smul, ih,
        Function.iterate_succ_apply']
  have hs : single (ofAdd (i : ℤ)) a = single 1 a * (shiftUnit K : D) ^ i := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, coe_shiftUnit_zpow]
    simp [single_mul_single]
  rw [hs, mul_smul, skewLaurentObjAddEquiv_symm_single_one_smul, hpow]

private theorem cyclicBasis_apply {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) (i : Fin n) :
    h.basis i = M.frobenius^[i.val] v :=
  (congrFun h.coe_basis i).trans
    (congrFun (AddMonoid.End.coe_pow M.carrier M.frobenius.toAddMonoidHom i.val) v)

/-- The monic relation of a cyclic vector, obtained by subtracting the cyclic basis expansion
of the next iterate from the monomial of degree `n`. -/
public noncomputable def cyclicOperator
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) : SkewPolynomial K :=
  SkewPolynomial.monomial n 1 -
    ∑ i : Fin n, SkewPolynomial.monomial (i : ℕ)
      (h.basis.repr (M.frobenius^[n] v) i)

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem coeff_sum_monomial_fin (c : Fin n → K) (j : ℕ) :
    (∑ i : Fin n, SkewPolynomial.monomial (i : ℕ) (c i) : SkewPolynomial K).coeff j =
      if hj : j < n then c ⟨j, hj⟩ else 0 := by
  classical
  unfold SkewPolynomial.coeff
  rw [← coeffAddEquiv_apply, _root_.map_sum, Finset.sum_apply']
  simp only [coeffAddEquiv_apply, SkewPolynomial.monomial_def, coeff_single_apply,
    ofAdd.injective.eq_iff]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun e ↦ hb (Fin.ext e))
    · simp
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by have := i.isLt; omega)

/-- The coefficients below the leading term are the negatives of the coordinates of the
next iterate. At the leading exponent the coefficient is one, and above it they vanish. -/
public theorem coeff_cyclicOperator
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) (j : ℕ) :
    (cyclicOperator h).coeff j =
      if hj : j < n then -h.basis.repr (M.frobenius^[n] v) ⟨j, hj⟩
      else if j = n then 1 else 0 := by
  rw [cyclicOperator, SkewPolynomial.coeff_sub, SkewPolynomial.coeff_monomial,
    coeff_sum_monomial_fin]
  by_cases hj : j < n
  · have hn : n ≠ j := by omega
    simp [hj, hn]
  · simp [hj, eq_comm]

/-- The coefficient of the cyclic operator at the leading exponent is one. -/
@[simp] public theorem coeff_cyclicOperator_self
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    (cyclicOperator h).coeff n = 1 := by
  simp [coeff_cyclicOperator]

/-- Over a nontrivial ring the cyclic operator has a nonzero constant coefficient. -/
public theorem coeff_cyclicOperator_zero_ne_zero
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) [Nontrivial K] :
    (cyclicOperator h).coeff 0 ≠ 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  let : NeZero n := ⟨hn⟩
  have hcoe : (⇑M.frobeniusEquiv : M.carrier → M.carrier) = M.frobenius :=
    funext M.frobeniusEquiv_apply
  have hb (i : Fin n) : h.basis i = M.frobeniusEquiv^[i.val] v := by
    rw [hcoe, cyclicBasis_apply h]
  rw [coeff_cyclicOperator, dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n)), ← hcoe,
    neg_ne_zero]
  exact M.frobeniusEquiv.repr_iterate_zero_ne_zero h.basis hb

/-- The Laurent image of the cyclic operator annihilates the chosen cyclic vector. -/
@[simp] public theorem cyclicOperator_smul_eq_zero
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    SkewPolynomial.toLaurent K (cyclicOperator h) • M.skewLaurentObjAddEquiv v = 0 := by
  apply M.skewLaurentObjAddEquiv.symm.injective
  simp only [cyclicOperator, map_sub, _root_.map_sum, SkewPolynomial.toLaurent_monomial,
    sub_smul, Finset.sum_smul, skewLaurentObjAddEquiv_symm_single_natCast_smul,
    AddEquiv.symm_apply_apply, one_smul, map_zero]
  simp only [← cyclicBasis_apply h]
  rw [h.basis.sum_repr, sub_self]

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem sum_single_coeff_of_window (r : D)
    (hr : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) :
    (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (r.coeff (ofAdd (i.val : ℤ)))) = r := by
  classical
  let e : Fin n ↪ Multiplicative ℤ :=
    ⟨fun i ↦ ofAdd (i.val : ℤ), fun _ _ h ↦ Fin.ext (by exact_mod_cast ofAdd.injective h)⟩
  have hs : r.coeff.support ⊆ Finset.univ.map e := by
    intro j hj
    obtain ⟨j, rfl⟩ := ofAdd.surjective j
    have hj' : ¬ (j < 0 ∨ (n : ℤ) ≤ j) := fun h ↦ Finsupp.mem_support_iff.mp hj (hr j h)
    exact Finset.mem_map.mpr ⟨⟨j.toNat, by omega⟩, Finset.mem_univ _,
      congrArg ofAdd (Int.toNat_of_nonneg (by omega))⟩
  calc
    _ = ∑ j ∈ Finset.univ.map e, single j (r.coeff j) := (Finset.sum_map _ _ _).symm
    _ = r.coeff.sum single := (Finsupp.sum_of_support_subset _ hs _ (fun j _ ↦ single_zero j)).symm
    _ = r := sum_coeff_single r

private theorem eq_zero_of_smul_cyclicVector_of_window
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) {r : D}
    (hr : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0)
    (hz : r • M.skewLaurentObjAddEquiv v = 0) : r = 0 := by
  have he := congrArg M.skewLaurentObjAddEquiv.symm hz
  rw [← sum_single_coeff_of_window r hr] at he
  simp only [Finset.sum_smul, _root_.map_sum, skewLaurentObjAddEquiv_symm_single_natCast_smul,
    AddEquiv.symm_apply_apply, ← cyclicBasis_apply h, map_zero] at he
  have hc (i : Fin n) : r.coeff (ofAdd (i.val : ℤ)) = 0 := by
    simpa only [h.basis.repr_sum_self, map_zero, Finsupp.zero_apply] using
      congrArg (fun x ↦ h.basis.repr x i) he
  rw [← sum_single_coeff_of_window r hr]
  simp only [hc, single_zero, Finset.sum_const_zero]

/-- All coefficients above the leading term vanish. -/
public theorem coeff_cyclicOperator_eq_zero_of_lt
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) {j : ℕ} (hj : n < j) :
    (cyclicOperator h).coeff j = 0 := by
  simp [coeff_cyclicOperator, not_lt_of_ge hj.le, hj.ne']

private theorem coeff_toLaurent_cyclicOperator_eq_zero
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) {i : ℤ}
    (hi : i < 0 ∨ (n : ℤ) < i) :
    (SkewPolynomial.toLaurent K (cyclicOperator h)).coeff (ofAdd i) = 0 := by
  rcases hi with hi | hi
  · exact SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ hi
  · have hi' : n < i.toNat := by omega
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ i), SkewPolynomial.coeff_toLaurent_natCast]
    exact coeff_cyclicOperator_eq_zero_of_lt h hi'

/-- The monic skew polynomial of degree `n` killing a given cyclic vector is unique. -/
public theorem eq_cyclicOperator_of_monic
    {M : Diff} {v : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v)
    {P : SkewPolynomial K} (hmonic : P.coeff n = 1) (hdeg : ∀ j, n < j → P.coeff j = 0)
    (hP : SkewPolynomial.toLaurent K P • M.skewLaurentObjAddEquiv v = 0) :
    P = cyclicOperator h := by
  apply SkewPolynomial.toLaurent_injective (R := K)
  apply sub_eq_zero.mp
  apply eq_zero_of_smul_cyclicVector_of_window h
  · intro j hj
    rw [coeff_sub, Finsupp.sub_apply]
    rcases hj with hj | hj
    · simp [SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ hj]
    · have hnj : n ≤ j.toNat := by omega
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ j),
        SkewPolynomial.coeff_toLaurent_natCast, SkewPolynomial.coeff_toLaurent_natCast]
      rcases hnj.eq_or_lt with he | he
      · simp [← he, hmonic]
      · simp [hdeg _ he, coeff_cyclicOperator_eq_zero_of_lt h he]
  · rw [sub_smul, hP, cyclicOperator_smul_eq_zero, sub_self]

/-- The operators killing a cyclic vector form the principal left ideal generated by its
monic cyclic relation. -/
public theorem smul_cyclicVector_eq_zero_iff
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) (f : D) :
    f • M.skewLaurentObjAddEquiv v = 0 ↔
      f ∈ Ideal.span {SkewPolynomial.toLaurent K (cyclicOperator h)} := by
  let P := SkewPolynomial.toLaurent K (cyclicOperator h)
  let x := M.skewLaurentObjAddEquiv v
  have hP : P • x = 0 := cyclicOperator_smul_eq_zero h
  rw [Ideal.mem_span_singleton']
  refine ⟨?_, fun ⟨q, hq⟩ ↦ by rw [← hq, mul_smul, hP, smul_zero]⟩
  intro hf
  have hfx : f • x = 0 := hf
  -- Shift the dividend into nonnegative exponents before dividing.
  obtain ⟨b, hb⟩ := (f.support.finite_toSet.image Multiplicative.toAdd).bddBelow
  let u := shiftUnit K ^ (-b)
  have hlo (i : ℤ) (hi : i < 0) : ((u : D) * f).coeff (ofAdd i) = 0 := by
    have hc : f.coeff (ofAdd (b + i)) = 0 := by
      by_contra hn
      have hbi : b ≤ b + i := hb ⟨ofAdd (b + i), mem_support_iff.mpr hn, rfl⟩
      omega
    simp only [u, coe_shiftUnit_zpow, coeff_single_mul, ← ofAdd_neg, ← ofAdd_add,
      neg_neg, hc, smul_zero, mul_zero]
  have hmonic : P.coeff (ofAdd (n : ℤ)) = 1 := by simp [P]
  obtain ⟨q, r, hqr, hr⟩ := exists_eq_mul_add_of_monic hmonic
    (fun _ hi ↦ coeff_toLaurent_cyclicOperator_eq_zero h hi) (b := 0) hlo
  have hrx : r • x = 0 := by
    have he := congrArg (fun a : D ↦ a • x) hqr
    simpa only [add_smul, mul_smul, hP, hfx, smul_zero, zero_add] using he.symm
  have hr0 := eq_zero_of_smul_cyclicVector_of_window h
    (fun i hi ↦ hr i (by simpa only [zero_add] using hi)) hrx
  rw [hr0, add_zero] at hqr
  refine ⟨↑u⁻¹ * q, ?_⟩
  rw [mul_assoc, ← hqr, ← mul_assoc, Units.inv_mul, one_mul]

private theorem surjective_toSpanSingleton_cyclicVector
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    Function.Surjective (LinearMap.toSpanSingleton D ((skewLaurentEquivalence K).functor.obj M)
      (M.skewLaurentObjAddEquiv v)) := by
  intro y
  let y' := M.skewLaurentObjAddEquiv.symm y
  refine ⟨∑ i : Fin n, single (ofAdd (i.val : ℤ)) (h.basis.repr y' i), ?_⟩
  apply M.skewLaurentObjAddEquiv.symm.injective
  simp only [LinearMap.toSpanSingleton_apply, _root_.map_sum,
    skewLaurentObjAddEquiv_symm_single_natCast_smul, AddEquiv.symm_apply_apply,
    ← cyclicBasis_apply h]
  exact h.basis.sum_repr y'

/-- The quotient by the cyclic relation is isomorphic to the module over skew Laurent
operators. The quotient class of an operator maps to its value on the chosen cyclic vector. -/
public noncomputable def cyclicPresentation
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    (D ⧸ Ideal.span {SkewPolynomial.toLaurent K (cyclicOperator h)}) ≃ₗ[D]
      (skewLaurentEquivalence K).functor.obj M :=
  let f := LinearMap.toSpanSingleton D ((skewLaurentEquivalence K).functor.obj M)
    (M.skewLaurentObjAddEquiv v)
  have hker : LinearMap.ker f = Ideal.span {SkewPolynomial.toLaurent K (cyclicOperator h)} :=
    SetLike.ext fun a ↦ (LinearMap.mem_ker (f := f)).trans (smul_cyclicVector_eq_zero_iff h a)
  (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivOfSurjective (surjective_toSpanSingleton_cyclicVector h))

/-- The cyclic presentation evaluates an operator on the chosen cyclic vector. -/
@[simp] public theorem cyclicPresentation_apply_mk
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) (f : D) :
    cyclicPresentation h (Submodule.Quotient.mk f) = f • M.skewLaurentObjAddEquiv v := by
  rw [cyclicPresentation, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact LinearMap.toSpanSingleton_apply _ _ _ _

end TauCeti.FrobeniusModuleCat
