/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.CyclicVector
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Division
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Cyclic presentations of difference modules

Express the first iterate beyond a cyclic basis in that basis. The resulting monic skew
polynomial generates the left annihilator of the cyclic vector in the skew Laurent operator ring.
The cyclic module is thus the quotient by that principal left ideal. The coefficient at exponent
zero is nonzero over a nontrivial coefficient ring. Over a valued field the two end
coefficients therefore contribute the endpoints of the Newton polygon.

The presentation uses `IsCyclicVector.basis` and `FrobeniusModuleCat.skewLaurentEquivalence`.
The lemmas `laurentInfDegree_toLaurent_cyclicOperator`, `laurentSupDegree_toLaurent_cyclicOperator`
and `degWidth_toLaurent_cyclicOperator` compute the endpoint exponents and width.

The predicate `HasCyclicPresentation` allows any nonzero presenting operator and transports
along isomorphisms via `HasCyclicPresentation.of_iso`. Its sources include cyclic vectors
(`hasCyclicPresentation_of_isCyclicVector`), the unit operator for subsingleton and zero modules
(`hasCyclicPresentation_of_subsingleton` and `hasCyclicPresentation_zero`), and the cyclic vector
theorem over a field with infinite-order shift (`hasCyclicPresentation_of_not_isOfFinOrder`).

For the difference-equation presentation, see Ramis, Sauloy and Zhang,
*Local analytic classification of q-difference equations*, §2.1.1.
-/

open CategoryTheory Module Multiplicative SkewMonoidAlgebra

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti.FrobeniusModuleCat

section CommRing

variable {K : Type*} [CommRing K] [MulSemiringAction (Multiplicative ℤ) K]

attribute [local instance] skewLaurentNatAction

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "Diff" => FrobeniusModuleCat (σ : K →+* K)
local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

variable {n : ℕ}

/-- The monic relation of a cyclic vector, obtained by subtracting the cyclic basis expansion
of the next iterate from the monomial of degree `n`. -/
public noncomputable def cyclicOperator
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) : SkewPolynomial K :=
  SkewPolynomial.monomial n 1 -
    ∑ i : Fin n, SkewPolynomial.monomial (i : ℕ)
      (h.basis.repr (M.frobenius^[n] v) i)

/-- The coefficients below the leading term are the negatives of the coordinates of the
next iterate. At the leading exponent the coefficient is one, and above it they vanish. -/
public theorem coeff_cyclicOperator
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) (j : ℕ) :
    (cyclicOperator h).coeff j =
      if hj : j < n then -h.basis.repr (M.frobenius^[n] v) ⟨j, hj⟩
      else if j = n then 1 else 0 := by
  rw [cyclicOperator, SkewPolynomial.coeff_sub, SkewPolynomial.coeff_monomial,
    SkewPolynomial.coeff_sum_monomial_fin]
  by_cases hj : j < n
  · have hn : j ≠ n := by omega
    simp [hj, hn]
  · simp [hj]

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
  have hb (i : Fin n) : h.basis i = M.frobeniusEquiv^[i.val] v := by
    rw [M.coe_frobeniusEquiv]
    exact h.basis_apply_frobenius i
  rw [coeff_cyclicOperator, dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n)),
    ← M.coe_frobeniusEquiv, neg_ne_zero]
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
  rw [← LinearMap.toAddMonoidHom_coe M.frobenius]
  exact sub_eq_zero.mpr (h.sum_repr_iterate _).symm

private theorem eq_zero_of_smul_cyclicVector_of_window
    {M : Diff} {v : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) {r : D}
    (hr : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0)
    (hz : r • M.skewLaurentObjAddEquiv v = 0) : r = 0 := by
  have he := congrArg M.skewLaurentObjAddEquiv.symm hz
  rw [← sum_single_coeff_of_window r hr] at he
  simp only [Finset.sum_smul, _root_.map_sum, skewLaurentObjAddEquiv_symm_single_natCast_smul,
    AddEquiv.symm_apply_apply, map_zero] at he
  have he' : ∑ i : Fin n, r.coeff (ofAdd (i.val : ℤ)) • h.basis i = 0 := by
    simpa only [h.basis_apply_frobenius] using he
  have hc (i : Fin n) : r.coeff (ofAdd (i.val : ℤ)) = 0 := by
    simpa only [h.basis.repr_sum_self, map_zero, zero_apply] using
      congrArg (fun x ↦ h.basis.repr x i) he'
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
    rw [SkewPolynomial.coeff_toLaurent_of_nonneg _ (by omega)]
    exact coeff_cyclicOperator_eq_zero_of_lt h hi'

/-- The Laurent image of a cyclic operator is nonzero over a nontrivial coefficient ring. -/
@[simp]
public theorem toLaurent_cyclicOperator_ne_zero [Nontrivial K]
    {M : Diff} {v : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    SkewPolynomial.toLaurent K (cyclicOperator h) ≠ 0 := by
  intro hz
  have hlead : (SkewPolynomial.toLaurent K (cyclicOperator h)).coeff (ofAdd (n : ℤ)) = 1 := by
    rw [SkewPolynomial.coeff_toLaurent_natCast, coeff_cyclicOperator_self]
  rw [hz] at hlead
  simp at hlead

/-- The least exponent in the support of a cyclic operator is zero. -/
@[simp]
public theorem laurentInfDegree_toLaurent_cyclicOperator [Nontrivial K]
    {M : Diff} {v : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    (SkewPolynomial.toLaurent K (cyclicOperator h)).laurentInfDegree = 0 := by
  refine (laurentInfDegree_eq_iff (toLaurent_cyclicOperator_ne_zero h)).mpr ⟨?_, ?_⟩
  · rw [← Nat.cast_zero (R := ℤ), SkewPolynomial.coeff_toLaurent_natCast]
    exact coeff_cyclicOperator_zero_ne_zero h
  · exact fun _ hi ↦ coeff_toLaurent_cyclicOperator_eq_zero h (.inl hi)

/-- The greatest exponent in the support of a cyclic operator is its length. -/
@[simp]
public theorem laurentSupDegree_toLaurent_cyclicOperator [Nontrivial K]
    {M : Diff} {v : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    (SkewPolynomial.toLaurent K (cyclicOperator h)).laurentSupDegree = n := by
  refine (laurentSupDegree_eq_iff (toLaurent_cyclicOperator_ne_zero h)).mpr ⟨?_, ?_⟩
  · rw [SkewPolynomial.coeff_toLaurent_natCast, coeff_cyclicOperator_self]
    exact one_ne_zero
  · exact fun _ hi ↦ coeff_toLaurent_cyclicOperator_eq_zero h (.inr hi)

/-- The support width of a cyclic operator is its length. -/
@[simp]
public theorem degWidth_toLaurent_cyclicOperator [Nontrivial K]
    {M : Diff} {v : M.carrier} (h : IsCyclicVector K M.frobenius.toAddMonoidHom n v) :
    (SkewPolynomial.toLaurent K (cyclicOperator h)).degWidth = n := by
  rw [degWidth_eq_toNat_sub, laurentSupDegree_toLaurent_cyclicOperator h,
    laurentInfDegree_toLaurent_cyclicOperator h, sub_zero, Int.toNat_natCast]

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
    rw [coeff_sub, sub_apply]
    rcases hj with hj | hj
    · rw [SkewPolynomial.coeff_toLaurent_eq_zero_of_neg _ hj,
        coeff_toLaurent_cyclicOperator_eq_zero h (Or.inl hj), sub_self]
    · rcases hj.eq_or_lt with he | he
      · rw [← he, SkewPolynomial.coeff_toLaurent_natCast, SkewPolynomial.coeff_toLaurent_natCast,
          hmonic, coeff_cyclicOperator_self, sub_self]
      · rw [SkewPolynomial.coeff_toLaurent_of_nonneg _ (by omega), hdeg _ (by omega),
          coeff_toLaurent_cyclicOperator_eq_zero h (Or.inr he), sub_self]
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
    skewLaurentObjAddEquiv_symm_single_natCast_smul, AddEquiv.symm_apply_apply]
  rw [← LinearMap.toAddMonoidHom_coe M.frobenius]
  exact h.sum_repr_iterate y'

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

public section

/-- The skew Laurent module of `M` is isomorphic to `D ⧸ D P` for some nonzero skew Laurent
operator `P`. -/
abbrev HasCyclicPresentation (M : Diff) : Prop :=
  ∃ P : D, P ≠ 0 ∧
    Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M)

/-- A cyclic vector supplies a presentation by its cyclic operator. -/
theorem hasCyclicPresentation_of_isCyclicVector [Nontrivial K] {M : Diff} {n : ℕ} {e : M.carrier}
    (h : IsCyclicVector K M.frobenius.toAddMonoidHom n e) : M.HasCyclicPresentation :=
  ⟨_, toLaurent_cyclicOperator_ne_zero h, ⟨cyclicPresentation h⟩⟩

/-- A cyclic presentation transports along a difference-module isomorphism. -/
theorem HasCyclicPresentation.of_iso {M N : Diff} (hM : M.HasCyclicPresentation) (e : M ≅ N) :
    N.HasCyclicPresentation := by
  obtain ⟨P, hP, ⟨φ⟩⟩ := hM
  exact ⟨P, hP, ⟨φ.trans ((skewLaurentEquivalence K).functor.mapIso e).toLinearEquiv⟩⟩

/-- The quotient by the unit operator presents a subsingleton module. -/
noncomputable def presentationOfSubsingleton (M : Diff) [Subsingleton M.carrier] :
    (D ⧸ Ideal.span {(1 : D)}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M := by
  have : Subsingleton (D ⧸ Ideal.span {(1 : D)}) :=
    Submodule.subsingleton_quotient_span_singleton_of_isUnit isUnit_one
  have : Subsingleton ((skewLaurentEquivalence K).functor.obj M) :=
    M.skewLaurentObjAddEquiv.symm.injective.subsingleton
  exact LinearEquiv.ofSubsingleton _ _

/-- A subsingleton module is presented by the unit operator. -/
theorem hasCyclicPresentation_of_subsingleton [Nontrivial K] (M : Diff) [Subsingleton M.carrier] :
    M.HasCyclicPresentation :=
  ⟨1, one_ne_zero, ⟨M.presentationOfSubsingleton⟩⟩

open CategoryTheory.Limits
open scoped ZeroObject

/-- The zero module is presented by the unit operator. -/
theorem hasCyclicPresentation_zero [Nontrivial K] : (0 : Diff).HasCyclicPresentation := by
  have : Subsingleton ((0 : Diff).carrier) :=
    ModuleCat.subsingleton_of_isZero ((forget _).map_isZero (isZero_zero Diff))
  exact hasCyclicPresentation_of_subsingleton _

end

end CommRing

public section
section Field

variable {K : Type*} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "Diff" => FrobeniusModuleCat (σ : K →+* K)

/-- Finite-dimensional modules admit cyclic presentations when the shift has infinite order. -/
theorem hasCyclicPresentation_of_not_isOfFinOrder (M : Diff) [FiniteDimensional K M.carrier]
    (hσ : ¬ IsOfFinOrder σ) : M.HasCyclicPresentation := by
  obtain ⟨e, he⟩ := exists_cyclicVector M hσ
  exact hasCyclicPresentation_of_isCyclicVector he

end Field

end

end TauCeti.FrobeniusModuleCat
