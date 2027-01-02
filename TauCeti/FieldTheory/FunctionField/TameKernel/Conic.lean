/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.TameKernel.Image
import TauCeti.Algebra.Quaternion.Commutator
import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.FieldTheory.FunctionField.Conic.Basic
import TauCeti.FieldTheory.FunctionField.Conic.Point
import TauCeti.FieldTheory.FunctionField.Gonality.Index
import TauCeti.FieldTheory.FunctionField.TameKernel.GenusZero
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# The tame image of the function field of a conic

Let `K = k(x, y)` be the function field of the conic `x² = a y² + b` over a field `k` of
characteristic different from two, with `a` and `b` nonzero. This file proves that Weil reciprocity
is the only relation between the tame symbols of `K / k`: the sequence

`K₂ᴹ(K) → ⨁_P k(P)ˣ → kˣ`,

given by the tame symbols and the norms, is exact at the middle term. The conic is not assumed to
have a rational point. If it has one, then `K` is a rational function field.

The exactness is one of the ingredients of the proof of Hilbert's Theorem 90 for `K₂` of a quadratic
extension, and through it of Merkurjev's theorem on `K₂ / 2`.

## The proof

By `TauCeti.exists_mem_tameImage_eqOn_degree_ne_index` it is enough to treat the families that are
concentrated at places of degree two, on a conic without rational point. The quaternion algebra
`Q = ℍ[k,a,b]` is then a division algebra. An element `q` of `Q` that is not a scalar gives the line
`q.imI z + q.imJ y - q.imK x = 0` in the projective plane, which meets the projective conic
`x² = a y² + b z²` in a single place `P` of degree two, and the residue field `k(P)` is identified
with the subfield `k(q)` of `Q` (`TauCeti.QuaternionAlgebra.ConicPoint`). So `q` gives a unit of
`k(P)`, whose norm is the reduced norm of `q`. Every unit of the residue field of a place of degree
two that is not in `k` arises in this way from an element `q` which determines the place. A unit in
`k` comes from a scalar quaternion, which can be used at every place of degree two; the families
that it gives at two such places have the same class modulo the tame image.

The class modulo the tame image of the family given by `q` is multiplicative in `q`: if `q`, `r` and
`q r` belong to different places, this is the computation of the tame symbols of the quotients of
the linear functions of `q`, of `star q * (q * r)` and of `q * r`. We obtain a homomorphism from
`Qˣ` to the cokernel of the tame symbols. Its target is commutative, so it is trivial on the
elements of reduced norm one, which are products of commutators
(`TauCeti.QuaternionAlgebra.mem_commutatorSet_of_normForm_eq_one`).

## Main results

* `TauCeti.mem_tameImage_iff_of_sq_eq`: a family of units of the residue fields consists of the tame
  symbols of a class of `K₂ᴹ(K)` exactly when it is trivial at all but finitely many places and its
  norms multiply to one.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), Theorem 46.1. The geometry of the conic is as in §45; the
  places of degree two are treated here by the homomorphism from `Qˣ` to the cokernel.
-/

namespace TauCeti

open AlgebraicGeometry Divisor Function _root_.QuaternionAlgebra QuaternionAlgebra

open scoped Quaternion _root_.IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {a b : k}

/-- The facts about the function field of a conic without rational point used below. The divisor
`D` consists of the intersection of the conic with the line at infinity. -/
private structure IsConicModel (p : ConicPoint a b K) (D : Divisor k K) : Prop where
  isFunctionField : IsFunctionField k K
  isIntegrallyClosedIn : IsIntegrallyClosedIn k K
  genus_eq_zero : genus k K = 0
  index_eq_two : index k K = 2
  degree_eq : degree D = 2
  mem_range_of_form_eq_zero {q : ℍ[k,a,b]} : p.form q = 0 → q ∈ (algebraMap k ℍ[k,a,b]).range
  exists_reduction (P : Place k K) : ∃ (c : Kˣ) (r : ConicPoint a b P.ResidueField),
    P.ord (c : K) = -D.coeff P ∧
      ∀ q, ∃ h : p.form q / c ∈ P.integers, IsLocalRing.residue P.integers ⟨_, h⟩ = r.form q

namespace IsConicModel

variable {p : ConicPoint a b K} {D : Divisor k K} (h : IsConicModel p D)

include h

/-- The coordinates of the point of the conic given by a place. -/
private noncomputable def point (P : Place k K) : ConicPoint a b P.ResidueField :=
  (h.exists_reduction P).choose_spec.choose

/-- The defining property of the point given by a place: after division by a function `c` whose
order is the least possible one, the values of the form of `p` reduce to those of the form of the
point. -/
private theorem exists_residue_eq_form_point (P : Place k K) :
    ∃ c : Kˣ, P.ord (c : K) = -D.coeff P ∧ ∀ q, ∃ hq : p.form q / c ∈ P.integers,
      IsLocalRing.residue P.integers ⟨_, hq⟩ = (h.point P).form q :=
  ⟨_, (h.exists_reduction P).choose_spec.choose_spec⟩

/-- The function of an element of the quaternion algebra that is not a scalar. -/
private noncomputable def fn (q : ℍ[k,a,b]) (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) : Kˣ :=
  .mk0 (p.form q) (mt h.mem_range_of_form_eq_zero hq)

private theorem coe_fn {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) :
    (h.fn q hq : K) = p.form q :=
  Units.val_mk0 _

/-- The order of the function of `q` at a place: the form of the place vanishes at `q` exactly when
the order exceeds the least possible one. -/
private theorem neg_coeff_le_ord {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    (P : Place k K) :
    -D.coeff P ≤ P.ord (h.fn q hq : K) ∧
      ((h.point P).form q = 0 ↔ -D.coeff P < P.ord (h.fn q hq : K)) := by
  obtain ⟨c, hc, hr⟩ := h.exists_residue_eq_form_point P
  obtain ⟨hint, hres⟩ := hr q
  have h0 : p.form q ≠ 0 := h.coe_fn hq ▸ (h.fn q hq).ne_zero
  rw [coe_fn]
  have hord : P.ord (p.form q / c) = P.ord (p.form q) + D.coeff P := by
    rw [P.ord_div h0 c.ne_zero, hc, sub_neg_eq_add]
  have h1 := P.mem_integers_iff_ord_nonneg.1 hint
  have h2 := P.residue_eq_zero_iff_ord_pos (f := ⟨_, hint⟩) (div_ne_zero h0 c.ne_zero)
  rw [hres] at h2
  rw [h2, hord]
  omega

/-- The residue of a quotient of two functions. -/
private theorem residueUnit_fn_div {q r : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    (hr : r ∉ (algebraMap k ℍ[k,a,b]).range) {P : Place k K} (hrP : (h.point P).form r ≠ 0)
    (hord : P.ord ((h.fn q hq / h.fn r hr : Kˣ) : K) = 0) :
    (P.residueUnit _ hord : P.ResidueField) = (h.point P).form q / (h.point P).form r := by
  obtain ⟨c, -, hred⟩ := h.exists_residue_eq_form_point P
  obtain ⟨hq1, hq2⟩ := hred q
  obtain ⟨hr1, hr2⟩ := hred r
  rw [eq_div_iff hrP, P.coe_residueUnit, ← hq2, ← hr2, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  have := (h.fn r hr).ne_zero
  simp only [coe_fn, Units.val_div_eq_div_val, MulMemClass.coe_mul] at this ⊢
  field_simp

/-- **A line meets the conic in a single place of degree two**: the function of an element that is
not a scalar has divisor `P - D` for a place `P` of degree two. -/
private theorem exists_principal_eq {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) :
    ∃ P : Place k K, P.degree = 2 ∧
      principal h.isFunctionField (h.fn q hq) = WeilDivisor.ofPoint P - D := by
  have hE : 0 ≤ principal h.isFunctionField (h.fn q hq) + D := by
    refine WeilDivisor.le_iff.2 fun P ↦ ?_
    have := (h.neg_coeff_le_ord hq P).1
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, coeff_principal]
    omega
  have hdeg : degree (principal h.isFunctionField (h.fn q hq) + D) = 2 := by
    rw [degree_add, degree_principal, zero_add, h.degree_eq]
  obtain ⟨P, hP⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero hE fun h0 ↦ by
    rw [h0, map_zero] at hdeg
    omega
  have hP2 : P.degree = 2 := by
    have := degree_le_degree_of_coeff_ne_zero hE hP.ne'
    have := Nat.le_of_dvd (P.one_le_degree_of_isFunctionField h.isFunctionField)
      (P.index_dvd_degree h.isFunctionField)
    rw [h.index_eq_two] at this
    omega
  exact ⟨P, hP2, eq_sub_of_add_eq (Eq.symm (Divisor.eq_of_le_of_degree_eq h.isFunctionField
    (sub_nonneg.1 (WeilDivisor.sub_ofPoint_nonneg hE hP))
    (by rw [degree_ofPoint, hdeg, hP2, Nat.cast_ofNat])))⟩

/-- The order of the function of `q`, in terms of the place at which the form of `q`
vanishes. -/
private theorem ord_fn {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) {P : Place k K}
    (hP : principal h.isFunctionField (h.fn q hq) = WeilDivisor.ofPoint P - D) (Q : Place k K) :
    Q.ord (h.fn q hq : K) = (WeilDivisor.ofPoint P).coeff Q - D.coeff Q := by
  rw [← coeff_principal h.isFunctionField, hP, WeilDivisor.coeff_sub]

/-- The form of a place `Q` vanishes at `q` exactly when `Q` is the place of `q`. -/
private theorem form_eq_zero_iff {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    {P : Place k K} (hP : principal h.isFunctionField (h.fn q hq) = WeilDivisor.ofPoint P - D)
    {Q : Place k K} : (h.point Q).form q = 0 ↔ Q = P := by
  rw [(h.neg_coeff_le_ord hq Q).2, h.ord_fn hq hP]
  rcases eq_or_ne Q P with rfl | hQ
  · simp
  · simp [hQ, WeilDivisor.coeff_ofPoint_of_ne hQ]

/-- An element that is not a scalar has the divisor given by the place at which its form
vanishes. -/
private theorem principal_fn_eq {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    {P : Place k K} (hP : (h.point P).form q = 0) :
    principal h.isFunctionField (h.fn q hq) = WeilDivisor.ofPoint P - D := by
  obtain ⟨Q, -, hQ⟩ := h.exists_principal_eq hq
  rwa [(h.form_eq_zero_iff hq hQ).1 hP]

/-- If the forms of two elements that are not scalars vanish at the same place, then one is a
multiple of the other plus a scalar. -/
private theorem exists_sub_smul_mem_range {q r : ℍ[k,a,b]}
    (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) (hr : r ∉ (algebraMap k ℍ[k,a,b]).range)
    {P : Place k K} (hqP : (h.point P).form q = 0) (hrP : (h.point P).form r = 0) :
    ∃ c : k, q - c • r ∈ (algebraMap k ℍ[k,a,b]).range := by
  obtain ⟨c, hc⟩ := (principal_eq_zero_iff h.isFunctionField h.isIntegrallyClosedIn
    (h.fn q hq / h.fn r hr)).1 (by rw [principal_div, h.principal_fn_eq hq hqP,
      h.principal_fn_eq hr hrP, sub_self])
  refine ⟨c, h.mem_range_of_form_eq_zero ?_⟩
  rw [Units.val_div_eq_div_val, eq_div_iff (Units.ne_zero _), coe_fn, coe_fn] at hc
  rw [map_sub, map_smul, Algebra.smul_def, hc, sub_self]

/-- **The conic has no rational point**: `b` is not of the form `s² - a t²`, that is, the affine
conic `x² = a y² + b` has no point `(s, t)` over `k`. -/
private theorem ne_sq_sub_mul_sq (ha : a ≠ 0) (s t : k) : b ≠ s ^ 2 - a * t ^ 2 := by
  -- The lines `x = s` and `y = ± t` through a rational point `(s, t)` and its reflections would
  -- each meet the conic in a single place of degree two, and the relation
  -- `(x - s) (x + s) = a (y - t) (y + t)` would make two of these places equal.
  intro hst
  have hx : (⟨0, -s, 0, -1⟩ : ℍ[k,a,b]) ∉ (algebraMap k ℍ[k,a,b]).range :=
    fun ⟨_, hc⟩ ↦ by simpa using congrArg QuaternionAlgebra.imK hc
  obtain ⟨P, -, hP⟩ := h.exists_principal_eq hx
  have hP0 := (h.form_eq_zero_iff hx hP).2 rfl
  -- a second line through `P` gives a contradiction
  have key {t' : k} (ht : (h.point P).form ⟨0, -t', 1, 0⟩ = 0) : False := by
    obtain ⟨c, d, hd⟩ := h.exists_sub_smul_mem_range hx
      (fun ⟨_, hc⟩ ↦ by simpa using congrArg QuaternionAlgebra.imJ hc) hP0 ht
    simpa using congrArg QuaternionAlgebra.imK hd
  have hrel : algebraMap k _ a * ((h.point P).form ⟨0, -t, 1, 0⟩ *
      (h.point P).form ⟨0, - -t, 1, 0⟩) = 0 := by
    have hst' := congrArg (algebraMap k P.ResidueField) hst
    have hsq := (h.point P).sq_eq
    simp only [ConicPoint.form_apply, Algebra.smul_def, map_neg, map_zero, map_one, map_sub,
      map_mul, map_pow] at hP0 hst' ⊢
    linear_combination (algebraMap k _ s * (h.point P).z + (h.point P).x) * hP0 - hsq -
      (h.point P).z ^ 2 * hst'
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hrel).resolve_left (by simpa using ha)) with h0 | h0
  exacts [key h0, key h0]

/-- **The quaternion algebra of a conic without rational point is a division algebra.** -/
private theorem isDomain (h2 : (2 : k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) : IsDomain ℍ[k,a,b] := by
  have := invertibleOfNonzero h2
  refine (isDomain_iff_anisotropic_normForm a 0 b).2 ((anisotropic_normForm_iff a 0 b).2 ?_)
  refine (forall_isUnit_or_nonempty_algEquiv_matrix (.mk0 a ha) (.mk0 b hb)).resolve_right
    fun hM ↦ ?_
  obtain ⟨s, t, hst⟩ :=
    (nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq (.mk0 a ha) (.mk0 b hb)).1 hM
  exact h.ne_sq_sub_mul_sq ha s t hst

/-! ### The homomorphism from the quaternion algebra to the cokernel -/

variable [IsDomain ℍ[k,a,b]]

/-- The unit of the residue field at `P` given by an element of the quaternion algebra at which the
form of `P` vanishes. -/
private noncomputable def unitAt (P : Place k K) (q : ℍ[k,a,b]ˣ)
    (hq : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra) :
    P.ResidueFieldˣ :=
  .mk0 ((h.point P).eigenvalue ⟨q, hq⟩) ((map_ne_zero_iff _ (h.point P).eigenvalue_injective).2
    fun h0 ↦ q.ne_zero (congrArg Subtype.val h0))

@[simp]
private theorem coe_unitAt (P : Place k K) (q : ℍ[k,a,b]ˣ)
    (hq : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra) :
    (h.unitAt P q hq : P.ResidueField) = (h.point P).eigenvalue ⟨q, hq⟩ :=
  Units.val_mk0 _

/-- The units given by elements of the subalgebra of a place are multiplicative. -/
private theorem unitAt_mul (P : Place k K) (q r : ℍ[k,a,b]ˣ)
    (hq : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra)
    (hr : (r : ℍ[k,a,b]) ∈ (h.point P).subalgebra) :
    h.unitAt P (q * r) ((h.point P).subalgebra.mul_mem hq hr) = h.unitAt P q hq * h.unitAt P r hr :=
  Units.ext <| by
    rw [Units.val_mul, coe_unitAt, coe_unitAt, coe_unitAt, ← map_mul]
    exact congrArg _ (Subtype.ext (by simp only [Subalgebra.coe_mul, Units.val_mul]))

/-- At a place of degree two every unit of the residue field comes from the quaternion algebra. -/
private theorem exists_unitAt_eq {P : Place k K} (hP : P.degree = 2) (u : P.ResidueFieldˣ) :
    ∃ q hq, h.unitAt P q hq = u := by
  obtain ⟨⟨q, hq⟩, hqu⟩ := ((h.point P).eigenvalue_bijective
    (P.degree_eq_finrank.symm.trans hP)).surjective u
  have h0 : q ≠ 0 := by
    rintro rfl
    exact u.ne_zero (hqu.symm.trans (map_zero _))
  obtain ⟨q, rfl⟩ := FiniteDimensional.isUnit k h0
  exact ⟨q, hq, Units.ext ((h.coe_unitAt ..).trans hqu)⟩

open scoped Classical in
/-- The class modulo the tame image of the family given at `P` by `q` and trivial elsewhere. -/
private noncomputable def cls (P : Place k K) (q : ℍ[k,a,b]ˣ)
    (hq : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra) :
    (∀ P : Place k K, P.ResidueFieldˣ) ⧸ tameImage k K :=
  QuotientGroup.mk (Pi.mulSingle P (h.unitAt P q hq))

/-- At a fixed place the class is multiplicative. -/
private theorem cls_mul (P : Place k K) (q r : ℍ[k,a,b]ˣ)
    (hq : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra)
    (hr : (r : ℍ[k,a,b]) ∈ (h.point P).subalgebra) :
    h.cls P (q * r) ((h.point P).subalgebra.mul_mem hq hr) = h.cls P q hq * h.cls P r hr := by
  classical
  rw [cls, unitAt_mul, Pi.mulSingle_mul, QuotientGroup.mk_mul, cls, cls]

/-- The class does not depend on the place of degree two. -/
private theorem cls_eq_cls {P Q : Place k K} (hP : P.degree = 2) (hQ : Q.degree = 2)
    (q : ℍ[k,a,b]ˣ) (hqP : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra)
    (hqQ : (q : ℍ[k,a,b]) ∈ (h.point Q).subalgebra) :
    h.cls P q hqP = h.cls Q q hqQ := by
  classical
  by_cases hq : (q : ℍ[k,a,b]) ∈ (algebraMap k ℍ[k,a,b]).range
  · obtain ⟨c, hc⟩ := hq
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact q.ne_zero (hc.symm.trans (map_zero _))
    have hval (R : Place k K) (hR : (q : ℍ[k,a,b]) ∈ (h.point R).subalgebra) : h.unitAt R q hR =
        Units.map (algebraMap k R.ResidueField : k →* R.ResidueField) (.mk0 c hc0) := by
      refine Units.ext ?_
      rw [coe_unitAt, show (⟨q, hR⟩ : (h.point R).subalgebra) = algebraMap k _ c from
        Subtype.ext hc.symm, AlgHom.commutes, Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass]
    rw [cls, cls, hval, hval, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    convert mulSingle_mul_mulSingle_inv_mem_tameImage h.isFunctionField h.genus_eq_zero
      (hP.trans hQ.symm) (.mk0 c hc0)
  · have hP := h.principal_fn_eq hq ((h.point P).mem_subalgebra.1 hqP)
    obtain rfl := (h.form_eq_zero_iff hq hP).1 ((h.point Q).mem_subalgebra.1 hqQ)
    rfl

omit [IsDomain ℍ[k,a,b]] in
open scoped Classical in
/-- The tame symbols of the quotients of the functions of three elements whose forms vanish at
different places. -/
private theorem tameValue_fn_div {q r s : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    (hr : r ∉ (algebraMap k ℍ[k,a,b]).range) (hs : s ∉ (algebraMap k ℍ[k,a,b]).range)
    {P Q R : Place k K} (hP : principal h.isFunctionField (h.fn q hq) = WeilDivisor.ofPoint P - D)
    (hQ : principal h.isFunctionField (h.fn r hr) = WeilDivisor.ofPoint Q - D)
    (hR : principal h.isFunctionField (h.fn s hs) = WeilDivisor.ofPoint R - D)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (S : Place k K) :
    (S.tameValue (h.fn q hq / h.fn s hs) (h.fn r hr / h.fn s hs) : S.ResidueField) =
      if S = P then (h.point S).form s / (h.point S).form r
      else if S = Q then (h.point S).form q / (h.point S).form s
      else if S = R then -((h.point S).form r / (h.point S).form q) else 1 := by
  have hf : S.ord ((h.fn q hq / h.fn s hs : Kˣ) : K) =
      (WeilDivisor.ofPoint P).coeff S - (WeilDivisor.ofPoint R).coeff S := by
    rw [Units.val_div_eq_div_val, S.ord_div (Units.ne_zero _) (Units.ne_zero _), h.ord_fn hq hP,
      h.ord_fn hs hR, sub_sub_sub_cancel_right]
  have hg : S.ord ((h.fn r hr / h.fn s hs : Kˣ) : K) =
      (WeilDivisor.ofPoint Q).coeff S - (WeilDivisor.ofPoint R).coeff S := by
    rw [Units.val_div_eq_div_val, S.ord_div (Units.ne_zero _) (Units.ne_zero _), h.ord_fn hr hQ,
      h.ord_fn hs hR, sub_sub_sub_cancel_right]
  by_cases hSR : S = R
  · subst hSR
    -- both functions have a simple pole
    have hqS : (h.point S).form q ≠ 0 := by rwa [Ne, h.form_eq_zero_iff hq hP, eq_comm]
    have hrS : (h.point S).form r ≠ 0 := by rwa [Ne, h.form_eq_zero_iff hr hQ, eq_comm]
    rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQR.symm] at hg
    have hfg : S.ord ((h.fn q hq / h.fn r hr : Kˣ) : K) = 0 := by
      rw [Units.val_div_eq_div_val, S.ord_div (Units.ne_zero _) (Units.ne_zero _),
        h.ord_fn hq hP, h.ord_fn hr hQ, WeilDivisor.coeff_ofPoint_of_ne hPR.symm,
        WeilDivisor.coeff_ofPoint_of_ne hQR.symm, sub_self]
    have htame : S.tameValue (h.fn q hq / h.fn s hs) (h.fn r hr / h.fn s hs) =
        -(S.residueUnit _ hfg)⁻¹ := by
      rw [← div_mul_div_cancel (h.fn q hq) (h.fn r hr) (h.fn s hs), S.tameValue_mul_left,
        S.tameValue_of_ord_eq_zero_left hfg, S.tameValue_self, hg]
      simp
    rw [htame, Units.val_neg, Units.val_inv_eq_inv_val, h.residueUnit_fn_div hq hr hrS]
    simp [hPR.symm, hQR.symm]
  have hsS : (h.point S).form s ≠ 0 := by rwa [Ne, h.form_eq_zero_iff hs hR]
  rw [WeilDivisor.coeff_ofPoint_of_ne hSR, sub_zero] at hf hg
  rw [ite_eq_right hSR]
  by_cases hSP : S = P
  · subst hSP
    rw [WeilDivisor.coeff_ofPoint_self] at hf
    rw [WeilDivisor.coeff_ofPoint_of_ne hPQ] at hg
    rw [ite_eq_left rfl, S.tameValue_of_ord_eq_one_of_ord_eq_zero hf hg, Units.val_inv_eq_inv_val,
      h.residueUnit_fn_div hr hs hsS, inv_div]
  rw [WeilDivisor.coeff_ofPoint_of_ne hSP] at hf
  rw [ite_eq_right hSP]
  by_cases hSQ : S = Q
  · subst hSQ
    rw [WeilDivisor.coeff_ofPoint_self] at hg
    rw [ite_eq_left rfl, S.tameValue_of_ord_eq_zero_of_ord_eq_one hf hg,
      h.residueUnit_fn_div hq hs hsS]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hSQ] at hg
    rw [ite_eq_right hSQ, S.tameValue_of_ord_eq_zero hf hg, Units.val_one]

/-- The case of `cls_mul_cls` in which the three places are different: the relation is the tame
symbol of the quotients of the functions of `q`, `star q * (q * r)` and `q * r`. -/
private theorem cls_mul_cls_of_ne {P Q R : Place k K} (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (q r : ℍ[k,a,b]ˣ) (hqP : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra)
    (hrQ : (r : ℍ[k,a,b]) ∈ (h.point Q).subalgebra)
    (hqrR : ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ∈ (h.point R).subalgebra)
    (hq : (q : ℍ[k,a,b]) ∉ (algebraMap k ℍ[k,a,b]).range)
    (hr : star (q : ℍ[k,a,b]) * (q * r) ∉ (algebraMap k ℍ[k,a,b]).range)
    (hqr : ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ∉ (algebraMap k ℍ[k,a,b]).range) :
    h.cls R (q * r) hqrR = h.cls P q hqP * h.cls Q r hrQ := by
  classical
  have hxQ : star (q : ℍ[k,a,b]) * (q * r) ∈ (h.point Q).subalgebra := by
    rw [← mul_assoc, star_mul_self, coe_mul_eq_smul]
    exact Subalgebra.smul_mem _ hrQ _
  have hP := h.principal_fn_eq hq ((h.point P).mem_subalgebra.1 hqP)
  have hQ := h.principal_fn_eq hr ((h.point Q).mem_subalgebra.1 hxQ)
  have hR := h.principal_fn_eq hqr ((h.point R).mem_subalgebra.1 hqrR)
  have hmem := (h.fn _ hq / h.fn _ hqr).tameValue_mem_tameImage (k := k)
    (h.fn _ hr / h.fn _ hqr)
  have hval : (fun S : Place k K ↦
      S.tameValue (h.fn _ hq / h.fn _ hqr) (h.fn _ hr / h.fn _ hqr)) =
      Pi.mulSingle R (h.unitAt R (q * r) hqrR) *
        (Pi.mulSingle P (h.unitAt P q hqP) * Pi.mulSingle Q (h.unitAt Q r hrQ))⁻¹ := by
    funext S
    refine Units.ext ?_
    rw [h.tameValue_fn_div hq hr hqr hP hQ hR hPQ hPR hQR]
    split_ifs with hSP hSQ hSR
    · subst hSP
      have hne : (h.point S).form ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ≠ 0 := by
        rwa [Ne, h.form_eq_zero_iff hqr hR]
      have := (h.point S).form_star_mul_eq ⟨q, hqP⟩ ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b])
      rw [Units.val_mul] at this hne ⊢
      rw [this, div_mul_cancel_right₀ hne]
      simp [hPQ, hPR]
    · subst hSQ
      have hne : (h.point S).form (q : ℍ[k,a,b]) ≠ 0 := by
        rwa [Ne, h.form_eq_zero_iff hq hP]
      rw [Units.val_mul, (h.point S).form_mul_eq ⟨r, hrQ⟩, div_mul_cancel_right₀ hne]
      simp [hQR, hSP]
    · subst hSR
      have hne : (h.point S).form (q : ℍ[k,a,b]) ≠ 0 := by
        rwa [Ne, h.form_eq_zero_iff hq hP]
      rw [← Units.val_mul q r, (h.point S).form_mul_eq ⟨_, hqrR⟩, (h.point S).form_star, mul_neg,
        neg_div, neg_neg, mul_div_cancel_right₀ _ hne]
      simp [hSP, hSQ]
    · simp [hSP, hSQ, hSR]
  rw [hval, ← div_eq_mul_inv] at hmem
  rw [cls, cls, cls, ← QuotientGroup.mk_mul]
  exact QuotientGroup.eq_iff_div_mem.2 hmem

/-- **The class is multiplicative.** -/
private theorem cls_mul_cls {P Q R : Place k K} (hP : P.degree = 2) (hQ : Q.degree = 2)
    (hR : R.degree = 2) (q r : ℍ[k,a,b]ˣ) (hqP : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra)
    (hrQ : (r : ℍ[k,a,b]) ∈ (h.point Q).subalgebra)
    (hqrR : ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ∈ (h.point R).subalgebra) :
    h.cls R (q * r) hqrR = h.cls P q hqP * h.cls Q r hrQ := by
  by_cases hS : ∃ S : Place k K, S.degree = 2 ∧ (q : ℍ[k,a,b]) ∈ (h.point S).subalgebra ∧
      (r : ℍ[k,a,b]) ∈ (h.point S).subalgebra
  · obtain ⟨S, hS, hqS, hrS⟩ := hS
    rw [h.cls_eq_cls hP hS q hqP hqS, h.cls_eq_cls hQ hS r hrQ hrS, ← h.cls_mul S q r hqS hrS,
      h.cls_eq_cls hR hS]
  push Not at hS
  have hscalar {x : ℍ[k,a,b]} (hx : x ∈ (algebraMap k ℍ[k,a,b]).range) (S : Place k K) :
      x ∈ (h.point S).subalgebra := by
    obtain ⟨c, rfl⟩ := hx
    exact Subalgebra.algebraMap_mem _ c
  have hrP := hS P hP hqP
  have hqQ := fun hq ↦ hS Q hQ hq hrQ
  have hqrP : ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ∉ (h.point P).subalgebra :=
    fun hx ↦ hrP (((h.point P).mem_subalgebra_iff_of_mul_mem hx).1 hqP)
  have hqrQ : ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ∉ (h.point Q).subalgebra :=
    fun hx ↦ hqQ (((h.point Q).mem_subalgebra_iff_of_mul_mem hx).2 hrQ)
  refine h.cls_mul_cls_of_ne ?_ ?_ ?_ q r hqP hrQ hqrR (fun hx ↦ hqQ (hscalar hx Q))
    (fun hx ↦ hrP ?_) fun hx ↦ hqrP (hscalar hx P)
  · rintro rfl
    exact hrP hrQ
  · rintro rfl
    exact hqrP hqrR
  · rintro rfl
    exact hqrQ hqrR
  · refine (Submodule.smul_mem_iff (h.point P).subalgebra.toSubmodule
      ((isUnit_iff_normForm_isUnit a 0 b (q : ℍ[k,a,b])).1 q.isUnit).ne_zero).1 ?_
    rw [← coe_mul_eq_smul, ← star_mul_self, mul_assoc]
    exact hscalar hx P

omit [IsDomain ℍ[k,a,b]] in
/-- The form of some place of degree two vanishes at a given element. -/
private theorem exists_mem_subalgebra (q : ℍ[k,a,b]) :
    ∃ P : Place k K, P.degree = 2 ∧ q ∈ (h.point P).subalgebra := by
  by_cases hq : q ∈ (algebraMap k ℍ[k,a,b]).range
  · obtain ⟨P, hP, -⟩ := h.exists_principal_eq (q := ⟨0, 1, 0, 0⟩)
      (fun ⟨_, hc⟩ ↦ by simpa using congrArg QuaternionAlgebra.imI hc)
    obtain ⟨c, rfl⟩ := hq
    exact ⟨P, hP, Subalgebra.algebraMap_mem _ c⟩
  · obtain ⟨P, hP, hPq⟩ := h.exists_principal_eq hq
    exact ⟨P, hP, (h.point P).mem_subalgebra.2 ((h.form_eq_zero_iff hq hPq).2 rfl)⟩

/-- The homomorphism from the units of the quaternion algebra to the cokernel of the tame symbols
that sends `q` to the class of the family given by `q` at a place of degree two whose form vanishes
at `q`. -/
private noncomputable def toCokernel :
    ℍ[k,a,b]ˣ →* (∀ P : Place k K, P.ResidueFieldˣ) ⧸ tameImage k K :=
  .mk' (fun q ↦ h.cls _ q (h.exists_mem_subalgebra q).choose_spec.2) fun q r ↦
    h.cls_mul_cls (h.exists_mem_subalgebra q).choose_spec.1
      (h.exists_mem_subalgebra r).choose_spec.1 (h.exists_mem_subalgebra _).choose_spec.1 q r _ _ _

/-- The homomorphism can be computed at any place of degree two whose form vanishes at `q`. -/
private theorem toCokernel_eq {P : Place k K} (hP : P.degree = 2) (q : ℍ[k,a,b]ˣ)
    (hq : (q : ℍ[k,a,b]) ∈ (h.point P).subalgebra) : h.toCokernel q = h.cls P q hq := by
  rw [toCokernel, MonoidHom.mk'_apply]
  exact h.cls_eq_cls (h.exists_mem_subalgebra q).choose_spec.1 hP q _ hq

/-- **Weil reciprocity suffices for a conic without rational point.** -/
private theorem mem_tameImage {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : {P | w P ≠ 1}.Finite)
    (hnorm : ∏ᶠ P, Algebra.normUnits k (w P) = 1) : w ∈ tameImage k K := by
  classical
  have hK := h.isFunctionField
  -- modulo the tame image, `w` comes from the quaternion algebra
  obtain ⟨v, hv, q, hq⟩ := exists_mem_tameImage_inv_mul_mem hK h.genus_eq_zero
    (H := h.toCokernel.range.comap (QuotientGroup.mk' (tameImage k K))) (fun P hP u ↦ by
      obtain ⟨q, hq, rfl⟩ := h.exists_unitAt_eq (hP.trans h.index_eq_two) u
      exact ⟨q, by rw [h.toCokernel_eq (hP.trans h.index_eq_two) q hq, cls,
        QuotientGroup.mk'_apply]⟩) hw
  rw [QuotientGroup.mk'_apply] at hq
  -- the reduced norm of `q` is the product of the norms of `w`
  obtain ⟨P, hP, hqP⟩ := h.exists_mem_subalgebra q
  let s : ∀ P : Place k K, P.ResidueFieldˣ := Pi.mulSingle P (h.unitAt P q hqP)
  have hqs : h.toCokernel q = QuotientGroup.mk s := h.toCokernel_eq hP q hqP
  have hmem : w⁻¹ * s ∈ tameImage k K := by
    have := mul_mem (inv_mem hv) (QuotientGroup.eq.1 (hq.symm.trans hqs))
    rwa [mul_inv_rev, inv_inv, mul_comm w⁻¹ v, mul_assoc, inv_mul_cancel_left] at this
  have hs : ∏ᶠ R, Algebra.normUnits k (s R) = 1 := by
    rw [← mul_inv_cancel_left w s,
      Place.finprod_normUnits_mul hw (finite_setOf_ne_one_of_mem_tameImage hK hmem), hnorm,
      finprod_normUnits_eq_one_of_mem_tameImage hK hmem, one_mul]
  have hsR {R : Place k K} (hR : R ≠ P) : s R = 1 := Pi.mulSingle_eq_of_ne hR _
  have hsP : s P = h.unitAt P q hqP := Pi.mulSingle_eq_same ..
  rw [finprod_eq_single _ P fun R hR ↦ by rw [hsR hR, map_one], hsP, Units.ext_iff,
    Algebra.coe_normUnits, coe_unitAt,
    (h.point P).norm_eigenvalue (P.degree_eq_finrank.symm.trans hP)] at hs
  -- hence `q` is a product of commutators, whose image in an abelian group is trivial
  have : IsMulCommutative ((∀ P : Place k K, P.ResidueFieldˣ) ⧸ tameImage k K) :=
    (QuotientGroup.mk'_surjective (tameImage k K)).isMulCommutative
  have hq1 : h.toCokernel q = 1 :=
    Group.Abelianization.commutator_le_ker h.toCokernel <| commutator_eq_closure ℍ[k,a,b]ˣ ▸
      Subgroup.subset_closure (mem_commutatorSet_of_normForm_eq_one
        (fun _ hx ↦ FiniteDimensional.isUnit k hx) hs)
  have hsmem : s ∈ tameImage k K := (QuotientGroup.eq_one_iff s).1 (hqs.symm.trans hq1)
  simpa using mul_mem hsmem (inv_mem hmem)

end IsConicModel

/-! ### The function field of a conic -/

/-- If `y` is transcendental over `k` and `x` does not lie in `k(y)`, then `x`, `y` and `1` are
linearly independent over `k`. -/
private theorem linearIndependent_coordinates {x y : K} (hy : Transcendental k y) (hx : x ∉ k⟮y⟯) :
    LinearIndependent k ![x, y, 1] := by
  have hy1 : LinearIndependent k ![y, 1] := by
    refine LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' one_ne_zero).2
      fun c hc ↦ hy ?_)
    rw [← hc, ← Algebra.algebraMap_eq_smul_one]
    exact isAlgebraic_algebraMap c
  refine linearIndependent_finCons.2 ⟨hy1, fun hmem ↦ hx ?_⟩
  refine (Submodule.span_le (p := k⟮y⟯.toSubalgebra.toSubmodule)).2 ?_ hmem
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [IntermediateField.mem_adjoin_simple_self k y, one_mem k⟮y⟯]

/-- A field generated by a solution `(x, y)` of `x² = a y² + b` with `y` algebraic over `k` is
algebraic over `k`. -/
private theorem isAlgebraic_of_sq_eq {x y : K} (hy : IsAlgebraic k y) (hgen : k⟮x, y⟯ = ⊤)
    (hxy : x ^ 2 = algebraMap k K a * y ^ 2 + algebraMap k K b) : Algebra.IsAlgebraic k K := by
  have hx : IsIntegral k x := .of_pow two_pos (hxy ▸ ((isIntegral_algebraMap.mul
    (hy.isIntegral.pow 2)).add isIntegral_algebraMap))
  refine IntermediateField.isAlgebraic_of_adjoin_eq_top hgen ?_
  simp [hx, hy.isIntegral]

/-- **The function field of a conic without rational point satisfies the hypotheses above**, for
the divisor of poles of `y`. -/
private theorem exists_isConicModel [NeZero (2 : k)] (ha : a ≠ 0) (hb : b ≠ 0) {x y : K}
    (hy : Transcendental k y) (hgen : k⟮x, y⟯ = ⊤)
    (hxy : x ^ 2 = algebraMap k K a * y ^ 2 + algebraMap k K b) (hind : index k K ≠ 1) :
    ∃ (p : ConicPoint a b K) (D : Divisor k K), IsConicModel p D := by
  have hC : IsConicFunctionField a b K :=
    isConicFunctionField_iff.2 ⟨x, y, hxy, hy, hgen⟩
  have hK := hC.isFunctionField
  have hex := hC.isIntegrallyClosedIn ha hb
  have hg := hC.genus_eq_zero ha hb
  have hfin := finrank_adjoin_eq_two_of_sq_eq ha hb hxy hy hgen
  have hx : x ∉ k⟮y⟯ := fun hx ↦ by
    have htop : k⟮y⟯ = ⊤ := top_le_iff.1 (hgen ▸ IntermediateField.adjoin_le_iff.2
      (Set.pair_subset hx (IntermediateField.mem_adjoin_simple_self k y)))
    rw [htop, IntermediateField.finrank_top] at hfin
    omega
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy isAlgebraic_zero
  let p : ConicPoint a b K := ⟨x, y, 1, by simpa using hxy, .inr (.inr one_ne_zero)⟩
  let D : Divisor k K := poles hK (.mk0 y hy0)
  have hlin : LinearIndependent k ![p.x, p.y, p.z] := linearIndependent_coordinates hy hx
  refine ⟨p, D, hK, hex, hg, ?_, ?_, (p.form_eq_zero_iff_mem_range hlin).1, fun P ↦ ?_⟩
  · exact ((Nat.dvd_prime Nat.prime_two).1 (index_dvd_two_of_genus_eq_zero hK hex hg)).resolve_left
      hind
  · rw [degree_poles hK (.mk0 y hy0) hy, Units.val_mk0, hfin, Nat.cast_ofNat]
  · obtain ⟨c, r, hc, hr⟩ := p.exists_reduction P
    refine ⟨c, r, ?_, hr⟩
    have hcD : (c : K) ∈ riemannRochSpace D := by
      have hyD := mem_riemannRochSpace_poles hK (.mk0 y hy0)
      have h1D : (1 : K) ∈ riemannRochSpace D := one_mem_riemannRochSpace_iff.2 (poles_nonneg hK _)
      rcases hc with hc | hc | hc <;> rw [hc]
      · refine mem_riemannRochSpace_of_pow_mem (n := 2) (D := (2 : ℤ) • D) (fun P ↦ ?_) ?_
        · rw [WeilDivisor.coeff_zsmul]
          push_cast
          linarith
        · rw [show p.x ^ 2 = a • y ^ 2 + b • (1 : K) ^ 2 by
            rw [hxy, one_pow, Algebra.smul_def, Algebra.smul_def, mul_one]]
          exact add_mem (Submodule.smul_mem _ _ (pow_mem_riemannRochSpace_zsmul hyD 2))
            (Submodule.smul_mem _ _ (pow_mem_riemannRochSpace_zsmul h1D 2))
      · exact hyD
      · exact h1D
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord c.ne_zero).1 hcD P
    have h2 {z : K} (hz : z ≠ 0) (hzc : z / c ∈ P.integers) : P.ord (c : K) ≤ P.ord z := by
      have := P.mem_integers_iff_ord_nonneg.1 hzc
      rw [P.ord_div hz c.ne_zero] at this
      omega
    have h3 := h2 one_ne_zero (by simpa [p, ConicPoint.form_apply] using (hr ⟨0, 1, 0, 0⟩).1)
    have h4 := h2 hy0 (by simpa [p, ConicPoint.form_apply] using (hr ⟨0, 0, 1, 0⟩).1)
    rw [P.ord_one] at h3
    rw [coeff_poles, Units.val_mk0] at h1 ⊢
    omega

end TauCeti

public section

namespace TauCeti

open _root_.IntermediateField

/-- **The tame symbols of the function field of a conic** (Elman–Karpenko–Merkurjev, Theorem 46.1).
Let `K = k(x, y)` with `x² = a y² + b`, where `2`, `a` and `b` are nonzero in `k`. A family of units
of the residue fields at the places of `K / k` is the family of tame symbols of a class of `K₂ᴹ(K)`
exactly when it is trivial at all but finitely many places and its norms to `kˣ` multiply to one.
The conic need not have a rational point. -/
theorem mem_tameImage_iff_of_sq_eq {k K : Type*} [Field k] [Field K] [Algebra k K]
    (h2 : (2 : k) ≠ 0) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) {x y : K} (hgen : k⟮x, y⟯ = ⊤)
    (hxy : x ^ 2 = algebraMap k K a * y ^ 2 + algebraMap k K b)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} :
    w ∈ tameImage k K ↔
      {P | w P ≠ 1}.Finite ∧ ∏ᶠ P, Algebra.normUnits k (w P) = 1 := by
  by_cases hy : Transcendental k y
  swap
  · have := isAlgebraic_of_sq_eq (not_not.1 hy) hgen hxy
    have := Place.isEmpty_of_isAlgebraic k K
    simp [Subsingleton.elim w 1]
  have := NeZero.mk h2
  have hC : IsConicFunctionField a b K :=
    isConicFunctionField_iff.2 ⟨x, y, hxy, hy, hgen⟩
  have hK := hC.isFunctionField
  by_cases hind : index k K = 1
  · exact mem_tameImage_iff_of_genus_eq_zero_of_index_eq_one hK (hC.genus_eq_zero ha hb) hind
  · obtain ⟨p, D, h⟩ := exists_isConicModel ha hb hy hgen hxy hind
    have := h.isDomain h2 ha hb
    exact ⟨fun hw ↦ ⟨finite_setOf_ne_one_of_mem_tameImage hK hw,
      finprod_normUnits_eq_one_of_mem_tameImage hK hw⟩, fun hw ↦ h.mem_tameImage hw.1 hw.2⟩

end TauCeti
