/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Conic.Invariants
public import TauCeti.FieldTheory.FunctionField.Conic.Point
public import TauCeti.FieldTheory.FunctionField.Divisor.Index
public import TauCeti.FieldTheory.FunctionField.Place.Residue
import TauCeti.FieldTheory.FunctionField.Gonality.Index
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental

/-!
# Conics without rational points: lines, places and the quaternion algebra

Let `K / k` be the function field of a smooth conic `x² = a y² + b z²` without rational point, over
a field `k` of characteristic different from two. This file describes the places of degree two of
`K / k` by the quaternion algebra `Q = ℍ[k,a,b]`.

An element `q` of `Q` that is not a scalar gives the line `q.imI z + q.imJ y - q.imK x = 0` in the
projective plane. The corresponding function is the value at `q` of the linear form of the generic
point (`TauCeti.QuaternionAlgebra.ConicPoint.form`). Since all places have even degree, the line
meets the conic in a single place, and this place has degree two. A place gives a point of the conic
with coordinates in its residue field, and it lies on the line of `q` exactly when the form of this
point vanishes at `q`. It follows that `Q` is a division algebra.

## Main definitions

* `TauCeti.IsConicModel p D`: the conic with generic point `p` is a model of `K / k`, and lines cut
  out divisors equivalent to `D`.
* `TauCeti.IsConicModel.point`: the point of the conic given by a place.
* `TauCeti.IsConicModel.lineFn`: the function of a line.

## Main results

* `TauCeti.IsConicFunctionField.exists_isConicModel`: the function field of a smooth conic has such
  a model if its index is not one.
* `TauCeti.IsConicModel.exists_principal_lineFn_eq`: a line meets the conic in a single place,
  of degree two.
* `TauCeti.IsConicModel.form_point_eq_zero_iff`: this is the only place whose form vanishes at the
  element that gives the line, and `TauCeti.IsConicModel.exists_sub_smul_mem_range` says that the
  place determines the line.
* `TauCeti.IsConicModel.ne_sq_sub_mul_sq` and `TauCeti.IsConicModel.isDomain`: the conic has no
  rational point, and its quaternion algebra is a division algebra.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §45.
-/

public section

namespace TauCeti

open AlgebraicGeometry Divisor _root_.QuaternionAlgebra QuaternionAlgebra

open scoped Quaternion _root_.IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {a b : k}

/-- The projective conic `x² = a y² + b z²` as a model of its function field `K / k`, in the case
without rational point. The point `p` with coordinates in `K` is the generic point, and `D` is the
divisor of degree two that a line cuts out on the conic, as the divisor of the least orders of the
coordinates of `p`. -/
structure IsConicModel (p : ConicPoint a b K) (D : Divisor k K) : Prop where
  /-- The field is a function field of one variable. -/
  isFunctionField : IsFunctionField k K
  /-- The field of constants is exact. -/
  isIntegrallyClosedIn : IsIntegrallyClosedIn k K
  /-- The genus is zero. -/
  genus_eq_zero : genus k K = 0
  /-- Every place has even degree. -/
  index_eq_two : index k K = 2
  /-- A line meets the conic in a divisor of degree two. -/
  degree_eq : degree D = 2
  /-- The conic does not lie on a line. -/
  mem_range_of_form_eq_zero {q : ℍ[k,a,b]} : p.form q = 0 → q ∈ (algebraMap k ℍ[k,a,b]).range
  /-- Every place gives a point of the conic, to which `p` reduces after division by a function of
  the order prescribed by `D`. -/
  exists_reduction (P : Place k K) : ∃ (c : Kˣ) (r : ConicPoint a b P.ResidueField),
    P.ord (c : K) = -D.coeff P ∧
      ∀ q, ∃ h : p.form q / c ∈ P.integers, IsLocalRing.residue P.integers ⟨_, h⟩ = r.form q

namespace IsConicModel

variable {p : ConicPoint a b K} {D : Divisor k K} (h : IsConicModel p D)

include h

/-- The coordinates of the point of the conic given by a place. -/
noncomputable def point (P : Place k K) : ConicPoint a b P.ResidueField :=
  (h.exists_reduction P).choose_spec.choose

/-- The defining property of the point given by a place: after division by a function `c` whose
order is the least possible one, the values of the form of `p` reduce to those of the form of the
point. -/
theorem exists_residue_eq_form_point (P : Place k K) :
    ∃ c : Kˣ, P.ord (c : K) = -D.coeff P ∧ ∀ q, ∃ hq : p.form q / c ∈ P.integers,
      IsLocalRing.residue P.integers ⟨_, hq⟩ = (h.point P).form q :=
  ⟨_, (h.exists_reduction P).choose_spec.choose_spec⟩

/-- The function of the line given by an element of the quaternion algebra that is not a scalar: the
value of the form of the generic point. -/
noncomputable def lineFn (q : ℍ[k,a,b]) (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) : Kˣ :=
  .mk0 (p.form q) (mt h.mem_range_of_form_eq_zero hq)

@[simp]
theorem coe_lineFn {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) :
    (h.lineFn q hq : K) = p.form q :=
  Units.val_mk0 _

/-- The function of `q` has at every place at least the order prescribed by `D`. -/
theorem neg_coeff_le_ord_lineFn {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    (P : Place k K) : -D.coeff P ≤ P.ord (h.lineFn q hq : K) := by
  obtain ⟨c, hc, hr⟩ := h.exists_residue_eq_form_point P
  have h1 := P.mem_integers_iff_ord_nonneg.1 (hr q).1
  rw [← h.coe_lineFn hq, P.ord_div (Units.ne_zero _) c.ne_zero, hc] at h1
  omega

/-- The form of the point given by a place vanishes at `q` exactly when the order of the function of
`q` exceeds the one prescribed by `D`. -/
theorem form_point_eq_zero_iff_neg_coeff_lt_ord {q : ℍ[k,a,b]}
    (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) (P : Place k K) :
    (h.point P).form q = 0 ↔ -D.coeff P < P.ord (h.lineFn q hq : K) := by
  obtain ⟨c, hc, hr⟩ := h.exists_residue_eq_form_point P
  obtain ⟨hint, hres⟩ := hr q
  have h0 : p.form q ≠ 0 := h.coe_lineFn hq ▸ (h.lineFn q hq).ne_zero
  rw [← hres, P.residue_eq_zero_iff_ord_pos (f := ⟨_, hint⟩) (div_ne_zero h0 c.ne_zero),
    P.ord_div h0 c.ne_zero, hc, coe_lineFn]
  omega

/-- The residue of a quotient of two functions. -/
theorem residueUnit_lineFn_div {q r : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    (hr : r ∉ (algebraMap k ℍ[k,a,b]).range) {P : Place k K} (hrP : (h.point P).form r ≠ 0)
    (hord : P.ord ((h.lineFn q hq / h.lineFn r hr : Kˣ) : K) = 0) :
    (P.residueUnit _ hord : P.ResidueField) = (h.point P).form q / (h.point P).form r := by
  obtain ⟨c, -, hred⟩ := h.exists_residue_eq_form_point P
  obtain ⟨hq1, hq2⟩ := hred q
  obtain ⟨hr1, hr2⟩ := hred r
  rw [eq_div_iff hrP, P.coe_residueUnit, ← hq2, ← hr2, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  have := (h.lineFn r hr).ne_zero
  simp only [coe_lineFn, Units.val_div_eq_div_val, MulMemClass.coe_mul] at this ⊢
  field_simp

/-- **A line meets the conic in a single place of degree two**: the function of an element that is
not a scalar has divisor `P - D` for a place `P` of degree two. -/
theorem exists_principal_lineFn_eq {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) :
    ∃ P : Place k K, P.degree = 2 ∧
      principal h.isFunctionField (h.lineFn q hq) = WeilDivisor.ofPoint P - D := by
  have hE : 0 ≤ principal h.isFunctionField (h.lineFn q hq) + D := by
    refine WeilDivisor.le_iff.2 fun P ↦ ?_
    have := h.neg_coeff_le_ord_lineFn hq P
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, coeff_principal]
    omega
  have hdeg : degree (principal h.isFunctionField (h.lineFn q hq) + D) = 2 := by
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
theorem ord_lineFn {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range) {P : Place k K}
    (hP : principal h.isFunctionField (h.lineFn q hq) = WeilDivisor.ofPoint P - D) (Q : Place k K) :
    Q.ord (h.lineFn q hq : K) = (WeilDivisor.ofPoint P).coeff Q - D.coeff Q := by
  rw [← coeff_principal h.isFunctionField, hP, WeilDivisor.coeff_sub]

/-- The form of a place `Q` vanishes at `q` exactly when `Q` is the place of `q`. -/
theorem form_point_eq_zero_iff {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    {P : Place k K} (hP : principal h.isFunctionField (h.lineFn q hq) = WeilDivisor.ofPoint P - D)
    {Q : Place k K} : (h.point Q).form q = 0 ↔ Q = P := by
  rw [h.form_point_eq_zero_iff_neg_coeff_lt_ord hq Q, h.ord_lineFn hq hP]
  rcases eq_or_ne Q P with rfl | hQ
  · simp
  · simp [hQ, WeilDivisor.coeff_ofPoint_of_ne hQ]

/-- An element that is not a scalar has the divisor given by the place at which its form
vanishes. -/
theorem principal_lineFn_eq {q : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    {P : Place k K} (hP : (h.point P).form q = 0) :
    principal h.isFunctionField (h.lineFn q hq) = WeilDivisor.ofPoint P - D := by
  obtain ⟨Q, -, hQ⟩ := h.exists_principal_lineFn_eq hq
  rwa [(h.form_point_eq_zero_iff hq hQ).1 hP]

/-- If the forms of two elements vanish at the same place and the second one is not a scalar, then
the first one is a multiple of the second plus a scalar. -/
theorem exists_sub_smul_mem_range {q r : ℍ[k,a,b]} (hr : r ∉ (algebraMap k ℍ[k,a,b]).range)
    {P : Place k K} (hqP : (h.point P).form q = 0) (hrP : (h.point P).form r = 0) :
    ∃ c : k, q - c • r ∈ (algebraMap k ℍ[k,a,b]).range := by
  by_cases hq : q ∈ (algebraMap k ℍ[k,a,b]).range
  · exact ⟨0, by rwa [zero_smul, sub_zero]⟩
  obtain ⟨c, hc⟩ := exists_units_algebraMap_mul_of_principal_eq h.isFunctionField
    h.isIntegrallyClosedIn
    ((h.principal_lineFn_eq hq hqP).trans (h.principal_lineFn_eq hr hrP).symm)
  rw [coe_lineFn, coe_lineFn] at hc
  exact ⟨c, h.mem_range_of_form_eq_zero (by rw [map_sub, map_smul, Algebra.smul_def, hc, sub_self])⟩

/-- The coefficient `a` of a conic without rational point is not zero. -/
theorem left_ne_zero : a ≠ 0 := by
  -- otherwise `x / z` is a square root of `b`, hence a constant
  rintro rfl
  have hex := h.isIntegrallyClosedIn
  have hz : p.z ≠ 0 := fun hz ↦ by
    obtain ⟨_, hc⟩ := h.mem_range_of_form_eq_zero (q := ⟨0, 1, 0, 0⟩)
      (by simp [ConicPoint.form_apply, hz])
    simpa using congrArg QuaternionAlgebra.imI hc
  have hsq : (p.x / p.z) ^ 2 = algebraMap k K b := by
    rw [div_pow, p.sq_eq]
    field_simp
    simp
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.1
    (IsIntegral.of_pow two_pos (hsq ▸ isIntegral_algebraMap) : IsIntegral k (p.x / p.z))
  obtain ⟨_, hd⟩ := h.mem_range_of_form_eq_zero (q := ⟨0, c, 0, 1⟩) (by
    simp [ConicPoint.form_apply, Algebra.smul_def, hc, hz])
  simpa using congrArg QuaternionAlgebra.imK hd

/-- **The conic has no rational point**: `b` is not of the form `s² - a t²`, that is, the affine
conic `x² = a y² + b` has no point `(s, t)` over `k`. -/
theorem ne_sq_sub_mul_sq (s t : k) : b ≠ s ^ 2 - a * t ^ 2 := by
  -- The lines `x = s` and `y = ± t` through a rational point `(s, t)` and its reflections would
  -- each meet the conic in a single place of degree two, and the relation
  -- `(x - s) (x + s) = a (y - t) (y + t)` would make two of these places equal.
  intro hst
  have hx : (⟨0, -s, 0, -1⟩ : ℍ[k,a,b]) ∉ (algebraMap k ℍ[k,a,b]).range :=
    fun ⟨_, hc⟩ ↦ by simpa using congrArg QuaternionAlgebra.imK hc
  obtain ⟨P, -, hP⟩ := h.exists_principal_lineFn_eq hx
  have hP0 := (h.form_point_eq_zero_iff hx hP).2 rfl
  -- a second line through `P` gives a contradiction
  have key {t' : k} (ht : (h.point P).form ⟨0, -t', 1, 0⟩ = 0) : False := by
    obtain ⟨c, d, hd⟩ := h.exists_sub_smul_mem_range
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
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hrel).resolve_left (by simpa using h.left_ne_zero))
    with h0 | h0
  exacts [key h0, key h0]

/-- The form of some place of degree two vanishes at a given element: for an element that is not a
scalar this is the place in which its line meets the conic. -/
theorem exists_form_point_eq_zero (q : ℍ[k,a,b]) :
    ∃ P : Place k K, P.degree = 2 ∧ (h.point P).form q = 0 := by
  by_cases hq : q ∈ (algebraMap k ℍ[k,a,b]).range
  · obtain ⟨P, hP, -⟩ := h.exists_principal_lineFn_eq (q := ⟨0, 1, 0, 0⟩)
      (fun ⟨_, hc⟩ ↦ by simpa using congrArg QuaternionAlgebra.imI hc)
    obtain ⟨c, rfl⟩ := hq
    exact ⟨P, hP, (h.point P).form_coe c⟩
  · obtain ⟨P, hP, hPq⟩ := h.exists_principal_lineFn_eq hq
    exact ⟨P, hP, (h.form_point_eq_zero_iff hq hPq).2 rfl⟩

/-- **The quaternion algebra of a conic without rational point is a division algebra.** -/
theorem isDomain : IsDomain ℍ[k,a,b] := by
  refine (isDomain_iff_anisotropic_normForm a 0 b).2 fun q hq ↦ ?_
  by_contra hq0
  -- an element of reduced norm zero that is a scalar is zero
  have hscalar {r : ℍ[k,a,b]} (hr : r ∈ (algebraMap k ℍ[k,a,b]).range)
      (hr0 : normForm a 0 b r = 0) : r = 0 := by
    obtain ⟨c, rfl⟩ := hr
    rw [coe_algebraMap, normForm_coe] at hr0
    simp [pow_eq_zero_iff two_ne_zero |>.1 hr0]
  -- If the eigenvalue of `q` at a place is zero, then the place determines `q` up to a factor and
  -- contains `j q`. So `q` is an eigenvector of `j`, and `b = j²` is a square.
  have key (P : Place k K) {q : ℍ[k,a,b]} (hq0 : q ≠ 0) (hq : normForm a 0 b q = 0)
      (hqP : q ∈ (h.point P).subalgebra) (he : (h.point P).eigenvalue ⟨q, hqP⟩ = 0) : False := by
    let j : ℍ[k,a,b] := ⟨0, 0, 1, 0⟩
    have hjj : j * j = algebraMap k _ b := by ext <;> simp [j]
    have hjP : (h.point P).form (j * q) = 0 := by
      rw [(h.point P).form_mul_eq ⟨q, hqP⟩, he, zero_mul]
    obtain ⟨d, hd⟩ := h.exists_sub_smul_mem_range (fun hr ↦ hq0 (hscalar hr hq)) hjP
      ((h.point P).mem_subalgebra.1 hqP)
    have hjq : j * q = d • q := by
      refine sub_eq_zero.1 (hscalar hd ?_)
      rw [Algebra.smul_def, ← sub_mul, normForm_mul, hq, mul_zero]
    have hb : b • q = (d ^ 2) • q := by
      rw [Algebra.smul_def, ← hjj, mul_assoc, hjq, mul_smul_comm, hjq, smul_smul, sq]
    exact h.ne_sq_sub_mul_sq d 0 (by simpa using smul_left_injective k hq0 hb)
  obtain ⟨P, -, hP⟩ := h.exists_form_point_eq_zero q
  have hqP := (h.point P).mem_subalgebra.2 hP
  have hmul := (h.point P).eigenvalue_mul_eigenvalue_star ⟨q, hqP⟩
  rw [show normForm a 0 b q = 0 from hq, map_zero, mul_eq_zero] at hmul
  rcases hmul with he | he
  · exact key P hq0 hq hqP he
  · exact key P (star_ne_zero.2 hq0) (by rwa [normForm_star])
      ((h.point P).star_mem_subalgebra hqP) he

end IsConicModel

/-- **The function field of a smooth conic without rational point has the conic as a model**, with
the divisor of the poles of `y`. The index of the function field is one if the conic has a rational
point, and two otherwise. -/
theorem IsConicFunctionField.exists_isConicModel [NeZero (2 : k)] (ha : a ≠ 0) (hb : b ≠ 0)
    (hC : IsConicFunctionField a b K) (hind : index k K ≠ 1) :
    ∃ (p : ConicPoint a b K) (D : Divisor k K), IsConicModel p D := by
  have hK := hC.isFunctionField
  have hex := hC.isIntegrallyClosedIn ha hb
  obtain ⟨x, y, hxy, hy, hgen⟩ := isConicFunctionField_iff.1 hC
  have hfin := finrank_adjoin_eq_two_of_sq_eq ha hb hxy hy hgen
  have hx : x ∉ k⟮y⟯ := fun hx ↦ by
    have htop : k⟮y⟯ = ⊤ := top_le_iff.1 (hgen ▸ IntermediateField.adjoin_le_iff.2
      (Set.pair_subset hx (IntermediateField.mem_adjoin_simple_self k y)))
    rw [htop, IntermediateField.finrank_top] at hfin
    omega
  lift y to Kˣ using isUnit_iff_ne_zero.2 hy.ne_zero
  let p : ConicPoint a b K := ⟨x, y, 1, by simpa using hxy, .inr (.inr one_ne_zero)⟩
  let D : Divisor k K := poles hK y
  have hy0 : (y : K) ∉ (⊥ : IntermediateField k K) := fun h ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  have hlin : LinearIndependent k ![p.x, p.y, p.z] :=
    linearIndependent_triple_of_notMem_adjoin hy0 hx
  refine ⟨p, D, hK, hex, hC.genus_eq_zero, ?_, ?_, (p.form_eq_zero_iff_mem_range hlin).1,
    fun P ↦ ?_⟩
  · exact ((Nat.dvd_prime Nat.prime_two).1
      (index_dvd_two_of_genus_eq_zero hK hex hC.genus_eq_zero)).resolve_left hind
  · rw [degree_poles hK y hy, hfin, Nat.cast_ofNat]
  · obtain ⟨c, r, hc, -, ⟨hyc, -⟩, ⟨hzc, -⟩, hr⟩ := p.exists_reduction P
    refine ⟨c, r, ?_, hr⟩
    have hcD : (c : K) ∈ riemannRochSpace D := by
      rcases hc with hc | hc | hc <;> rw [hc]
      exacts [mem_riemannRochSpace_poles_of_sq_eq hK hxy, mem_riemannRochSpace_poles hK y,
        one_mem_riemannRochSpace_iff.2 (poles_nonneg hK _)]
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord c.ne_zero).1 hcD P
    have h2 {z : K} (hz : z ≠ 0) (hzc : z / c ∈ P.integers) : P.ord (c : K) ≤ P.ord z := by
      have := P.mem_integers_iff_ord_nonneg.1 hzc
      rw [P.ord_div hz c.ne_zero] at this
      omega
    have h3 := h2 one_ne_zero hzc
    have h4 := h2 y.ne_zero hyc
    rw [P.ord_one] at h3
    rw [coeff_poles] at h1 ⊢
    omega

end TauCeti
