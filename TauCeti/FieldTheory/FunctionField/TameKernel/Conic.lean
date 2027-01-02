/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Conic.Basic
public import TauCeti.FieldTheory.FunctionField.TameKernel.Image
import TauCeti.Algebra.Quaternion.Commutator
import TauCeti.FieldTheory.FunctionField.Conic.Model
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
import TauCeti.FieldTheory.FunctionField.TameKernel.GenusZero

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
with the subfield `k(q)` of `Q` (`TauCeti.QuaternionAlgebra.ConicPoint`, `TauCeti.IsConicModel`). So
`q` gives a unit of `k(P)`, whose norm is the reduced norm of `q`. Every unit of the residue field
of a place of degree two that is not in `k` arises in this way from an element `q` which determines
the place. A unit in `k` comes from a scalar quaternion, which can be used at every place of degree
two; the families that it gives at two such places have the same class modulo the tame image.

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
* `TauCeti.IsConicFunctionField.exact_totalTameHom_totalNormHom`: the exactness of the sequence of
  the two homomorphisms.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), Theorem 46.1. The geometry of the conic is as in §45; the
  places of degree two are treated here by the homomorphism from `Qˣ` to the cokernel.
-/

namespace TauCeti

open AlgebraicGeometry Divisor Function _root_.QuaternionAlgebra QuaternionAlgebra

open scoped Quaternion

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {a b : k}

namespace IsConicModel

variable {p : ConicPoint a b K} {D : Divisor k K} (h : IsConicModel p D)

include h

/-! ### The homomorphism from the quaternion algebra to the cokernel -/

open scoped Classical in
/-- The class modulo the tame image of the family given at `P` by a unit of the quaternion algebra
at which the form of `P` vanishes, and trivial elsewhere. -/
private noncomputable def cls (P : Place k K) :
    (h.point P).units →* (∀ P : Place k K, P.ResidueFieldˣ) ⧸ tameImage k K :=
  (QuotientGroup.mk' (tameImage k K)).comp
    ((MonoidHom.mulSingle (fun P : Place k K ↦ P.ResidueFieldˣ) P).comp
      (h.point P).eigenvalueUnits)

private theorem cls_apply [DecidableEq (Place k K)] (P : Place k K) (q : (h.point P).units) :
    h.cls P q = QuotientGroup.mk (Pi.mulSingle P ((h.point P).eigenvalueUnits q)) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq (Place k K)› (Classical.decEq _)
  rfl

/-- The class does not depend on the place of degree two. -/
private theorem cls_eq_cls {P Q : Place k K} (hP : P.degree = 2) (hQ : Q.degree = 2)
    (q : ℍ[k,a,b]ˣ) (hqP : q ∈ (h.point P).units) (hqQ : q ∈ (h.point Q).units) :
    h.cls P ⟨q, hqP⟩ = h.cls Q ⟨q, hqQ⟩ := by
  classical
  by_cases hq : (q : ℍ[k,a,b]) ∈ (algebraMap k ℍ[k,a,b]).range
  · obtain ⟨c, hc⟩ := hq
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact q.ne_zero (hc.symm.trans (map_zero _))
    have hval (R : Place k K) (hR : q ∈ (h.point R).units) : (h.point R).eigenvalueUnits ⟨q, hR⟩ =
        Units.map (algebraMap k R.ResidueField : k →* R.ResidueField) (.mk0 c hc0) := by
      refine Units.ext ((ConicPoint.coe_eigenvalueUnits ..).trans (.trans ?_
        ((h.point R).eigenvalue.commutes c)))
      exact congrArg _ (Subtype.ext hc.symm)
    rw [cls_apply, cls_apply, hval, hval, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    exact mulSingle_mul_mulSingle_inv_mem_tameImage h.isFunctionField
      ((linearlyEquivalent_iff_degree_eq_of_genus_eq_zero _ h.genus_eq_zero).2
        (by simp [hP, hQ])) _
  · have hP := h.principal_lineFn_eq hq ((h.point P).mem_units.1 hqP)
    obtain rfl := (h.form_point_eq_zero_iff hq hP).1 ((h.point Q).mem_units.1 hqQ)
    rfl

open scoped Classical in
/-- The tame symbols of the quotients of the functions of three elements whose forms vanish at
different places. -/
private theorem tameValue_fn_div {q r s : ℍ[k,a,b]} (hq : q ∉ (algebraMap k ℍ[k,a,b]).range)
    (hr : r ∉ (algebraMap k ℍ[k,a,b]).range) (hs : s ∉ (algebraMap k ℍ[k,a,b]).range)
    {P Q R : Place k K}
    (hP : principal h.isFunctionField (h.lineFn q hq) = WeilDivisor.ofPoint P - D)
    (hQ : principal h.isFunctionField (h.lineFn r hr) = WeilDivisor.ofPoint Q - D)
    (hR : principal h.isFunctionField (h.lineFn s hs) = WeilDivisor.ofPoint R - D)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) (S : Place k K) :
    (S.tameValue (h.lineFn q hq / h.lineFn s hs) (h.lineFn r hr / h.lineFn s hs) : S.ResidueField) =
      if S = P then (h.point S).form s / (h.point S).form r
      else if S = Q then (h.point S).form q / (h.point S).form s
      else if S = R then -((h.point S).form r / (h.point S).form q) else 1 := by
  have hf : S.ord ((h.lineFn q hq / h.lineFn s hs : Kˣ) : K) =
      (WeilDivisor.ofPoint P).coeff S - (WeilDivisor.ofPoint R).coeff S := by
    rw [Units.val_div_eq_div_val, S.ord_div (Units.ne_zero _) (Units.ne_zero _), h.ord_lineFn hq hP,
      h.ord_lineFn hs hR, sub_sub_sub_cancel_right]
  have hg : S.ord ((h.lineFn r hr / h.lineFn s hs : Kˣ) : K) =
      (WeilDivisor.ofPoint Q).coeff S - (WeilDivisor.ofPoint R).coeff S := by
    rw [Units.val_div_eq_div_val, S.ord_div (Units.ne_zero _) (Units.ne_zero _), h.ord_lineFn hr hQ,
      h.ord_lineFn hs hR, sub_sub_sub_cancel_right]
  by_cases hSR : S = R
  · subst hSR
    -- both functions have a simple pole
    have hqS : (h.point S).form q ≠ 0 := by rwa [Ne, h.form_point_eq_zero_iff hq hP, eq_comm]
    have hrS : (h.point S).form r ≠ 0 := by rwa [Ne, h.form_point_eq_zero_iff hr hQ, eq_comm]
    rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hQR.symm] at hg
    have hfg : S.ord ((h.lineFn q hq / h.lineFn r hr : Kˣ) : K) = 0 := by
      rw [Units.val_div_eq_div_val, S.ord_div (Units.ne_zero _) (Units.ne_zero _),
        h.ord_lineFn hq hP, h.ord_lineFn hr hQ, WeilDivisor.coeff_ofPoint_of_ne hPR.symm,
        WeilDivisor.coeff_ofPoint_of_ne hQR.symm, sub_self]
    have htame : S.tameValue (h.lineFn q hq / h.lineFn s hs) (h.lineFn r hr / h.lineFn s hs) =
        -(S.residueUnit _ hfg)⁻¹ := by
      rw [← div_mul_div_cancel (h.lineFn q hq) (h.lineFn r hr) (h.lineFn s hs),
        S.tameValue_mul_left, S.tameValue_of_ord_eq_zero_left hfg, S.tameValue_self, hg]
      simp
    rw [htame, Units.val_neg, Units.val_inv_eq_inv_val, h.residueUnit_lineFn_div hq hr hrS]
    simp [hPR.symm, hQR.symm]
  have hsS : (h.point S).form s ≠ 0 := by rwa [Ne, h.form_point_eq_zero_iff hs hR]
  rw [WeilDivisor.coeff_ofPoint_of_ne hSR, sub_zero] at hf hg
  rw [ite_eq_right hSR]
  by_cases hSP : S = P
  · subst hSP
    rw [WeilDivisor.coeff_ofPoint_self] at hf
    rw [WeilDivisor.coeff_ofPoint_of_ne hPQ] at hg
    rw [ite_eq_left rfl, S.tameValue_of_ord_eq_one_of_ord_eq_zero hf hg, Units.val_inv_eq_inv_val,
      h.residueUnit_lineFn_div hr hs hsS, inv_div]
  rw [WeilDivisor.coeff_ofPoint_of_ne hSP] at hf
  rw [ite_eq_right hSP]
  by_cases hSQ : S = Q
  · subst hSQ
    rw [WeilDivisor.coeff_ofPoint_self] at hg
    rw [ite_eq_left rfl, S.tameValue_of_ord_eq_zero_of_ord_eq_one hf hg,
      h.residueUnit_lineFn_div hq hs hsS]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hSQ] at hg
    rw [ite_eq_right hSQ, S.tameValue_of_ord_eq_zero hf hg, Units.val_one]

/-- The case of `cls_mul_cls` in which the three places are different: the relation is the tame
symbol of the quotients of the functions of `q`, `star q * (q * r)` and `q * r`. -/
private theorem cls_mul_cls_of_ne {P Q R : Place k K} (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (q r : ℍ[k,a,b]ˣ) (hqP : q ∈ (h.point P).units) (hrQ : r ∈ (h.point Q).units)
    (hqrR : q * r ∈ (h.point R).units)
    (hq : (q : ℍ[k,a,b]) ∉ (algebraMap k ℍ[k,a,b]).range)
    (hr : star (q : ℍ[k,a,b]) * (q * r) ∉ (algebraMap k ℍ[k,a,b]).range)
    (hqr : ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ∉ (algebraMap k ℍ[k,a,b]).range) :
    h.cls R ⟨q * r, hqrR⟩ = h.cls P ⟨q, hqP⟩ * h.cls Q ⟨r, hrQ⟩ := by
  classical
  have hxQ : (h.point Q).form (star (q : ℍ[k,a,b]) * (q * r)) = 0 := by
    rw [← mul_assoc, star_mul_self, coe_mul_eq_smul, map_smul, (h.point Q).mem_units.1 hrQ,
      smul_zero]
  have hP := h.principal_lineFn_eq hq ((h.point P).mem_units.1 hqP)
  have hQ := h.principal_lineFn_eq hr hxQ
  have hR := h.principal_lineFn_eq hqr ((h.point R).mem_units.1 hqrR)
  have hmem := (h.lineFn _ hq / h.lineFn _ hqr).tameValue_mem_tameImage (k := k)
    (h.lineFn _ hr / h.lineFn _ hqr)
  have hval : (fun S : Place k K ↦
      S.tameValue (h.lineFn _ hq / h.lineFn _ hqr) (h.lineFn _ hr / h.lineFn _ hqr)) =
      Pi.mulSingle R ((h.point R).eigenvalueUnits ⟨q * r, hqrR⟩) *
        (Pi.mulSingle P ((h.point P).eigenvalueUnits ⟨q, hqP⟩) *
          Pi.mulSingle Q ((h.point Q).eigenvalueUnits ⟨r, hrQ⟩))⁻¹ := by
    funext S
    refine Units.ext ?_
    rw [h.tameValue_fn_div hq hr hqr hP hQ hR hPQ hPR hQR]
    split_ifs with hSP hSQ hSR
    · subst hSP
      have hxq := (h.point S).mem_subalgebra.2 ((h.point S).mem_units.1 hqP)
      have hne : (h.point S).form ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b]) ≠ 0 := by
        rwa [Ne, h.form_point_eq_zero_iff hqr hR]
      have := (h.point S).form_star_mul_eq ⟨q, hxq⟩ ((q * r : ℍ[k,a,b]ˣ) : ℍ[k,a,b])
      rw [Units.val_mul] at this hne ⊢
      rw [this, div_mul_cancel_right₀ hne]
      simp [hPQ, hPR]
    · subst hSQ
      have hxr := (h.point S).mem_subalgebra.2 ((h.point S).mem_units.1 hrQ)
      have hne : (h.point S).form (q : ℍ[k,a,b]) ≠ 0 := by
        rwa [Ne, h.form_point_eq_zero_iff hq hP]
      rw [Units.val_mul, (h.point S).form_mul_eq ⟨r, hxr⟩, div_mul_cancel_right₀ hne]
      simp [hQR, hSP]
    · subst hSR
      have hxqr := (h.point S).mem_subalgebra.2 ((h.point S).mem_units.1 hqrR)
      have hne : (h.point S).form (q : ℍ[k,a,b]) ≠ 0 := by
        rwa [Ne, h.form_point_eq_zero_iff hq hP]
      rw [← Units.val_mul q r, (h.point S).form_mul_eq ⟨_, hxqr⟩, (h.point S).form_star, mul_neg,
        neg_div, neg_neg, mul_div_cancel_right₀ _ hne]
      simp [hSP, hSQ]
    · simp [hSP, hSQ, hSR]
  rw [hval, ← div_eq_mul_inv] at hmem
  rw [cls_apply, cls_apply, cls_apply, ← QuotientGroup.mk_mul]
  exact QuotientGroup.eq_iff_div_mem.2 hmem

/-- **The class is multiplicative.** -/
private theorem cls_mul_cls {P Q R : Place k K} (hP : P.degree = 2) (hQ : Q.degree = 2)
    (hR : R.degree = 2) (q r : ℍ[k,a,b]ˣ) (hqP : q ∈ (h.point P).units)
    (hrQ : r ∈ (h.point Q).units) (hqrR : q * r ∈ (h.point R).units) :
    h.cls R ⟨q * r, hqrR⟩ = h.cls P ⟨q, hqP⟩ * h.cls Q ⟨r, hrQ⟩ := by
  by_cases hS : ∃ S : Place k K, S.degree = 2 ∧ q ∈ (h.point S).units ∧ r ∈ (h.point S).units
  · obtain ⟨S, hS, hqS, hrS⟩ := hS
    rw [h.cls_eq_cls hP hS q hqP hqS, h.cls_eq_cls hQ hS r hrQ hrS, ← map_mul,
      h.cls_eq_cls hR hS _ hqrR (mul_mem hqS hrS)]
    rfl
  push Not at hS
  have hscalar {x : ℍ[k,a,b]} (hx : x ∈ (algebraMap k ℍ[k,a,b]).range) (S : Place k K) :
      (h.point S).form x = 0 := by
    obtain ⟨c, rfl⟩ := hx
    exact (h.point S).form_coe c
  have hrP := hS P hP hqP
  have hqQ := fun hq ↦ hS Q hQ hq hrQ
  have hqrP : q * r ∉ (h.point P).units := by rwa [Subgroup.mul_mem_cancel_left _ hqP]
  have hqrQ : q * r ∉ (h.point Q).units := by rwa [Subgroup.mul_mem_cancel_right _ hrQ]
  refine h.cls_mul_cls_of_ne ?_ ?_ ?_ q r hqP hrQ hqrR
    (fun hx ↦ hqQ ((h.point Q).mem_units.2 (hscalar hx Q))) (fun hx ↦ hrP ?_)
    fun hx ↦ hqrP ((h.point P).mem_units.2 (hscalar hx P))
  · rintro rfl
    exact hrP hrQ
  · rintro rfl
    exact hqrP hqrR
  · rintro rfl
    exact hqrQ hqrR
  · have := hscalar hx P
    rw [← mul_assoc, star_mul_self, coe_mul_eq_smul, map_smul] at this
    exact (h.point P).mem_units.2 ((smul_eq_zero.1 this).resolve_left
      ((isUnit_iff_normForm_isUnit a 0 b (q : ℍ[k,a,b])).1 q.isUnit).ne_zero)

/-- The homomorphism from the units of the quaternion algebra to the cokernel of the tame symbols
that sends `q` to the class of the family given by `q` at a place of degree two whose form vanishes
at `q`. -/
private noncomputable def toCokernel :
    ℍ[k,a,b]ˣ →* (∀ P : Place k K, P.ResidueFieldˣ) ⧸ tameImage k K :=
  have hex (q : ℍ[k,a,b]ˣ) := (h.exists_form_point_eq_zero q).choose_spec
  .mk' (fun q ↦ h.cls _ ⟨q, (ConicPoint.mem_units _).2 (hex q).2⟩) fun q r ↦
    h.cls_mul_cls (hex q).1 (hex r).1 (hex (q * r)).1 q r _ _ _

/-- The homomorphism can be computed at any place of degree two whose form vanishes at `q`. -/
private theorem toCokernel_eq {P : Place k K} (hP : P.degree = 2) (q : ℍ[k,a,b]ˣ)
    (hq : q ∈ (h.point P).units) : h.toCokernel q = h.cls P ⟨q, hq⟩ := by
  rw [toCokernel, MonoidHom.mk'_apply]
  exact h.cls_eq_cls (h.exists_form_point_eq_zero q).choose_spec.1 hP q _ hq

/-- **Weil reciprocity suffices for a conic without rational point.** -/
private theorem mem_tameImage {w : ∀ P : Place k K, P.ResidueFieldˣ}
    (hw : {P | w P ≠ 1}.Finite) (hnorm : ∏ᶠ P, Algebra.normUnits k (w P) = 1) :
    w ∈ tameImage k K := by
  classical
  have hK := h.isFunctionField
  have := h.isDomain
  -- modulo the tame image, `w` comes from the quaternion algebra
  obtain ⟨v, hv, q, hq⟩ := exists_mem_tameImage_inv_mul_mem hK h.genus_eq_zero
    (H := h.toCokernel.range.comap (QuotientGroup.mk' (tameImage k K))) (fun P hP u ↦ by
      have hP2 := hP.trans h.index_eq_two
      obtain ⟨⟨q, hq⟩, rfl⟩ :=
        (h.point P).eigenvalueUnits_surjective (P.degree_eq_finrank.symm.trans hP2) u
      exact ⟨q, by rw [h.toCokernel_eq hP2 q hq, cls_apply, QuotientGroup.mk'_apply]⟩) hw
  rw [QuotientGroup.mk'_apply] at hq
  -- the reduced norm of `q` is the product of the norms of `w`
  obtain ⟨P, hP, hqP⟩ := h.exists_form_point_eq_zero q
  have hqP := (h.point P).mem_units.2 hqP
  let s : ∀ P : Place k K, P.ResidueFieldˣ :=
    Pi.mulSingle P ((h.point P).eigenvalueUnits ⟨q, hqP⟩)
  have hqs : h.toCokernel q = QuotientGroup.mk s :=
    (h.toCokernel_eq hP q hqP).trans (h.cls_apply ..)
  have hmem : w⁻¹ * s ∈ tameImage k K := by
    have := mul_mem (inv_mem hv) (QuotientGroup.eq.1 (hq.symm.trans hqs))
    rwa [mul_inv_rev, inv_inv, mul_comm w⁻¹ v, mul_assoc, inv_mul_cancel_left] at this
  have hs : ∏ᶠ R, Algebra.normUnits k (s R) = 1 := by
    rw [← mul_inv_cancel_left w s,
      Place.finprod_normUnits_mul (Place.hasFiniteMulSupport_normUnits hw)
        (Place.hasFiniteMulSupport_normUnits (finite_setOf_ne_one_of_mem_tameImage hK hmem)), hnorm,
      finprod_normUnits_eq_one_of_mem_tameImage hK hmem, one_mul]
  rw [Place.finprod_normUnits_mulSingle, Units.ext_iff, Algebra.coe_normUnits,
    ConicPoint.coe_eigenvalueUnits,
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
  · have := isAlgebraic_of_sq_eq hxy (not_not.1 hy) hgen
    have := Place.isEmpty_of_isAlgebraic k K
    simp [Subsingleton.elim w 1]
  have := NeZero.mk h2
  have hC : IsConicFunctionField a b K :=
    isConicFunctionField_iff.2 ⟨x, y, hxy, hy, hgen⟩
  have hK := hC.isFunctionField
  by_cases hind : index k K = 1
  · exact mem_tameImage_iff_of_genus_eq_zero_of_index_eq_one hK hC.genus_eq_zero hind
  · obtain ⟨p, D, h⟩ := hC.exists_isConicModel ha hb hind
    exact ⟨fun hw ↦ ⟨finite_setOf_ne_one_of_mem_tameImage hK hw,
      finprod_normUnits_eq_one_of_mem_tameImage hK hw⟩, fun hw ↦ h.mem_tameImage hw.1 hw.2⟩

/-- **The tame symbols of the function field of a conic form an exact sequence**
`K₂ᴹ(K) → ⨁_P k(P)ˣ → kˣ` with the norms (Elman–Karpenko–Merkurjev, Theorem 46.1), for a conic
`x² = a y² + b` with `2`, `a` and `b` nonzero in `k`. The conic need not have a rational point. -/
theorem IsConicFunctionField.exact_totalTameHom_totalNormHom {k K : Type*} [Field k] [Field K]
    [Algebra k K] (h2 : (2 : k) ≠ 0) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsConicFunctionField a b K) :
    Function.Exact (totalTameHom h.isFunctionField) (totalNormHom k K) := by
  obtain ⟨x, y, hxy, -, hgen⟩ := isConicFunctionField_iff.1 h
  exact (exact_totalTameHom_totalNormHom_iff _).2 fun w hw hnorm ↦
    (mem_tameImage_iff_of_sq_eq h2 ha hb hgen hxy).2 ⟨hw, hnorm⟩

end TauCeti
