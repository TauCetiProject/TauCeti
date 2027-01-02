/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Index
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.TameKernel.Image
import Mathlib.Algebra.Group.Submonoid.Finite
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero

/-!
# The tame image in genus zero

Let `K / k` be a function field of genus zero. This file studies which families of units of the
residue fields at the places of `K / k` are families of tame symbols, that is, lie in
`TauCeti.tameImage k K`.

The degrees of all places are multiples of the index of `K / k`. The main result is that modulo the
tame image every family with finite support is concentrated at the places whose degree is equal to
the index. The proof is an induction on the degree. If `P` is a place
whose degree is a proper multiple of the index, then a unit of the residue field of `P` is the value
of a quotient `f / h`, where the divisors of `f` and `h` only involve places of smaller degree, and
there is a function `t` with a simple zero at `P` whose poles are at places of smaller degree. The
symbol `{f / h, t}` then has the given value at `P`, and its other tame symbols are concentrated at
places of smaller degree.

If the index is one, the field is a rational function field, and the statement determines the tame
image: it consists of the families with finite support whose norms multiply to one.

## Main results

* `TauCeti.exists_mem_tameImage_eqOn_degree_ne_index`: the reduction to the places whose degree is
  the index.
* `TauCeti.exists_mem_tameImage_inv_mul_mem`: the same for subgroups: a subgroup that contains the
  families concentrated at one place whose degree is the index contains every family with finite
  support modulo the tame image.
* `TauCeti.mem_tameImage_iff_of_index_eq_one`: the tame image when the index is one.
* `TauCeti.mulSingle_mul_mulSingle_inv_mem_tameImage`: a constant can be moved from a place to any
  other place of the same degree.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §46, for the corresponding filtration by degree on the
  function field of a conic.
* J. Milnor, *Algebraic K-theory and quadratic forms*, Invent. Math. 9 (1970), 318–344, Theorem 2.3,
  for the induction on the degree in the rational case.
-/

public section

namespace TauCeti

open AlgebraicGeometry Divisor Function

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Every residue at a place of large degree is a tame symbol, up to places of smaller degree.**
Let `D` be an effective divisor of degree `m` on a function field of genus zero, and let `P` be a
place whose degree is a proper multiple of `m`. Then every unit of the residue field of `P` is the
value at `P` of a family in the tame image that is trivial at every other place of degree at least
the degree of `P`. -/
private theorem exists_mem_tameImage_apply_eq (hK : IsFunctionField k K) (hg : genus k K = 0)
    {D : Divisor k K} (hD : 0 ≤ D) {m : ℕ} (hm : degree D = m) {P : Place k K}
    (hmP : m ∣ P.degree) (hlt : m < P.degree)
    (u : P.ResidueFieldˣ) :
    ∃ w ∈ tameImage k K, w P = u ∧ ∀ Q, Q ≠ P → P.degree ≤ Q.degree → w Q = 1 := by
  obtain ⟨n, hn⟩ := hmP
  have hn2 : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hE : 0 ≤ n • D := nsmul_nonneg hD n
  have hEdeg : degree (n • D) = n * m := by rw [map_nsmul, hm, nsmul_eq_mul]
  have hPdeg : (P.degree : ℤ) = n * m + m := by rw [hn]; push_cast; ring
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; omega)
  have hnm : (m : ℤ) ≤ n * m := by
    exact_mod_cast Nat.le_mul_of_pos_left m (by omega)
  obtain ⟨f, h, hfE, hhE, hf, hh, hfh⟩ := exists_residueUnit_eq_mul_of_genus_eq_zero hK hg hE
    (P := P) (by omega) (by rw [hEdeg, hPdeg]; linarith) u
  -- a function with a simple zero at `P` and its poles along `D`
  obtain ⟨t, ht⟩ := (exists_principal_eq_iff_degree_eq_zero_of_genus_eq_zero hK hg
    (D := WeilDivisor.ofPoint P - (n + 1) • D)).2 (by
      rw [degree_sub, degree_ofPoint, map_nsmul, hm, hn]
      push_cast [nsmul_eq_mul]
      ring)
  have hDQ {Q : Place k K} (hQ : P.degree ≤ Q.degree) : D.coeff Q = 0 := by
    by_contra h
    have := degree_le_degree_of_coeff_ne_zero hD h
    omega
  have hord (Q : Place k K) : Q.ord (t : K) = (principal hK t).coeff Q := (coeff_principal ..).symm
  refine ⟨_, (f / h).tameValue_mem_tameImage t, ?_, fun Q hQP hQ ↦ ?_⟩
  · have htP : P.ord (t : K) = 1 := by simp [hord, ht, hDQ le_rfl]
    rw [P.tameValue_of_ord_eq_zero_of_ord_eq_one (Place.ord_div_eq_zero hf hh) htP,
      P.residueUnit_div hf hh, hfh, mul_div_cancel_right]
  · have hdeg : degree (n • D) < Q.degree := by
      have : (P.degree : ℤ) ≤ Q.degree := mod_cast hQ
      omega
    refine Q.tameValue_of_ord_eq_zero (Place.ord_div_eq_zero
      (ord_eq_zero_of_mem_riemannRochSpace_of_degree_lt hK hE hfE hdeg)
      (ord_eq_zero_of_mem_riemannRochSpace_of_degree_lt hK hE hhE hdeg)) ?_
    simp [hord, ht, hDQ hQ, WeilDivisor.coeff_ofPoint_of_ne hQP]

/-- A subgroup of families of units contains a family with finite support as soon as it contains
its components. -/
private theorem mem_of_forall_mulSingle_mem [DecidableEq (Place k K)]
    {H : Subgroup (∀ P : Place k K, P.ResidueFieldˣ)} {w : ∀ P : Place k K, P.ResidueFieldˣ}
    (hw : {P | w P ≠ 1}.Finite) (h : ∀ P, w P ≠ 1 → Pi.mulSingle P (w P) ∈ H) : w ∈ H :=
  Submonoid.pi_mem_of_mulSingle_mem_aux hw.toFinset w (by simp) (by simpa using h)

/-- **Reduction to the places of least degree in genus zero.** On a function field of genus zero,
every family of units of residue fields with finite support agrees with a family of tame symbols at
every place whose degree is not the index of the field. If `k` is algebraically closed in the field,
the index is one or two (`TauCeti.index_dvd_two_of_genus_eq_zero`). -/
theorem exists_mem_tameImage_eqOn_degree_ne_index (hK : IsFunctionField k K)
    (hg : genus k K = 0) {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : {P | w P ≠ 1}.Finite) :
    ∃ v ∈ tameImage k K, ∀ P, P.degree ≠ index k K → v P = w P := by
  classical
  -- an effective divisor whose degree is the index
  obtain ⟨D₀, hD₀⟩ := exists_degree_eq_index hK
  obtain ⟨D, hD, hDdeg⟩ : ∃ D : Divisor k K, 0 ≤ D ∧ degree D = index k K := by
    have hdim := degree_add_one_sub_genus_le_dim hK D₀
    obtain ⟨D, hD, hlin⟩ := (riemannRochSpace_ne_bot_iff hK).1
      ((one_le_dim_iff_riemannRochSpace_ne_bot hK D₀).1 (by rw [hg, hD₀] at hdim; omega))
    exact ⟨D, hD, (degree_eq_of_linearlyEquivalent hK hlin).symm.trans hD₀⟩
  let S : Subgroup (∀ P : Place k K, P.ResidueFieldˣ) :=
    Subgroup.pi {P | P.degree ≠ index k K} fun _ ↦ ⊥
  have hS {P : Place k K} (u : P.ResidueFieldˣ) : Pi.mulSingle P u ∈ tameImage k K ⊔ S := by
    induction hd : P.degree using Nat.strong_induction_on generalizing P with
    | _ d ih =>
      by_cases hP : P.degree = index k K
      · refine Subgroup.mem_sup_right ((Subgroup.mem_pi _).2 fun Q hQ ↦ ?_)
        rw [Subgroup.mem_bot, Pi.mulSingle_eq_of_ne]
        rintro rfl
        exact hQ hP
      · have hdvd := P.index_dvd_degree hK
        obtain ⟨v, hv, hvP, hvQ⟩ := exists_mem_tameImage_apply_eq hK hg hD hDdeg hdvd
          (lt_of_le_of_ne (Nat.le_of_dvd (P.one_le_degree_of_isFunctionField hK) hdvd)
            (Ne.symm hP)) u
        -- the quotient of the two families is supported at places of smaller degree
        let r : ∀ Q : Place k K, Q.ResidueFieldˣ := v⁻¹ * Pi.mulSingle P u
        have hrP : r P = 1 := by simp [r, hvP]
        have hr {Q : Place k K} (hQP : Q ≠ P) : r Q = (v Q)⁻¹ := by simp [r, hQP]
        have hrmem : r ∈ tameImage k K ⊔ S := by
          refine mem_of_forall_mulSingle_mem
            ((finite_mulSupport_of_mem_tameImage hK hv).subset fun Q hQ hQv ↦ hQ ?_)
            fun Q hQ ↦ ih Q.degree ?_ _ rfl
          · rcases eq_or_ne Q P with rfl | hQP
            exacts [hrP, by rw [hr hQP, hQv, inv_one]]
          · by_contra! hle
            rcases eq_or_ne Q P with rfl | hQP
            exacts [hQ hrP, hQ (by rw [hr hQP, hvQ Q hQP (hd ▸ hle), inv_one])]
        simpa [r] using mul_mem (Subgroup.mem_sup_left hv) hrmem
  obtain ⟨v, hv, s, hs, rfl⟩ := Subgroup.mem_sup.1
    (mem_of_forall_mulSingle_mem hw fun P _ ↦ hS (w P))
  refine ⟨v, hv, fun P hP ↦ ?_⟩
  rw [Pi.mul_apply, Subgroup.mem_bot.1 ((Subgroup.mem_pi _).1 hs P hP), mul_one]

/-- Let `H` be a group of families of units of the residue fields of a function field of genus zero
that contains all families concentrated at a single place whose degree is the index of the field.
Then modulo the tame image every family with finite support lies in `H`. -/
theorem exists_mem_tameImage_inv_mul_mem [DecidableEq (Place k K)] (hK : IsFunctionField k K)
    (hg : genus k K = 0) {H : Subgroup (∀ P : Place k K, P.ResidueFieldˣ)}
    (hH : ∀ P : Place k K, P.degree = index k K → ∀ u, Pi.mulSingle P u ∈ H)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} (hw : {P | w P ≠ 1}.Finite) :
    ∃ v ∈ tameImage k K, v⁻¹ * w ∈ H := by
  obtain ⟨v, hv, hvw⟩ := exists_mem_tameImage_eqOn_degree_ne_index hK hg hw
  refine ⟨v, hv, mem_of_forall_mulSingle_mem
    (((finite_mulSupport_of_mem_tameImage hK hv).union hw).subset fun P hP ↦ ?_)
    fun P hP ↦ hH P (by_contra fun h ↦ hP (by simp [hvw P h])) _⟩
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hP (by simp [h.1, h.2])

/-- The tame image contains the family with the constant `c` at one place, its inverse at another
place of the same degree, and one elsewhere: it is given by `{c, t}` for a function `t` whose
divisor is the difference of the two places. -/
theorem mulSingle_mul_mulSingle_inv_mem_tameImage [DecidableEq (Place k K)]
    (hK : IsFunctionField k K) (hg : genus k K = 0) {P Q : Place k K} (h : P.degree = Q.degree)
    (c : kˣ) :
    (Pi.mulSingle P (Units.map (algebraMap k P.ResidueField : k →* P.ResidueField) c) *
      (Pi.mulSingle Q (Units.map (algebraMap k Q.ResidueField : k →* Q.ResidueField) c))⁻¹ :
        ∀ R : Place k K, R.ResidueFieldˣ) ∈ tameImage k K := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simp
  obtain ⟨t, ht⟩ := (exists_principal_eq_iff_degree_eq_zero_of_genus_eq_zero hK hg
    (D := WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q)).2 (by simp [h])
  convert (Units.map (algebraMap k K : k →* K) c).tameValue_mem_tameImage (k := k) t using 1
  funext R
  rw [R.tameValue_map_algebraMap_left, ← coeff_principal hK, ht]
  rcases eq_or_ne R P with rfl | hRP
  · simp [hPQ, WeilDivisor.coeff_ofPoint_of_ne hPQ]
  rcases eq_or_ne R Q with rfl | hRQ
  · simp [hRP, WeilDivisor.coeff_ofPoint_of_ne hRP]
  · simp [hRP, hRQ, WeilDivisor.coeff_ofPoint_of_ne hRP, WeilDivisor.coeff_ofPoint_of_ne hRQ]

/-- **The tame image of a genus-zero function field of index one**: a family of units lies in the
tame image exactly when it has finite support and its norms multiply to one. The hypotheses
characterize the rational function fields. -/
theorem mem_tameImage_iff_of_index_eq_one (hK : IsFunctionField k K) (hg : genus k K = 0)
    (hind : index k K = 1)
    {w : ∀ P : Place k K, P.ResidueFieldˣ} :
    w ∈ tameImage k K ↔
      {P | w P ≠ 1}.Finite ∧ ∏ᶠ P, Algebra.normUnits k (w P) = 1 := by
  classical
  refine ⟨fun hw ↦ ⟨finite_mulSupport_of_mem_tameImage hK hw,
    finprod_normUnits_eq_one_of_mem_tameImage hK hw⟩, fun ⟨hw, hnorm⟩ ↦ ?_⟩
  obtain ⟨P₀, hP₀⟩ := exists_place_degree_eq_one_of_genus_eq_zero_of_divisor_degree_eq_one hK hg
    (index_eq_one_iff.1 hind)
  -- modulo the tame image, `w` is concentrated at the rational place `P₀`
  let H := tameImage k K ⊔ (MonoidHom.mulSingle (fun P : Place k K ↦ P.ResidueFieldˣ) P₀).range
  obtain ⟨v, hv, hr⟩ := exists_mem_tameImage_inv_mul_mem hK hg (H := H) (fun P hPdeg u ↦ by
    obtain ⟨c, rfl⟩ := Place.exists_eq_map_algebraMap_of_degree_eq_one (hPdeg.trans hind) u
    rw [← inv_mul_cancel_right (Pi.mulSingle P _) (Pi.mulSingle P₀
      (Units.map (algebraMap k P₀.ResidueField : k →* P₀.ResidueField) c))]
    exact mul_mem (Subgroup.mem_sup_left (mulSingle_mul_mulSingle_inv_mem_tameImage hK hg
      (hPdeg.trans (hind.trans hP₀.symm)) c))
      (Subgroup.mem_sup_right ⟨_, MonoidHom.mulSingle_apply ..⟩)) hw
  have hwH : w ∈ H := by simpa using mul_mem (Subgroup.mem_sup_left hv) hr
  obtain ⟨v', hv', _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hwH
  have hfin : {P | (MonoidHom.mulSingle (fun P : Place k K ↦ P.ResidueFieldˣ) P₀ u) P ≠ 1}.Finite :=
    (Set.finite_singleton P₀).subset fun P hP ↦ by
      by_contra h
      exact hP (by rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h])
  rw [Place.finprod_normUnits_mul (finite_mulSupport_of_mem_tameImage hK hv') hfin,
    finprod_normUnits_eq_one_of_mem_tameImage hK hv', one_mul, finprod_eq_single _ P₀ fun P hP ↦ by
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hP, map_one]] at hnorm
  -- the norm is injective on the residue field of a rational place
  obtain ⟨c, rfl⟩ := Place.exists_eq_map_algebraMap_of_degree_eq_one hP₀ u
  rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, Algebra.normUnits_unitsMap_algebraMap,
    ← P₀.degree_eq_finrank, hP₀, pow_one] at hnorm
  simpa [hnorm] using hv'

end TauCeti
