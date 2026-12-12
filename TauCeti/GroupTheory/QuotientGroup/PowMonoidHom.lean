/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Power classes of a commutative group under equivalences

The group of `n`-th power classes of a commutative group `G` is the quotient
`G ⧸ (powMonoidHom n).range`, the spelling `Mathlib.RingTheory.DedekindDomain.SelmerGroup` uses.
This file transports that quotient along a multiplicative equivalence of arbitrary commutative
groups, not only groups of units. For units of commutative monoids, Mathlib's `Units.ModPow`
(`Mathlib.GroupTheory.QuotientGroup.UnitsModPow`) provides the same quotient together with
`Units.ModPow.congr` and the product decomposition `Units.ModPow.piEquiv`.

## Main definitions

* `QuotientGroup.congrRangePowMonoidHom`: an equivalence `G ≃* H` induces
  `G ⧸ (powMonoidHom n).range ≃* H ⧸ (powMonoidHom n).range`.

## Main results

* `QuotientGroup.congrRangePowMonoidHom_refl`, `QuotientGroup.congrRangePowMonoidHom_trans`: the
  induced equivalence of power classes sends the identity to the identity and composites to
  composites.
* `QuotientGroup.pow_eq_one_quotient_range_powMonoidHom`: every `n`-th power class is killed by
  `n`.
* `QuotientGroup.finite_ker_powMonoidHom_quotient_zpowers` and
  `QuotientGroup.finite_preimage_powMonoidHom_quotient_zpowers`: when `{u : G | u ^ n = 1}` is
  finite and `n ≠ 0`, every fibre of `x ↦ x ^ n` on `G ⧸ Subgroup.zpowers q` is finite.

## Provenance

`QuotientGroup.congrRangePowMonoidHom` is adapted, with the author's proof, from Michael Stoll's
`EllipticCurves` project (`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, commit
`66889eada51a`), `EllipticCurves/Mathlib/Basic.lean`, section `modPow`, where it is stated for
the source's `Units.modPow` abbreviation.
`QuotientGroup.pow_eq_one_quotient_range_powMonoidHom`,
`QuotientGroup.congrRangePowMonoidHom_refl` and `QuotientGroup.congrRangePowMonoidHom_trans` are
not from the source.
-/

public section

namespace QuotientGroup

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- A multiplicative equivalence of commutative groups induces one on the quotients by the
subgroups of `n`-th powers. -/
def congrRangePowMonoidHom (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e (e.map_range_powMonoidHom n)

@[simp]
lemma congrRangePowMonoidHom_mk (e : G ≃* H) (n : ℕ) (g : G) :
    congrRangePowMonoidHom e n (QuotientGroup.mk g) = QuotientGroup.mk (e g) :=
  (rfl)

/-- The inverse of `congrRangePowMonoidHom e n` is induced by the inverse of `e`. -/
@[simp]
lemma congrRangePowMonoidHom_symm (e : G ≃* H) (n : ℕ) :
    (congrRangePowMonoidHom e n).symm = congrRangePowMonoidHom e.symm n := by
  rw [congrRangePowMonoidHom, QuotientGroup.congr_symm, congrRangePowMonoidHom]

/-- The identity equivalence induces the identity on power classes. -/
@[simp]
lemma congrRangePowMonoidHom_refl (n : ℕ) :
    congrRangePowMonoidHom (MulEquiv.refl G) n = MulEquiv.refl _ :=
  MulEquiv.ext fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => rw [congrRangePowMonoidHom_mk, MulEquiv.refl_apply, MulEquiv.refl_apply]

/-- The equivalence of power classes induced by a composite is the composite of the induced
equivalences. -/
lemma congrRangePowMonoidHom_trans {I : Type*} [CommGroup I] (e : G ≃* H) (e' : H ≃* I) (n : ℕ) :
    congrRangePowMonoidHom (e.trans e') n =
      (congrRangePowMonoidHom e n).trans (congrRangePowMonoidHom e' n) :=
  MulEquiv.ext fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => rw [MulEquiv.trans_apply, congrRangePowMonoidHom_mk, congrRangePowMonoidHom_mk,
        congrRangePowMonoidHom_mk, MulEquiv.trans_apply]

/-- Every class modulo the subgroup of `n`-th powers is killed by `n`. -/
@[simp]
theorem pow_eq_one_quotient_range_powMonoidHom (n : ℕ)
    (x : G ⧸ (powMonoidHom n : G →* G).range) :
    x ^ n = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨g, rfl⟩

private theorem finite_fiber_pow_eq {H : Type*} [CommGroup H] {n : ℕ}
    (hfin : {u : H | u ^ n = 1}.Finite) (w : H) : {v : H | v ^ n = w}.Finite := by
  by_cases hne : ({v : H | v ^ n = w} : Set H).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    rw [Set.mem_ofPred_eq] at hv₀
    have : Finite (powMonoidHom (α := H) n).ker := hfin.to_subtype
    rw [show {v : H | v ^ n = w} = (powMonoidHom (α := H) n) ⁻¹' {powMonoidHom (α := H) n v₀} by
      ext v; simp [hv₀]]
    exact Set.finite_coe_iff.mp <|
      Finite.of_equiv _ ((powMonoidHom (α := H) n).fiberEquivKer v₀).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- If `{u : G | u ^ n = 1}` is finite and `n ≠ 0`, then `{x : G ⧸ Subgroup.zpowers q | x ^ n = 1}`
is finite. -/
theorem finite_ker_powMonoidHom_quotient_zpowers (q : G) {n : ℕ} (hn : n ≠ 0)
    (hfin : {u : G | u ^ n = 1}.Finite) :
    {x : G ⧸ Subgroup.zpowers q | x ^ n = 1}.Finite := by
  have hunion : (⋃ r ∈ Finset.range n, {v : G | v ^ n = q ^ r}).Finite :=
    (Finset.finite_toSet _).biUnion fun r _ ↦ finite_fiber_pow_eq hfin (q ^ r)
  refine (hunion.image (QuotientGroup.mk (s := Subgroup.zpowers q))).subset ?_
  intro x hx
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Set.mem_ofPred_eq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn)
  let k : ℤ := m / n
  let r : ℕ := (m % n).toNat
  have hr_lt : r < n := by
    have := Int.emod_lt_of_pos m hn_pos
    have hnonneg : 0 ≤ m % n := Int.emod_nonneg m hn_pos.ne'
    omega
  have hm_eq : m + -k * (n : ℤ) = r := by
    have hdiv := Int.mul_ediv_add_emod m n
    have hnonneg : 0 ≤ m % n := Int.emod_nonneg m hn_pos.ne'
    dsimp [k, r]
    rw [Int.toNat_of_nonneg hnonneg, Int.neg_mul, Int.mul_comm (m / ↑n) ↑n]
    conv_lhs => lhs; rw [← hdiv]
    rw [Int.add_right_comm, add_neg_cancel, Int.zero_add]
  refine ⟨u * q ^ (-k), Set.mem_biUnion (Finset.mem_range.mpr hr_lt) ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, mul_pow, ← hm, ← zpow_natCast (q ^ (-k)) n, ← zpow_mul,
      ← zpow_add, hm_eq, zpow_natCast]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
      (QuotientGroup.eq_one_iff (x := q)).mpr (Subgroup.mem_zpowers q), one_zpow, mul_one]

/-- If `{u : G | u ^ n = 1}` is finite and `n ≠ 0`, then every fibre of `x ↦ x ^ n` on
`G ⧸ Subgroup.zpowers q` is finite. -/
theorem finite_preimage_powMonoidHom_quotient_zpowers (q : G) {n : ℕ} (hn : n ≠ 0)
    (hfin : {u : G | u ^ n = 1}.Finite) (w : G ⧸ Subgroup.zpowers q) :
    {x : G ⧸ Subgroup.zpowers q | x ^ n = w}.Finite :=
  finite_fiber_pow_eq (finite_ker_powMonoidHom_quotient_zpowers q hn hfin) w

end QuotientGroup

end
