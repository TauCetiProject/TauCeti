/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic extensions of subgroups

If `x` normalizes a subgroup `H` and `x^m ∈ H` for `m > 0`, every element of
`H ⊔ zpowers x` is `h * x^k` with `h ∈ H` and `0 ≤ k < m`.
Thus adjoining `x` to a finite subgroup multiplies its order by at most `m`.
Neither the ambient group nor `x` is assumed finite, and the representatives need not
be distinct. This is the individual extension step in power-conjugate order bounds.

When `K = N ⊔ zpowers x` with `N` normal in `K`, the class of `x` generates the quotient
`K ⧸ N.subgroupOf K`, whose cardinality equals the order of that class (giving a `Nat.card`
product formula for `N ⊔ zpowers x` and an equivalence with `Multiplicative (ZMod n)`, or `ZMod n`
additively, sending the class of `x` to the canonical generator `1`). Specializing to `x ∉ N` and
`x ^ p ∈ N` for a prime `p` gives quotient cardinality `p` and
`Nat.card (N ⊔ zpowers x : Subgroup G) = p * Nat.card N`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- Membership after adjoining a normalizing element is characterized by bounded expressions
`h * x^k`, provided its positive `m`-th power belongs to `H`. -/
theorem mem_sup_zpowers_iff_exists_mul_pow (H : Subgroup G) {x : G} {m : ℕ}
    (hm : 0 < m) (hx : x ∈ normalizer H) (hpow : x ^ m ∈ H) {g : G} :
    g ∈ H ⊔ zpowers x ↔ ∃ h : H, ∃ k : Fin m, (h : G) * x ^ (k : ℕ) = g := by
  constructor
  · intro hg
    obtain ⟨h, hh, _, ⟨z, rfl⟩, rfl⟩ :=
      (mem_sup_of_right_le_normalizer_left (zpowers_le.mpr hx)).mp hg
    have hr0 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hrlt : z % (m : ℤ) < m := Int.emod_lt_of_pos _ (by omega)
    let k : Fin m := ⟨(z % (m : ℤ)).toNat, by omega⟩
    refine ⟨⟨h * (x ^ m) ^ (z / (m : ℤ)), H.mul_mem hh (H.zpow_mem hpow _)⟩, k, ?_⟩
    have hk : (k : ℤ) = z % (m : ℤ) := by simp [k, Int.toNat_of_nonneg hr0]
    simp only [mul_assoc]
    congr 1
    rw [← zpow_natCast x m, ← zpow_mul, ← zpow_natCast x (k : ℕ), ← zpow_add]
    congr 1
    rw [hk]
    exact Int.mul_ediv_add_emod z (m : ℤ)
  · rintro ⟨h, k, rfl⟩
    exact mul_mem (mem_sup_left h.property) (mem_sup_right (pow_mem (mem_zpowers x) _))

-- One finite surjection supplies both public conclusions below.
private theorem cyclic_extension_bound (H : Subgroup G) [Finite H] {x : G} {m : ℕ}
    (hm : 0 < m) (hx : x ∈ normalizer H) (hpow : x ^ m ∈ H) :
    Finite (H ⊔ zpowers x : Subgroup G) ∧
      Nat.card (H ⊔ zpowers x : Subgroup G) ≤ Nat.card H * m := by
  let f : H × Fin m → (H ⊔ zpowers x : Subgroup G) := fun p ↦
    ⟨(p.1 : G) * x ^ (p.2 : ℕ),
      (H.mem_sup_zpowers_iff_exists_mul_pow hm hx hpow).mpr ⟨p.1, p.2, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨h, k, hk⟩ := (H.mem_sup_zpowers_iff_exists_mul_pow hm hx hpow).mp g.property
    exact ⟨(h, k), Subtype.ext hk⟩
  have := Finite.of_surjective f hf
  exact ⟨this, by simpa only [Nat.card_prod, Nat.card_fin] using
    Nat.card_le_card_of_surjective f hf⟩

/-- Adjoining a normalizing element with a positive power in a finite subgroup is finite. -/
theorem finite_sup_zpowers (H : Subgroup G) [Finite H] {x : G} {m : ℕ}
    (hm : 0 < m) (hx : x ∈ normalizer H) (hpow : x ^ m ∈ H) :
    Finite (H ⊔ zpowers x : Subgroup G) :=
  (cyclic_extension_bound H hm hx hpow).1

/-- Adjoining a normalizing element with a certified `m`-th power in a finite subgroup `H`
gives a subgroup of order at most `|H| * m`. The power bound need not be exact. -/
theorem card_sup_zpowers_le (H : Subgroup G) [Finite H] {x : G} {m : ℕ}
    (hm : 0 < m) (hx : x ∈ normalizer H) (hpow : x ^ m ∈ H) :
    Nat.card (H ⊔ zpowers x : Subgroup G) ≤ Nat.card H * m :=
  (cyclic_extension_bound H hm hx hpow).2

/-- If `K = N ⊔ zpowers x` with `N` normal in `K`, then the class of `x` generates the quotient
`K ⧸ N.subgroupOf K`. -/
@[to_additive
  /-- If `K = N ⊔ zmultiples x` with `N` normal in `K`, then the class of `x` generates the
  quotient `K ⧸ N.addSubgroupOf K`. -/]
theorem zpowers_mk_eq_top_of_eq_sup_zpowers (K : Subgroup G) {N : Subgroup G}
    [(N.subgroupOf K).Normal] {x : G} (hgen : K = N ⊔ zpowers x) :
    zpowers (QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩ :
      K ⧸ N.subgroupOf K) = ⊤ := by
  have htop : N.subgroupOf K ⊔ (zpowers x).subgroupOf K = ⊤ := by
    subst hgen
    exact codisjoint_iff.mp (codisjoint_subgroupOf_sup N (zpowers x))
  have hz : (zpowers x).subgroupOf K = zpowers ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩ := by
    apply map_subtype_inj.mp
    rw [map_subgroupOf_eq_of_le (hgen ▸ le_sup_right), MonoidHom.map_zpowers, coe_subtype]
  have hmap := congrArg (map (QuotientGroup.mk' (N.subgroupOf K))) (hz ▸ htop)
  rw [map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers,
    QuotientGroup.mk'_apply, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at hmap
  exact hmap

/-- If `K = N ⊔ zpowers x` with `N` normal in `K`, then `Nat.card (K ⧸ N.subgroupOf K)` equals the
order of the class of `x` in `K ⧸ N.subgroupOf K` (both `0` when the quotient is infinite). -/
@[to_additive
  /-- If `K = N ⊔ zmultiples x` with `N` normal in `K`, then `Nat.card (K ⧸ N.addSubgroupOf K)`
  equals the additive order of the class of `x` in `K ⧸ N.addSubgroupOf K` (both `0` when the
  quotient is infinite). -/]
theorem natCard_quotient_subgroupOf_eq_orderOf_of_eq_sup_zpowers (K : Subgroup G)
    {N : Subgroup G} [(N.subgroupOf K).Normal] {x : G} (hgen : K = N ⊔ zpowers x) :
    Nat.card (K ⧸ N.subgroupOf K) =
      orderOf (QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩ :
        K ⧸ N.subgroupOf K) :=
  (orderOf_eq_card_of_zpowers_eq_top (K.zpowers_mk_eq_top_of_eq_sup_zpowers hgen)).symm

/-- If `N` is normal in `N ⊔ zpowers x`, then `Nat.card (N ⊔ zpowers x : Subgroup G)` equals the
order of the class of `x` in `(N ⊔ zpowers x) ⧸ N` times `Nat.card N`. When `N` is finite and the
class of `x` has finite order this expresses the subgroup order ratio; otherwise both sides are
`0`. -/
@[to_additive natCard_sup_zmultiples_eq_addOrderOf_mul
  /-- If `N` is normal in `N ⊔ zmultiples x`, then `Nat.card (N ⊔ zmultiples x : AddSubgroup G)`
  equals the additive order of the class of `x` in `(N ⊔ zmultiples x) ⧸ N` times `Nat.card N`.
  When `N` is finite and the class of `x` has finite order this expresses the subgroup order ratio;
  otherwise both sides are `0`. -/]
theorem natCard_sup_zpowers_eq_orderOf_mul (N : Subgroup G) {x : G}
    [(N.subgroupOf (N ⊔ zpowers x)).Normal] :
    Nat.card (N ⊔ zpowers x : Subgroup G) =
      orderOf (QuotientGroup.mk ⟨x, mem_sup_right (mem_zpowers x)⟩ :
        (N ⊔ zpowers x : Subgroup G) ⧸ N.subgroupOf (N ⊔ zpowers x)) * Nat.card N := by
  rw [← N.relIndex_mul_card (N ⊔ zpowers x), inf_eq_left.mpr le_sup_left, relIndex, index_eq_card,
    (N ⊔ zpowers x).natCard_quotient_subgroupOf_eq_orderOf_of_eq_sup_zpowers rfl]

/-- If `K = N ⊔ zpowers x` with `N` normal in `K`, `x ∉ N`, and `x ^ p ∈ N` for a prime `p`,
then the quotient `K ⧸ N.subgroupOf K` has cardinality `p`. -/
@[to_additive
  /-- If `K = N ⊔ zmultiples x` with `N` normal in `K`, `x ∉ N`, and `p • x ∈ N` for a prime `p`,
  then the quotient `K ⧸ N.addSubgroupOf K` has cardinality `p`. -/]
theorem natCard_quotient_subgroupOf_of_eq_sup_zpowers (K : Subgroup G) {p : ℕ} [Fact p.Prime]
    {N : Subgroup G} [(N.subgroupOf K).Normal] {x : G}
    (hgen : K = N ⊔ zpowers x) (hx : x ∉ N) (hpx : x ^ p ∈ N) :
    Nat.card (K ⧸ N.subgroupOf K) = p := by
  set y : K ⧸ N.subgroupOf K := QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩
  have hy1 : y ≠ 1 := fun h ↦ hx (mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h))
  have hyp : y ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf, Subgroup.coe_pow]
    exact hpx
  exact (K.natCard_quotient_subgroupOf_eq_orderOf_of_eq_sup_zpowers hgen).trans
    (orderOf_eq_prime hyp hy1)

/-- If `N` is normal in `N ⊔ zpowers x`, `x ∉ N`, and `x ^ p ∈ N` for a prime `p`, then
`Nat.card (N ⊔ zpowers x : Subgroup G) = p * Nat.card N`. When `N` is finite this expresses an
order ratio of `p`; when `N` is infinite both sides are `0`. -/
@[to_additive
  /-- If `N` is normal in `N ⊔ zmultiples x`, `x ∉ N`, and `p • x ∈ N` for a prime `p`, then
  `Nat.card (N ⊔ zmultiples x : AddSubgroup G) = p * Nat.card N`. When `N` is finite this expresses
  an order ratio of `p`; when `N` is infinite both sides are `0`. -/]
theorem natCard_sup_zpowers_of_pow_mem (N : Subgroup G) {p : ℕ} [Fact p.Prime] {x : G}
    [(N.subgroupOf (N ⊔ zpowers x)).Normal] (hx : x ∉ N) (hpx : x ^ p ∈ N) :
    Nat.card (N ⊔ zpowers x : Subgroup G) = p * Nat.card N := by
  rw [← N.relIndex_mul_card (N ⊔ zpowers x), inf_eq_left.mpr le_sup_left, relIndex, index_eq_card,
    (N ⊔ zpowers x).natCard_quotient_subgroupOf_of_eq_sup_zpowers rfl hx hpx]

/-- If `K = N ⊔ zpowers x` with `N` normal in `K` and `Nat.card (K ⧸ N.subgroupOf K) = n`, then
`K ⧸ N.subgroupOf K` is multiplicatively equivalent to `Multiplicative (ZMod n)`, sending the class
of `x` to `Multiplicative.ofAdd 1`. This is the inverse of Mathlib's `zmodMulEquivOfGenerator`
specialized to the class of `x`. -/
noncomputable def subquotientEquivZModOfEqSupZPowers (K : Subgroup G) {N : Subgroup G}
    [(N.subgroupOf K).Normal] {x : G} {n : ℕ}
    (hgen : K = N ⊔ zpowers x) (hn : Nat.card (K ⧸ N.subgroupOf K) = n) :
    (K ⧸ N.subgroupOf K) ≃* Multiplicative (ZMod n) :=
  (zmodMulEquivOfGenerator
    (fun z ↦ (K.zpowers_mk_eq_top_of_eq_sup_zpowers hgen).symm ▸ mem_top z) hn).symm

/-- `Subgroup.subquotientEquivZModOfEqSupZPowers` sends the class of `x` to
`Multiplicative.ofAdd 1`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZPowers_apply_mk (K : Subgroup G) {N : Subgroup G}
    [(N.subgroupOf K).Normal] {x : G} {n : ℕ}
    (hgen : K = N ⊔ zpowers x) (hn : Nat.card (K ⧸ N.subgroupOf K) = n) :
    K.subquotientEquivZModOfEqSupZPowers hgen hn
      (QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩) = Multiplicative.ofAdd 1 := by
  simp [subquotientEquivZModOfEqSupZPowers]

/-- The inverse of `Subgroup.subquotientEquivZModOfEqSupZPowers` sends
`Multiplicative.ofAdd (k : ZMod n)` to the `k`-th power of the class of `x`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZPowers_symm_apply_ofAdd_intCast (K : Subgroup G)
    {N : Subgroup G} [(N.subgroupOf K).Normal] {x : G} {n : ℕ}
    (hgen : K = N ⊔ zpowers x) (hn : Nat.card (K ⧸ N.subgroupOf K) = n) (k : ℤ) :
    (K.subquotientEquivZModOfEqSupZPowers hgen hn).symm (Multiplicative.ofAdd (k : ZMod n)) =
      (QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩ : K ⧸ N.subgroupOf K) ^ k := by
  simp [subquotientEquivZModOfEqSupZPowers]

/-- The inverse of `Subgroup.subquotientEquivZModOfEqSupZPowers` sends `Multiplicative.ofAdd 1` to
the class of `x`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZPowers_symm_apply_ofAdd_one (K : Subgroup G)
    {N : Subgroup G} [(N.subgroupOf K).Normal] {x : G} {n : ℕ}
    (hgen : K = N ⊔ zpowers x) (hn : Nat.card (K ⧸ N.subgroupOf K) = n) :
    (K.subquotientEquivZModOfEqSupZPowers hgen hn).symm (Multiplicative.ofAdd 1) =
      QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩ := by
  simp [subquotientEquivZModOfEqSupZPowers]

/-- A multiplicative equivalence from `K ⧸ N.subgroupOf K` to `Multiplicative (ZMod n)` sending the
class of `x` to `Multiplicative.ofAdd 1` equals `K.subquotientEquivZModOfEqSupZPowers hgen hn`. -/
theorem eq_subquotientEquivZModOfEqSupZPowers_of_apply_mk (K : Subgroup G) {N : Subgroup G}
    [(N.subgroupOf K).Normal] {x : G} {n : ℕ}
    (hgen : K = N ⊔ zpowers x) (hn : Nat.card (K ⧸ N.subgroupOf K) = n)
    (e : (K ⧸ N.subgroupOf K) ≃* Multiplicative (ZMod n))
    (he : e (QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩) =
      Multiplicative.ofAdd 1) :
    e = K.subquotientEquivZModOfEqSupZPowers hgen hn := by
  refine MulEquiv.ext fun z ↦ ?_
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp
    ((K.zpowers_mk_eq_top_of_eq_sup_zpowers hgen).symm ▸ mem_top z)
  rw [← hk, map_zpow, map_zpow, he, subquotientEquivZModOfEqSupZPowers_apply_mk]

end Subgroup

namespace AddSubgroup

variable {M : Type*} [AddGroup M]

/-- If `K = N ⊔ zmultiples x` with `N` normal in `K` and `Nat.card (K ⧸ N.addSubgroupOf K) = n`,
then `K ⧸ N.addSubgroupOf K` is additively equivalent to `ZMod n`, sending the class of `x` to `1`.
This is the inverse of Mathlib's `zmodAddEquivOfGenerator` specialized to the class of `x`. -/
noncomputable def subquotientEquivZModOfEqSupZMultiples (K : AddSubgroup M) {N : AddSubgroup M}
    [(N.addSubgroupOf K).Normal] {x : M} {n : ℕ}
    (hgen : K = N ⊔ zmultiples x) (hn : Nat.card (K ⧸ N.addSubgroupOf K) = n) :
    (K ⧸ N.addSubgroupOf K) ≃+ ZMod n :=
  (zmodAddEquivOfGenerator
    (fun z ↦ (K.zmultiples_mk_eq_top_of_eq_sup_zmultiples hgen).symm ▸ mem_top z) hn).symm

/-- `AddSubgroup.subquotientEquivZModOfEqSupZMultiples` sends the class of `x` to `1`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZMultiples_apply_mk (K : AddSubgroup M) {N : AddSubgroup M}
    [(N.addSubgroupOf K).Normal] {x : M} {n : ℕ}
    (hgen : K = N ⊔ zmultiples x) (hn : Nat.card (K ⧸ N.addSubgroupOf K) = n) :
    K.subquotientEquivZModOfEqSupZMultiples hgen hn
      (QuotientAddGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zmultiples x)⟩) = 1 := by
  simp [subquotientEquivZModOfEqSupZMultiples]

/-- The inverse of `AddSubgroup.subquotientEquivZModOfEqSupZMultiples` sends `(k : ZMod n)` to
`k` times the class of `x`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZMultiples_symm_apply_intCast (K : AddSubgroup M)
    {N : AddSubgroup M} [(N.addSubgroupOf K).Normal] {x : M} {n : ℕ}
    (hgen : K = N ⊔ zmultiples x) (hn : Nat.card (K ⧸ N.addSubgroupOf K) = n) (k : ℤ) :
    (K.subquotientEquivZModOfEqSupZMultiples hgen hn).symm k =
      k • QuotientAddGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zmultiples x)⟩ := by
  simp [subquotientEquivZModOfEqSupZMultiples]

/-- The inverse of `AddSubgroup.subquotientEquivZModOfEqSupZMultiples` sends `1` to the class of
`x`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZMultiples_symm_apply_one (K : AddSubgroup M)
    {N : AddSubgroup M} [(N.addSubgroupOf K).Normal] {x : M} {n : ℕ}
    (hgen : K = N ⊔ zmultiples x) (hn : Nat.card (K ⧸ N.addSubgroupOf K) = n) :
    (K.subquotientEquivZModOfEqSupZMultiples hgen hn).symm 1 =
      QuotientAddGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zmultiples x)⟩ := by
  simp [subquotientEquivZModOfEqSupZMultiples]

/-- An additive equivalence from `K ⧸ N.addSubgroupOf K` to `ZMod n` sending the class of `x` to
`1` equals `K.subquotientEquivZModOfEqSupZMultiples hgen hn`. -/
theorem eq_subquotientEquivZModOfEqSupZMultiples_of_apply_mk (K : AddSubgroup M)
    {N : AddSubgroup M} [(N.addSubgroupOf K).Normal] {x : M} {n : ℕ}
    (hgen : K = N ⊔ zmultiples x) (hn : Nat.card (K ⧸ N.addSubgroupOf K) = n)
    (e : (K ⧸ N.addSubgroupOf K) ≃+ ZMod n)
    (he : e (QuotientAddGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zmultiples x)⟩) = 1) :
    e = K.subquotientEquivZModOfEqSupZMultiples hgen hn := by
  refine AddEquiv.ext fun z ↦ ?_
  obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp
    ((K.zmultiples_mk_eq_top_of_eq_sup_zmultiples hgen).symm ▸ mem_top z)
  rw [← hk, map_zsmul, map_zsmul, he, subquotientEquivZModOfEqSupZMultiples_apply_mk]

end AddSubgroup
