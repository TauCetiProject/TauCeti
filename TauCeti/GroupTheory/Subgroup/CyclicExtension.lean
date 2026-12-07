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
`K ⧸ N.subgroupOf K`. If moreover `x ∉ N` and `x ^ p ∈ N` for a prime `p`, then this quotient
has order `p`, so adjoining `x` multiplies `Nat.card N` by `p` (without assuming finiteness), and
in the additive case `K ⧸ N.addSubgroupOf K` is additively equivalent to `ZMod p` via an
equivalence sending the class of `x` to `1`.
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
theorem zpowers_mk_eq_top_of_eq_sup_zpowers {N K : Subgroup G} [(N.subgroupOf K).Normal]
    {x : G} (hgen : K = N ⊔ zpowers x) :
    zpowers (QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩ :
      K ⧸ N.subgroupOf K) = ⊤ := by
  let q := QuotientGroup.mk' (N.subgroupOf K)
  set y : K ⧸ N.subgroupOf K := q ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩
  have hK : K ≤ ((zpowers y).comap q).map K.subtype := by
    refine hgen.le.trans (sup_le (fun n hn ↦ ⟨⟨n, hgen ▸ mem_sup_left hn⟩, ?_, rfl⟩)
      (zpowers_le.mpr ⟨⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩, mem_zpowers y, rfl⟩))
    rw [SetLike.mem_coe, mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr (mem_subgroupOf.mpr hn)]
    exact one_mem _
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨⟨w', hw'⟩, hw'mem, rfl⟩ := hK hw
  exact hw'mem

/-- If `K = N ⊔ zpowers x` with `N` normal in `K`, `x ∉ N`, and `x ^ p ∈ N` for a prime `p`,
then the quotient `K ⧸ N.subgroupOf K` has cardinality `p`. -/
@[to_additive
  /-- If `K = N ⊔ zmultiples x` with `N` normal in `K`, `x ∉ N`, and `p • x ∈ N` for a prime `p`,
  then the quotient `K ⧸ N.addSubgroupOf K` has cardinality `p`. -/]
theorem natCard_quotient_subgroupOf_of_eq_sup_zpowers {p : ℕ} [Fact p.Prime]
    {N K : Subgroup G} [(N.subgroupOf K).Normal] {x : G}
    (hgen : K = N ⊔ zpowers x) (hx : x ∉ N) (hpx : x ^ p ∈ N) :
    Nat.card (K ⧸ N.subgroupOf K) = p := by
  set y : K ⧸ N.subgroupOf K := QuotientGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zpowers x)⟩
  have hy1 : y ≠ 1 := fun h ↦ hx (mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h))
  have hyp : y ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact mem_subgroupOf.mpr hpx
  rw [← Subgroup.card_top, ← zpowers_mk_eq_top_of_eq_sup_zpowers hgen, Nat.card_zpowers,
    orderOf_eq_prime hyp hy1]

/-- Adjoining to a subgroup `N` an element `x ∉ N` with `x ^ p ∈ N` for a prime `p` such that `N`
is normal in `N ⊔ zpowers x` multiplies its order by `p`. -/
@[to_additive
  /-- Adjoining to a subgroup `N` an element `x ∉ N` with `p • x ∈ N` for a prime `p` such that
  `N` is normal in `N ⊔ zmultiples x` multiplies its order by `p`. -/]
theorem natCard_sup_zpowers_of_pow_mem (N : Subgroup G) {p : ℕ} [Fact p.Prime] {x : G}
    [(N.subgroupOf (N ⊔ zpowers x)).Normal] (hx : x ∉ N) (hpx : x ^ p ∈ N) :
    Nat.card (N ⊔ zpowers x : Subgroup G) = p * Nat.card N := by
  rw [card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (N ⊔ zpowers x)),
    natCard_quotient_subgroupOf_of_eq_sup_zpowers rfl hx hpx,
    Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv]

end Subgroup

namespace AddSubgroup

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddGroup M]

/-- If `K = N ⊔ zmultiples x` with `N` normal in `K`, `x ∉ N`, and `p • x ∈ N` for a prime `p`,
then `K ⧸ N.addSubgroupOf K` is additively equivalent to `ZMod p`, sending the class of `x` to
`1`. -/
noncomputable def subquotientEquivZModOfEqSupZmultiples {N K : AddSubgroup M}
    [(N.addSubgroupOf K).Normal] {x : M}
    (hgen : K = N ⊔ zmultiples x) (hx : x ∉ N) (hpx : p • x ∈ N) :
    (K ⧸ N.addSubgroupOf K) ≃+ ZMod p :=
  (zmodAddEquivOfGenerator
    (fun z ↦ (zmultiples_mk_eq_top_of_eq_sup_zmultiples hgen).symm ▸ mem_top z)
    (natCard_quotient_addSubgroupOf_of_eq_sup_zmultiples hgen hx hpx)).symm

/-- `AddSubgroup.subquotientEquivZModOfEqSupZmultiples` sends the class of `x` to `1`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZmultiples_apply_mk {N K : AddSubgroup M}
    [(N.addSubgroupOf K).Normal] {x : M}
    (hgen : K = N ⊔ zmultiples x) (hx : x ∉ N) (hpx : p • x ∈ N) :
    subquotientEquivZModOfEqSupZmultiples hgen hx hpx
      (QuotientAddGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zmultiples x)⟩) = 1 := by
  simp [subquotientEquivZModOfEqSupZmultiples]

/-- The inverse of `AddSubgroup.subquotientEquivZModOfEqSupZmultiples` sends `(k : ZMod p)` to
`k` times the class of `x`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZmultiples_symm_apply_intCast {N K : AddSubgroup M}
    [(N.addSubgroupOf K).Normal] {x : M}
    (hgen : K = N ⊔ zmultiples x) (hx : x ∉ N) (hpx : p • x ∈ N) (k : ℤ) :
    (subquotientEquivZModOfEqSupZmultiples hgen hx hpx).symm k =
      k • QuotientAddGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zmultiples x)⟩ := by
  simp [subquotientEquivZModOfEqSupZmultiples]

/-- The inverse of `AddSubgroup.subquotientEquivZModOfEqSupZmultiples` sends `1` to the class of
`x`. -/
@[simp]
theorem subquotientEquivZModOfEqSupZmultiples_symm_apply_one {N K : AddSubgroup M}
    [(N.addSubgroupOf K).Normal] {x : M}
    (hgen : K = N ⊔ zmultiples x) (hx : x ∉ N) (hpx : p • x ∈ N) :
    (subquotientEquivZModOfEqSupZmultiples hgen hx hpx).symm 1 =
      QuotientAddGroup.mk ⟨x, hgen ▸ mem_sup_right (mem_zmultiples x)⟩ := by
  simp [subquotientEquivZModOfEqSupZmultiples]

end AddSubgroup
