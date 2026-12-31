/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.OrderOfElement
import TauCeti.GroupTheory.QuotientGroup.Subquotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Cyclic extensions of subgroups

If `x` normalizes a subgroup `H` and `x^m ∈ H` for `m > 0`, every element of
`H ⊔ zpowers x` is `h * x^k` with `h ∈ H` and `0 ≤ k < m`.
Thus adjoining `x` to a finite subgroup multiplies its order by at most `m`.
Neither the ambient group nor `x` is assumed finite, and the representatives need not
be distinct. This is the individual extension step in power-conjugate order bounds.

For `m = 2` the description is a union of two cosets: if `x` normalizes `H` and `x ^ 2 ∈ H`, then
`g ∈ H ⊔ zpowers x` exactly when `g ∈ H` or `x * g ∈ H`, and a subgroup `K` that contains `H` but
not `x` then meets `H ⊔ zpowers x` in `H`. For every subgroup `K` containing `H` and every `x`
normalizing `H`, with no condition on the powers of `x`, the intersection `K ∩ (H ⊔ zpowers x)`
is normal in `H ⊔ zpowers x`. This is the shape of the monomial subgroup `N = T ∪ n T` of a group
with a Tits system of rank one, where `K` is the Borel subgroup.

When `K = N ⊔ zpowers x` with `N` normal in `K`, the class of `x` generates the quotient
`K ⧸ N.subgroupOf K`, whose cardinality `n := Nat.card (K ⧸ N.subgroupOf K)` (`n = 0` when the
quotient is infinite) equals the order of that class. Consequently `Nat.card (N ⊔ zpowers x)`
equals the order of the class of `x` times `Nat.card N`, and Mathlib's `zmodMulEquivOfGenerator`
(respectively `zmodAddEquivOfGenerator`) identifies `K ⧸ N.subgroupOf K` with
`Multiplicative (ZMod n)` sending the class of `x` to `Multiplicative.ofAdd 1` (respectively with
`ZMod n` sending the class of `x` to `1`). Specializing to `x ∉ N` and `x ^ p ∈ N` for a prime `p`
gives quotient cardinality `p` and `Nat.card (N ⊔ zpowers x : Subgroup G) = p * Nat.card N`.
Conversely, a subgroup `K ≥ N` in which `N` is normal with `K ⧸ N.subgroupOf K` cyclic has the form
`N ⊔ zpowers x`. Extensions of this form are preserved by pulling back along a homomorphism.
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

/-- **Adjoining a normalizing element whose square belongs to `H` adds one coset**: an element
lies in `H ⊔ zpowers x` exactly when it or its product with `x` lies in `H`. -/
theorem mem_sup_zpowers_iff_of_sq_mem (H : Subgroup G) {x : G} (hx : x ∈ normalizer H)
    (hsq : x ^ 2 ∈ H) {g : G} : g ∈ H ⊔ zpowers x ↔ g ∈ H ∨ x * g ∈ H := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨h, k, rfl⟩ := (H.mem_sup_zpowers_iff_exists_mul_pow two_pos hx hsq).mp hg
    fin_cases k
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      have hconj : x * h * x⁻¹ * x ^ 2 ∈ H :=
        mul_mem ((mem_normalizer_iff.mp hx h).mp h.property) hsq
      simpa [sq, mul_assoc] using hconj
  · rintro (hg | hg)
    · exact mem_sup_left hg
    · rw [← inv_mul_cancel_left x g]
      exact mul_mem (mem_sup_right (inv_mem (mem_zpowers x))) (mem_sup_left hg)

/-- If `x` normalizes `H` and `x ^ 2 ∈ H`, a subgroup `K` that contains `H` but not `x` meets
`H ⊔ zpowers x` in `H`. -/
theorem inf_sup_zpowers_eq_of_sq_mem {H K : Subgroup G} {x : G} (hHK : H ≤ K) (hxK : x ∉ K)
    (hx : x ∈ normalizer H) (hsq : x ^ 2 ∈ H) : K ⊓ (H ⊔ zpowers x) = H := by
  refine le_antisymm (fun g ⟨hgK, hg⟩ ↦ ?_) (le_inf hHK le_sup_left)
  exact ((H.mem_sup_zpowers_iff_of_sq_mem hx hsq).mp hg).resolve_right fun h ↦
    hxK ((K.mul_mem_cancel_right hgK).mp (hHK h))

/-- If `x` normalizes `H` and the subgroup `K` contains `H`, then the intersection of `K` with
`H ⊔ zpowers x` is normal in `H ⊔ zpowers x`. Neither `x ∉ K` nor a power of `x` in `H` is
needed: an element `h * x ^ k` with `h ∈ H` lies in `K` exactly when `x ^ k` does, and
conjugation by `x` fixes `x ^ k`. -/
theorem normal_subgroupOf_sup_zpowers_of_le_of_mem_normalizer {H K : Subgroup G} {x : G}
    (hHK : H ≤ K) (hx : x ∈ normalizer H) : (K.subgroupOf (H ⊔ zpowers x)).Normal := by
  rw [normal_subgroupOf_iff_le_normalizer_inf]
  refine sup_le ((le_inf hHK le_sup_left).trans le_normalizer) (zpowers_le.mpr ?_)
  have hxmem : x ∈ H ⊔ zpowers x := mem_sup_right (mem_zpowers x)
  refine mem_normalizer_iff.mpr fun g ↦ ?_
  rw [mem_inf, mem_inf, mul_mem_cancel_right (inv_mem hxmem), mul_mem_cancel_left hxmem]
  refine and_congr_left fun hg ↦ ?_
  obtain ⟨h, hh, y, hy, rfl⟩ := (mem_sup_of_right_le_normalizer_left (zpowers_le.mpr hx)).mp hg
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
  have hconj : x * (h * x ^ k) * x⁻¹ = x * h * x⁻¹ * x ^ k := by
    simp only [mul_assoc, ((Commute.refl x).inv_right.zpow_left k).eq]
  rw [hconj, K.mul_mem_cancel_left (hHK hh),
    K.mul_mem_cancel_left (hHK ((mem_normalizer_iff.mp hx h).mp hh))]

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
  rw [zpowers_eq_closure, ← Set.image_singleton]
  refine closure_image_mk_eq_top_of_eq_sup_closure K ?_
  rw [Set.image_singleton, ← zpowers_eq_closure]
  exact hgen

/-- If `K = N ⊔ zpowers x` with `N` normal in `G`, then the image of `K` in `G ⧸ N` is generated by
the class of `x`. -/
@[to_additive
  /-- If `K = N ⊔ zmultiples x` with `N` normal in `G`, then the image of `K` in `G ⧸ N` is
  generated by the class of `x`. -/]
theorem map_mk'_eq_zpowers_of_eq_sup_zpowers {N K : Subgroup G} [N.Normal] {x : G}
    (hgen : K = N ⊔ zpowers x) :
    K.map (QuotientGroup.mk' N) = zpowers (QuotientGroup.mk' N x) := by
  rw [hgen, map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers]

/-- If `K = N ⊔ zpowers x` with `N` normal in `G`, then the image of `K` in `G ⧸ N` is cyclic. -/
@[to_additive
  /-- If `K = N ⊔ zmultiples x` with `N` normal in `G`, then the image of `K` in `G ⧸ N` is
  cyclic. -/]
theorem isCyclic_map_mk'_of_eq_sup_zpowers {N K : Subgroup G} [N.Normal] {x : G}
    (hgen : K = N ⊔ zpowers x) : IsCyclic (K.map (QuotientGroup.mk' N)) :=
  map_mk'_eq_zpowers_of_eq_sup_zpowers hgen ▸ inferInstance

/-- For `N ≤ K` with `N` normal in `K`, the quotient `K ⧸ N.subgroupOf K` is cyclic exactly when
`K` is generated by `N` and one further element. -/
@[to_additive
  /-- For `N ≤ K` with `N` normal in `K`, the quotient `K ⧸ N.addSubgroupOf K` is cyclic exactly
  when `K` is generated by `N` and one further element. -/]
theorem isCyclic_quotient_subgroupOf_iff {N K : Subgroup G} [(N.subgroupOf K).Normal]
    (hNK : N ≤ K) : IsCyclic (K ⧸ N.subgroupOf K) ↔ ∃ x, K = N ⊔ zpowers x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, K.zpowers_mk_eq_top_of_eq_sup_zpowers hx⟩⟩
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨x, le_antisymm (fun y hy ↦ ?_) (sup_le hNK (zpowers_le.mpr x.property))⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hq ▸ mem_top (QuotientGroup.mk (⟨y, hy⟩ : K)))
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, mem_subgroupOf, coe_mul, coe_inv, coe_zpow] at hk
  have hy' : y = (x : G) ^ k * ((x : G) ^ k)⁻¹ * y := by rw [mul_inv_cancel, one_mul]
  rw [hy', mul_assoc]
  exact mul_mem (mem_sup_right (zpow_mem_zpowers _ k)) (mem_sup_left hk)

/-- Pulling back along a homomorphism preserves cyclic extensions: if `B` is generated by the normal
subgroup `A` and one further element, then so is the preimage of `B` over that of `A`. -/
@[to_additive
  /-- Pulling back along a homomorphism preserves cyclic extensions: if `B` is generated by the
  normal subgroup `A` and one further element, then so is the preimage of `B` over that of `A`. -/]
theorem exists_comap_eq_sup_zpowers {H : Type*} [Group H] (f : G →* H) {A B : Subgroup H}
    [A.Normal] (h : ∃ g, B = A ⊔ zpowers g) : ∃ g, B.comap f = A.comap f ⊔ zpowers g := by
  have hAB : A ≤ B := by
    obtain ⟨g, hg⟩ := h
    exact hg ▸ le_sup_left
  have := (isCyclic_quotient_subgroupOf_iff hAB).mpr h
  refine (isCyclic_quotient_subgroupOf_iff (comap_mono hAB)).mp ?_
  let φ : B.comap f →* B ⧸ A.subgroupOf B :=
    (QuotientGroup.mk' (A.subgroupOf B)).comp (f.subgroupComap B)
  have hφ : φ.ker = (A.comap f).subgroupOf (B.comap f) := by
    ext x
    have hx : (f.subgroupComap B x : H) = f x := MonoidHom.subgroupComap_apply_coe f B x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, mem_subgroupOf, mem_subgroupOf, mem_comap, hx]
  have := isCyclic_of_injective (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ)
  exact (QuotientGroup.quotientMulEquivOfEq hφ).isCyclic.mp this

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
theorem natCard_quotient_subgroupOf_eq_prime_of_eq_sup_zpowers (K : Subgroup G) {p : ℕ}
    [Fact p.Prime] {N : Subgroup G} [(N.subgroupOf K).Normal] {x : G}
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
@[to_additive natCard_sup_zmultiples_eq_prime_mul_of_nsmul_mem
  /-- If `N` is normal in `N ⊔ zmultiples x`, `x ∉ N`, and `p • x ∈ N` for a prime `p`, then
  `Nat.card (N ⊔ zmultiples x : AddSubgroup G) = p * Nat.card N`. When `N` is finite this expresses
  an order ratio of `p`; when `N` is infinite both sides are `0`. -/]
theorem natCard_sup_zpowers_eq_prime_mul_of_pow_mem (N : Subgroup G) {p : ℕ} [Fact p.Prime]
    {x : G} [(N.subgroupOf (N ⊔ zpowers x)).Normal] (hx : x ∉ N) (hpx : x ^ p ∈ N) :
    Nat.card (N ⊔ zpowers x : Subgroup G) = p * Nat.card N := by
  rw [N.natCard_sup_zpowers_eq_orderOf_mul,
    ← (N ⊔ zpowers x).natCard_quotient_subgroupOf_eq_orderOf_of_eq_sup_zpowers rfl,
    (N ⊔ zpowers x).natCard_quotient_subgroupOf_eq_prime_of_eq_sup_zpowers rfl hx hpx]

end Subgroup
