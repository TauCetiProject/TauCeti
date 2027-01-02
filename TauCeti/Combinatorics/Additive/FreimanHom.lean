/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Nat.Cast.Order.Ring
import TauCeti.Algebra.CharP.Interval
import TauCeti.Algebra.Group.Pointwise.Set.Pow

/-!
# Freiman homomorphisms and isomorphisms: criteria, induced maps and examples

A map `f` from a cancellative commutative monoid to a commutative monoid is a Freiman isomorphism
of order `n ≠ 0` from a set `A` onto its image as soon as it preserves and reflects equality of
products of `n` elements of `A` (`TauCeti.isMulFreimanIso_image_iff`,
`TauCeti.isAddFreimanIso_image_iff`): by cancellation, injectivity on `A` is automatic. For a
homomorphism from a commutative group to a commutative monoid this says that the kernel meets
`A ^ n / A ^ n` only in `1` (`MonoidHomClass.isMulFreimanIso_image_iff`,
`AddMonoidHomClass.isAddFreimanIso_image_iff`).

A Freiman homomorphism of order `m * (k + l)` from `A` to `B`, with `m ≠ 0`, induces a Freiman
homomorphism of order `m` from `A ^ k / A ^ l` to `B ^ k / B ^ l`, which sends a quotient of
products of elements of `A` to the quotient of the products of their images
(`IsMulFreimanHom.exists_pow_div_pow`,
`IsAddFreimanHom.exists_nsmul_sub_nsmul`), and likewise for isomorphisms
(`IsMulFreimanIso.exists_pow_div_pow`, `IsAddFreimanIso.exists_nsmul_sub_nsmul`). For `k = l` the
induced map can be taken to fix the identity (`IsMulFreimanIso.exists_pow_div_pow_self`,
`IsAddFreimanIso.exists_nsmul_sub_nsmul_self`). So structure found in `k • B - k • B` for a model
`B` of `A` can be moved back to `k • A - k • A`.

The file also gives two families of Freiman isomorphisms:

* `Set.isMulFreimanIso_smul`, `Set.isAddFreimanIso_vadd`: translation by an element `a`, from a
  set `s` to its translate, of every order;
* `CharP.isAddFreimanIso_intCast`: the cast of integers to a group of characteristic `p`, such as
  reduction modulo `p`, on a set of integers contained in an interval `[a, b]`, of every order
  `n ≠ 0` with `n * (b - a) < p`. This lets questions about sums of integers in an interval be
  moved to a finite cyclic group.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press, 2006, Section 5.3.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- A map from a cancellative commutative monoid to a commutative monoid is a Freiman isomorphism
of order `n ≠ 0` from `A` onto its image if and only if products of `n` elements of `A` are equal
exactly when the products of their images are. -/
@[to_additive /-- A map from an additive cancellative commutative monoid to an additive commutative
monoid is a Freiman isomorphism of order `n ≠ 0` from `A` onto its image if and only if sums of `n`
elements of `A` are equal exactly when the sums of their images are. -/]
theorem isMulFreimanIso_image_iff {α β : Type*} [CancelCommMonoid α] [CommMonoid β] {f : α → β}
    {A : Set α} {n : ℕ} (hn : n ≠ 0) :
    IsMulFreimanIso n A (f '' A) f ↔ ∀ ⦃s t : Multiset α⦄, (∀ ⦃x⦄, x ∈ s → x ∈ A) →
      (∀ ⦃x⦄, x ∈ t → x ∈ A) → Multiset.card s = n → Multiset.card t = n →
        ((s.map f).prod = (t.map f).prod ↔ s.prod = t.prod) := by
  refine ⟨fun h ↦ h.map_prod_eq_map_prod, fun h ↦ ⟨Set.InjOn.bijOn_image ?_, h⟩⟩
  intro a ha b hb hab
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := h (s := a ::ₘ Multiset.replicate n a) (t := b ::ₘ Multiset.replicate n a)
    (by simp +contextual [ha, Multiset.mem_replicate])
    (by simp +contextual [ha, hb, Multiset.mem_replicate]) (by simp) (by simp)
  simpa [hab] using this

end TauCeti

/-- A homomorphism from a commutative group to a commutative monoid is a Freiman isomorphism of
order `n ≠ 0` from `A` onto its image if and only if its kernel meets `A ^ n / A ^ n` only in
`1`. -/
@[to_additive /-- A homomorphism from an additive commutative group to an additive commutative
monoid is a Freiman isomorphism of order `n ≠ 0` from `A` onto its image if and only if its kernel
meets `n • A - n • A` only in `0`. -/]
theorem MonoidHomClass.isMulFreimanIso_image_iff {F G H : Type*} [CommGroup G] [CommMonoid H]
    [FunLike F G H] [MonoidHomClass F G H] (f : F) {A : Set G} {n : ℕ} (hn : n ≠ 0) :
    IsMulFreimanIso n A (f '' A) f ↔ ∀ x ∈ A ^ n / A ^ n, f x = 1 → x = 1 := by
  rw [TauCeti.isMulFreimanIso_image_iff hn]
  simp only [← map_multiset_prod, Set.mem_div, Set.mem_pow_iff_exists_multiset]
  constructor
  · rintro h _ ⟨_, ⟨s, hs, hsA, rfl⟩, _, ⟨t, ht, htA, rfl⟩, rfl⟩ hx
    refine div_eq_one.2 ((h hsA htA hs ht).1 ?_)
    rw [← div_mul_cancel s.prod t.prod, map_mul, hx, one_mul]
  · intro h s t hsA htA hs ht
    refine ⟨fun hst ↦ div_eq_one.1 (h _ ⟨_, ⟨s, hs, hsA, rfl⟩, _, ⟨t, ht, htA, rfl⟩, rfl⟩ ?_),
      fun hst ↦ by rw [hst]⟩
    rw [div_eq_mul_inv, map_mul, hst, ← map_mul, mul_inv_cancel, map_one]

section PowDivPow

variable {G H : Type*} [CommGroup G] [CommGroup H] {A : Set G} {B : Set H} {f : G → H}
  {k l m n : ℕ}

/-- If two quotients of products of elements of `A`, with the same numbers of factors, are equal,
then so are the quotients of the products of the images under a Freiman homomorphism of order at
least the total number of factors. -/
@[to_additive /-- If two differences of sums of elements of `A`, with the same numbers of summands,
are equal, then so are the differences of the sums of the images under a Freiman homomorphism of
order at least the total number of summands. -/]
theorem IsMulFreimanHom.map_prod_div_map_prod_eq (hf : IsMulFreimanHom n A B f)
    {s t s' t' : Multiset G} (hs : ∀ x ∈ s, x ∈ A) (ht : ∀ x ∈ t, x ∈ A) (hs' : ∀ x ∈ s', x ∈ A)
    (ht' : ∀ x ∈ t', x ∈ A) (hss : Multiset.card s' = Multiset.card s)
    (htt : Multiset.card t' = Multiset.card t) (hst : Multiset.card s + Multiset.card t ≤ n)
    (h : s.prod / t.prod = s'.prod / t'.prod) :
    (s.map f).prod / (t.map f).prod = (s'.map f).prod / (t'.map f).prod := by
  rw [div_eq_div_iff_mul_eq_mul, ← Multiset.prod_add, ← Multiset.prod_add] at h ⊢
  rw [← Multiset.map_add, ← Multiset.map_add]
  refine (hf.mono hst).map_prod_eq_map_prod (fun x hx ↦ ?_) (fun x hx ↦ ?_) (by simp [htt])
    (by simp [hss]) h
  · exact (Multiset.mem_add.1 hx).elim (hs x) (ht' x)
  · exact (Multiset.mem_add.1 hx).elim (hs' x) (ht x)

/-- A product of elements of `A ^ k / A ^ l` is a single quotient of products of elements of `A`,
compatibly with a map `F` that sends such quotients to the quotients of the products of the
images. -/
@[to_additive]
private theorem exists_prod_eq_prod_div_prod {F : G → H}
    (hF : ∀ ⦃s t : Multiset G⦄, (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → Multiset.card s = k →
      Multiset.card t = l → F (s.prod / t.prod) = (s.map f).prod / (t.map f).prod)
    (u : Multiset G) (hu : ∀ x ∈ u, x ∈ A ^ k / A ^ l) :
    ∃ s t : Multiset G, (∀ x ∈ s, x ∈ A) ∧ (∀ x ∈ t, x ∈ A) ∧
      Multiset.card s = Multiset.card u * k ∧ Multiset.card t = Multiset.card u * l ∧
      u.prod = s.prod / t.prod ∧ (u.map F).prod = (s.map f).prod / (t.map f).prod := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons x u ih =>
    obtain ⟨s, t, hs, ht, hsu, htu, h, h'⟩ := ih fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx)
    obtain ⟨_, hy, _, hz, hx⟩ := Set.mem_div.1 (hu x (Multiset.mem_cons_self x u))
    obtain ⟨s', hsk, hs', rfl⟩ := Set.mem_pow_iff_exists_multiset.1 hy
    obtain ⟨t', htl, ht', rfl⟩ := Set.mem_pow_iff_exists_multiset.1 hz
    refine ⟨s' + s, t' + t, fun y hy ↦ (Multiset.mem_add.1 hy).elim (hs' y) (hs y),
      fun y hy ↦ (Multiset.mem_add.1 hy).elim (ht' y) (ht y),
      by simp [hsk, hsu, add_one_mul, add_comm], by simp [htl, htu, add_one_mul, add_comm], ?_, ?_⟩
    · simp [← hx, h, div_mul_div_comm]
    · simp [← hx, h', hF hs' ht' hsk htl, div_mul_div_comm]

/-- If `g` is a left inverse of `f` on `A`, then the map induced by `g` on quotients of products is
a left inverse of the map induced by `f`. -/
@[to_additive]
private theorem leftInvOn_pow_div_pow {g : H → G} {F : G → H} {F' : H → G} (hf : Set.MapsTo f A B)
    (hgf : Set.LeftInvOn g f A)
    (hF : ∀ ⦃s t : Multiset G⦄, (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → Multiset.card s = k →
      Multiset.card t = l → F (s.prod / t.prod) = (s.map f).prod / (t.map f).prod)
    (hF' : ∀ ⦃s t : Multiset H⦄, (∀ x ∈ s, x ∈ B) → (∀ x ∈ t, x ∈ B) → Multiset.card s = k →
      Multiset.card t = l → F' (s.prod / t.prod) = (s.map g).prod / (t.map g).prod) :
    Set.LeftInvOn F' F (A ^ k / A ^ l) := by
  have hid {s : Multiset G} (hs : ∀ x ∈ s, x ∈ A) : (s.map f).map g = s := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x hx ↦ hgf (hs x hx)).trans (Multiset.map_id s)
  have hB {s : Multiset G} (hs : ∀ x ∈ s, x ∈ A) : ∀ y ∈ s.map f, y ∈ B := by
    simpa using fun x hx ↦ hf (hs x hx)
  rintro _ ⟨_, hy, _, hz, rfl⟩
  obtain ⟨s, hsk, hs, rfl⟩ := Set.mem_pow_iff_exists_multiset.1 hy
  obtain ⟨t, htl, ht, rfl⟩ := Set.mem_pow_iff_exists_multiset.1 hz
  simp only [hF hs ht hsk htl]
  rw [hF' (hB hs) (hB ht) (by simpa) (by simpa), hid hs, hid ht]

/-- A Freiman homomorphism of order `m * (k + l)` from `A` to `B`, with `m ≠ 0`, induces a Freiman
homomorphism of order `m` from `A ^ k / A ^ l` to `B ^ k / B ^ l`, which sends the quotient of a
product of `k` elements of `A` by a product of `l` elements of `A` to the quotient of the products
of their images. -/
@[to_additive /-- A Freiman homomorphism of order `m * (k + l)` from `A` to `B`, with `m ≠ 0`,
induces a Freiman homomorphism of order `m` from `k • A - l • A` to `k • B - l • B`, which sends the
difference of a sum of `k` elements of `A` and a sum of `l` elements of `A` to the difference of the
sums of their images. -/]
theorem IsMulFreimanHom.exists_pow_div_pow (hf : IsMulFreimanHom n A B f) (hm : m ≠ 0)
    (hn : m * (k + l) ≤ n) :
    ∃ F : G → H, (∀ ⦃s t : Multiset G⦄, (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) →
        Multiset.card s = k → Multiset.card t = l →
          F (s.prod / t.prod) = (s.map f).prod / (t.map f).prod) ∧
      IsMulFreimanHom m (A ^ k / A ^ l) (B ^ k / B ^ l) F := by
  have hkl : k + l ≤ n := (Nat.le_mul_of_pos_left _ hm.bot_lt).trans hn
  have hex (x : G) : ∃ y : H, ∀ ⦃s t : Multiset G⦄, (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) →
      Multiset.card s = k → Multiset.card t = l → s.prod / t.prod = x →
        y = (s.map f).prod / (t.map f).prod := by
    by_cases h : ∃ s t : Multiset G, (∀ x ∈ s, x ∈ A) ∧ (∀ x ∈ t, x ∈ A) ∧
        Multiset.card s = k ∧ Multiset.card t = l ∧ s.prod / t.prod = x
    · obtain ⟨s, t, hs, ht, rfl, rfl, rfl⟩ := h
      exact ⟨_, fun s' t' hs' ht' hss htt h ↦
        hf.map_prod_div_map_prod_eq hs ht hs' ht' hss htt hkl h.symm⟩
    · exact ⟨1, fun s t hs ht hsk htl hx ↦ (h ⟨s, t, hs, ht, hsk, htl, hx⟩).elim⟩
  choose F hF using hex
  have hF' ⦃s t : Multiset G⦄ (hs : ∀ x ∈ s, x ∈ A) (ht : ∀ x ∈ t, x ∈ A)
      (hsk : Multiset.card s = k) (htl : Multiset.card t = l) :
      F (s.prod / t.prod) = (s.map f).prod / (t.map f).prod := hF _ hs ht hsk htl rfl
  refine ⟨F, hF', ?_, fun u v hu hv hum hvm h ↦ ?_⟩
  · rintro _ ⟨_, hy, _, hz, rfl⟩
    obtain ⟨s, hsk, hs, rfl⟩ := Set.mem_pow_iff_exists_multiset.1 hy
    obtain ⟨t, htl, ht, rfl⟩ := Set.mem_pow_iff_exists_multiset.1 hz
    have hB {s : Multiset G} (hs : ∀ x ∈ s, x ∈ A) : ∀ y ∈ s.map f, y ∈ B := by
      simpa using fun x hx ↦ hf.mapsTo (hs x hx)
    simp only [hF' hs ht hsk htl]
    exact Set.div_mem_div (Set.mem_pow_iff_exists_multiset.2 ⟨_, by simpa, hB hs, rfl⟩)
      (Set.mem_pow_iff_exists_multiset.2 ⟨_, by simpa, hB ht, rfl⟩)
  · obtain ⟨s, t, hs, ht, hsu, htu, hst, hst'⟩ := exists_prod_eq_prod_div_prod hF' u hu
    obtain ⟨s', t', hs', ht', hsv, htv, hst₁, hst₁'⟩ := exists_prod_eq_prod_div_prod hF' v hv
    rw [hst', hst₁']
    refine hf.map_prod_div_map_prod_eq hs ht hs' ht' (by rw [hsu, hsv, hum, hvm])
      (by rw [htu, htv, hum, hvm]) ?_ (by rw [← hst, h, hst₁])
    rwa [hsu, htu, hum, ← mul_add]

/-- A Freiman isomorphism of order `m * (k + l)` from `A` to `B`, with `m ≠ 0`, induces a Freiman
isomorphism of order `m` from `A ^ k / A ^ l` to `B ^ k / B ^ l`, which sends the quotient of a
product of `k` elements of `A` by a product of `l` elements of `A` to the quotient of the products
of their images. -/
@[to_additive /-- A Freiman isomorphism of order `m * (k + l)` from `A` to `B`, with `m ≠ 0`,
induces a Freiman isomorphism of order `m` from `k • A - l • A` to `k • B - l • B`, which sends the
difference of a sum of `k` elements of `A` and a sum of `l` elements of `A` to the difference of the
sums of their images. -/]
theorem IsMulFreimanIso.exists_pow_div_pow (hf : IsMulFreimanIso n A B f) (hm : m ≠ 0)
    (hn : m * (k + l) ≤ n) :
    ∃ F : G → H, (∀ ⦃s t : Multiset G⦄, (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) →
        Multiset.card s = k → Multiset.card t = l →
          F (s.prod / t.prod) = (s.map f).prod / (t.map f).prod) ∧
      IsMulFreimanIso m (A ^ k / A ^ l) (B ^ k / B ^ l) F := by
  obtain ⟨F, hF, hFhom⟩ := hf.isMulFreimanHom.exists_pow_div_pow hm hn
  obtain ⟨F', hF', hFhom'⟩ := hf.invFunOn.isMulFreimanHom.exists_pow_div_pow hm hn
  have hinv := hf.bijOn.invOn_invFunOn
  exact ⟨F, hF, hFhom.to_isMulFreimanIso
    ⟨leftInvOn_pow_div_pow hf.bijOn.mapsTo hinv.1 hF hF',
      leftInvOn_pow_div_pow hf.invFunOn.bijOn.mapsTo hinv.2 hF' hF⟩ hFhom'⟩

/-- If there is a Freiman isomorphism of order `m * (2 * k)` from `A` to `B`, with `m ≠ 0`, then
there is a Freiman isomorphism of order `m` from `A ^ k / A ^ k` to `B ^ k / B ^ k` that sends `1`
to `1`. -/
@[to_additive /-- If there is a Freiman isomorphism of order `m * (2 * k)` from `A` to `B`, with
`m ≠ 0`, then there is a Freiman isomorphism of order `m` from `k • A - k • A` to `k • B - k • B`
that sends `0` to `0`. -/]
theorem IsMulFreimanIso.exists_pow_div_pow_self (hf : IsMulFreimanIso n A B f) (hm : m ≠ 0)
    (hn : m * (2 * k) ≤ n) :
    ∃ F : G → H, F 1 = 1 ∧ IsMulFreimanIso m (A ^ k / A ^ k) (B ^ k / B ^ k) F := by
  obtain ⟨F, hF, hiso⟩ := hf.exists_pow_div_pow (k := k) (l := k) hm (by rwa [← two_mul])
  rcases (A ^ k).eq_empty_or_nonempty with hA | ⟨a, ha⟩
  · have hB : B ^ k / B ^ k = ∅ := by
      rw [← hiso.bijOn.image_eq, hA, Set.empty_div, Set.image_empty]
    exact ⟨1, rfl, by simp [hA, hB]⟩
  · obtain ⟨s, hsk, hs, rfl⟩ := Set.mem_pow_iff_exists_multiset.1 ha
    exact ⟨F, by simpa using hF hs hs hsk hsk, hiso⟩

end PowDivPow

/-- Translation by `a` is a Freiman isomorphism of every order from `s` to `a • s`. -/
@[to_additive /-- Translation by `a` is a Freiman isomorphism of every order from `s` to
`a +ᵥ s`. -/]
theorem Set.isMulFreimanIso_smul {G : Type*} [CancelCommMonoid G] (s : Set G) (n : ℕ) (a : G) :
    IsMulFreimanIso n s (a • s) (a * ·) where
  bijOn := by
    simp_rw [← Set.image_smul, smul_eq_mul]
    exact (mul_right_injective a).injOn.bijOn_image
  map_prod_eq_map_prod u v _ _ hu hv := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_mul]
    simp [hu, hv]

/-- **No wrap-around principle** for integer intervals: if `n ≠ 0` and `n * (b - a) < p`,
then on a set of integers contained in `[a, b]` the cast to an additive group with one of
characteristic `p`, such as `ZMod p`, is a Freiman isomorphism of order `n` onto its image. -/
theorem CharP.isAddFreimanIso_intCast (R : Type*) [AddCommGroupWithOne R] {n p : ℕ} [CharP R p]
    (hn : n ≠ 0) {a b : ℤ} (hp : n * (b - a) < p) {s : Set ℤ} (hs : s ⊆ Set.Icc a b) :
    IsAddFreimanIso n s ((Int.cast : ℤ → R) '' s) Int.cast := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hab : 0 ≤ b - a := sub_nonneg.2 ((hs hx).1.trans (hs hx).2)
  have : NeZero p := ⟨by rintro rfl; exact hp.not_ge (mul_nonneg n.cast_nonneg hab)⟩
  have hn1 : (1 : ℤ) ≤ n := mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hsum {w : Multiset ℤ} (hw : ∀ ⦃x⦄, x ∈ w → x ∈ s) (hc : Multiset.card w = n) :
      w.sum ∈ Set.Icc (n * a) (n * b) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← hc]
    exact ⟨Multiset.card_nsmul_le_sum fun x hx ↦ (hs (hw hx)).1,
      Multiset.sum_le_card_nsmul _ _ fun x hx ↦ (hs (hw hx)).2⟩
  refine ⟨Set.InjOn.bijOn_image (Set.InjOn.mono hs ?_), fun u v hu hv hcu hcv ↦ ?_⟩
  · exact (intCast_injOn_Icc_iff R p a b).2 ((le_mul_of_one_le_left hab hn1).trans_lt hp)
  · rw [← Int.cast_multiset_sum, ← Int.cast_multiset_sum]
    exact ((intCast_injOn_Icc_iff R p (n * a) (n * b)).2 (by rwa [← mul_sub])).eq_iff
      (hsum hu hcu) (hsum hv hcv)
