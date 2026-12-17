/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Pi
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

/-!
# The Möbius function of the lattice of set partitions

The equivalence relations on a type `α`, ordered by inclusion of relations (finer below coarser),
form the lattice `Setoid α` of set partitions of `α`. For finite `α` this lattice is finite, and
this file computes its Möbius function: for `σ ≤ π`,
`μ(σ, π) = ∏_B (-1) ^ (k_B - 1) (k_B - 1)!`, the product over the classes `B` of `π`, where `k_B`
is the number of classes of `σ` contained in `B`. In particular `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!`
when `α` has `n ≥ 1` elements.

The proof has three steps.
* An upper interval `[r, s]` is the interval `[⊥, t]` of the lattice of equivalence relations on
  `α ⧸ r`, through Mathlib's `Setoid.correspondence`; in particular `μ(r, ⊤)` is the value
  `μ(⊥, ⊤)` for the quotient `α ⧸ r`.
* `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!` by induction on `n`: Weisner's theorem in the order dual,
  for the coatom with the two classes `{b}ᶜ` and `{b}`, gives `μ(⊥, ⊤) = -∑_{c ≠ b} μ(y_c, ⊤)`,
  where `y_c` identifies `b` and `c` only, and `α ⧸ y_c` has `n - 1` elements.
* For `σ ≤ π` the interval `[σ, π]` is the product over the classes `c` of `π` of the intervals
  `[σ|_c, ⊤]` of equivalence relations on `c`, and the Möbius function of a product is the
  product of the Möbius functions.

## Main results

* `Setoid.mu_bot_correspondence`: `μ(⊥, t) = μ(r, s)` where `t` corresponds to `s ≥ r` on `α ⧸ r`.
* `Setoid.mu_top_eq_mu_bot_top`: `μ(r, ⊤)` is `μ(⊥, ⊤)` for the quotient `α ⧸ r`.
* `Setoid.mu_bot_top`: on a type with `n` elements, `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!`.
* `TauCeti.mu_setoid`: for `σ ≤ π`, `μ(σ, π)` is the product over the classes `B` of `π` of
  `(-1) ^ (k - 1) (k - 1)!`, where `k` is the number of classes of `σ` contained in `B`.

## References

* [EC1] R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University
  Press, 2012, Example 3.10.4.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368, §7.
-/

public section

open Finset IncidenceAlgebra OrderDual

namespace Setoid

variable {α : Type*}

/-- On a finite type there are finitely many equivalence relations. -/
instance finite [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => (⇑r : α → α → Prop)) fun _ _ h =>
    eq_iff_rel_eq.2 h

/-- The equivalence relation identifying `b` with `c` (and nothing else) relates `b` and `c`. -/
private theorem ker_ite_rel_self [DecidableEq α] (b c : α) :
    (ker fun x => if x = b then c else x) b c := by
  by_cases hcb : c = b <;> simp [ker_def, hcb]

/-- If the lattice of equivalence relations on `α` is locally finite, then `α` is finite: the
relations identifying a fixed `b` with `c`, for `c : α`, are pairwise distinct. -/
theorem finite_of_locallyFiniteOrder [LocallyFiniteOrder (Setoid α)] : Finite α := by
  classical
  obtain hα | ⟨⟨b⟩⟩ := isEmpty_or_nonempty α
  · infer_instance
  have : Finite (Setoid α) := by
    have := (Set.finite_Icc (⊥ : Setoid α) ⊤).to_subtype
    exact Finite.of_injective (fun s : Setoid α => (⟨s, bot_le, le_top⟩ : Set.Icc (⊥ : Setoid α) ⊤))
      fun s t h => congrArg Subtype.val h
  refine Finite.of_injective (fun c : α => ker fun x => if x = b then c else x) fun c c' h => ?_
  have h1 := ker_ite_rel_self b c
  have h2 := ker_ite_rel_self b c'
  dsimp only at h
  rw [h] at h1
  rw [← h] at h2
  simp only [ker_def, ↓reduceIte] at h1 h2
  split_ifs at h1 h2 with hc hc'
  · rw [hc, hc']
  · exact h2
  · exact h1.symm
  · exact h1.symm

/-- `Setoid.correspondence` sends `r` itself to the bottom relation on `α ⧸ r`. -/
@[simp]
theorem correspondence_self (r : Setoid α) : r.correspondence ⟨r, le_rfl⟩ = ⊥ :=
  le_bot_iff.1 fun {x y} => Quotient.inductionOn₂ x y fun _ _ h => by
    rw [bot_def]
    exact Quotient.sound h

/-- `Setoid.correspondence` sends the top relation to the top relation. -/
@[simp]
theorem correspondence_top (r : Setoid α) : r.correspondence ⟨⊤, le_top⟩ = ⊤ :=
  eq_top_iff.2 fun x y => Quotient.inductionOn₂ x y fun _ _ => trivial

section Correspondence

variable {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜] [LocallyFiniteOrder (Setoid α)]
  [DecidableEq (Setoid α)] (r : Setoid α) [LocallyFiniteOrder (Setoid (Quotient r))]
  [DecidableEq (Setoid (Quotient r))]

/-- The interval `[r, s]` of equivalence relations on `α` is isomorphic to the interval
`[⊥, t]` of equivalence relations on `α ⧸ r`, where `t` is the image of `s` under
`Setoid.correspondence`; hence the two Möbius values agree. -/
theorem mu_bot_correspondence (s : {s // r ≤ s}) :
    mu 𝕜 (⊥ : Setoid (Quotient r)) (r.correspondence s) = mu 𝕜 r s := by
  let f : Setoid (Quotient r) ↪o Setoid α :=
    r.correspondence.symm.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hf : (Set.range f).OrdConnected := by
    have : Set.range f = Set.Ici r := by
      ext s
      simp [f]
    rw [this]
    exact Set.ordConnected_Ici
  have hbot : f ⊥ = r := by
    rw [← correspondence_self r]
    simp [f, -correspondence_self]
  have h := f.mu_map (𝕜 := 𝕜) hf ⊥ (r.correspondence s)
  rw [hbot] at h
  simpa [f] using h.symm

/-- The Möbius value `μ(r, ⊤)` in the lattice of equivalence relations on `α` is the Möbius value
`μ(⊥, ⊤)` in the lattice of equivalence relations on `α ⧸ r`. -/
theorem mu_top_eq_mu_bot_top : mu 𝕜 r ⊤ = mu 𝕜 (⊥ : Setoid (Quotient r)) ⊤ := by
  rw [← correspondence_top, mu_bot_correspondence]

end Correspondence

/-- The equivalence relations `y` that meet the relation with the two classes `{b}ᶜ` and `{b}`
in `⊥` are `⊥` and the relations whose only nontrivial class is `{b, c}` for some `c ≠ b`. -/
private theorem inf_ker_eq_bot_iff [DecidableEq α] (b : α) (y : Setoid α) :
    y ⊓ ker (· = b) = ⊥ ↔ y = ⊥ ∨ ∃ c ≠ b, y = ker fun x => if x = b then c else x := by
  have hiff : y ⊓ ker (· = b) = ⊥ ↔ ∀ x z, y x z → (x = b ↔ z = b) → x = z := by
    simp only [← le_bot_iff, le_def, inf_iff_and, ker_def, eq_iff_iff, and_imp]
  rw [hiff]
  constructor
  · intro h
    by_cases hy : y = ⊥
    · exact Or.inl hy
    right
    -- A pair of distinct related elements contains `b`; call the other one `c`.
    obtain ⟨x, z, hxz, hne⟩ : ∃ x z, y x z ∧ x ≠ z := by
      by_contra! H
      exact hy (le_bot_iff.1 fun {u v} huv => by simpa using H u v huv)
    obtain ⟨c, hcb, hbc⟩ : ∃ c ≠ b, y b c := by
      by_cases hx : x = b
      · subst hx
        exact ⟨z, fun hz => hne hz.symm, hxz⟩
      · have hz : z = b := by_contra fun hz => hne (h x z hxz (iff_of_false hx hz))
        subst hz
        exact ⟨x, hx, y.symm' hxz⟩
    refine ⟨c, hcb, ext fun u v => ?_⟩
    simp only [ker_def]
    constructor
    · intro huv
      split_ifs with hu hv hv
      · rfl
      · subst hu
        exact h c v (y.trans' (y.symm' hbc) huv) (iff_of_false hcb hv)
      · subst hv
        exact h u c (y.trans' huv hbc) (iff_of_false hu hcb)
      · exact h u v huv (iff_of_false hu hv)
    · intro huv
      split_ifs at huv with hu hv hv
      · rw [hu, hv]
      · rw [hu, ← huv]
        exact hbc
      · rw [hv, huv]
        exact y.symm' hbc
      · rw [huv]
  · rintro (rfl | ⟨c, -, rfl⟩) x z hxz hb
    · exact hxz
    · simp only [ker_def] at hxz
      split_ifs at hxz with hx hz hz
      · rw [hx, hz]
      · exact absurd (hb.1 hx) hz
      · exact absurd (hb.2 hz) hx
      · exact hxz

/-- Identifying `b` with some `c ≠ b` leaves `Nat.card α - 1` classes. -/
private theorem card_quotient_ker_ite [DecidableEq α] {b c : α} (hcb : c ≠ b) :
    Nat.card (Quotient (ker fun x => if x = b then c else x)) = Nat.card α - 1 := by
  have hrange : Set.range (fun x => if x = b then c else x) = {b}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx => ⟨x, by simp [hx]⟩⟩
    rintro ⟨z, rfl⟩
    split_ifs <;> assumption
  rw [Nat.card_congr (quotientKerEquivRange _), hrange, Nat.card_coe_set_eq,
    Set.ncard_compl _ (Set.finite_singleton b), Set.ncard_singleton]

/-- *Weisner's theorem* in the order dual of the lattice of equivalence relations, for the coatom
with the classes `{b}ᶜ` and `{b}`: `μ(⊥, ⊤) + ∑_{c ≠ b} μ(y_c, ⊤) = 0`, where `y_c` identifies `b`
and `c` only. -/
private theorem mu_bot_top_add_sum_eq_zero [Fintype α] [DecidableEq α] [Nontrivial α]
    [LocallyFiniteOrder (Setoid α)] [DecidableEq (Setoid α)] (b : α) :
    mu ℤ (⊥ : Setoid α) ⊤ +
      ∑ c ∈ univ.erase b, mu ℤ (ker fun x => if x = b then c else x) ⊤ = 0 := by
  have he : ¬(⊤ : Setoid α) ≤ ker (· = b) := by
    obtain ⟨c, hc⟩ := exists_ne b
    intro h
    exact hc (by simpa using h (show (⊤ : Setoid α) c b from trivial))
  have hW := sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ) (a := toDual (ker (· = b)))
    (c := toDual (⊤ : Setoid α)) (d := toDual ⊥) he
  rw [Icc_toDual, filter_map, sum_map] at hW
  simp only [Function.comp_def, Equiv.coe_toEmbedding, mu_toDual] at hW
  -- The relations `y` with `y ⊓ e = ⊥` are `⊥` and the relations `y c` identifying `b` and `c`.
  let y : α → Setoid α := fun c => ker fun x => if x = b then c else x
  have hset : {x ∈ Icc (⊥ : Setoid α) ⊤ | toDual x ⊔ toDual (ker (· = b)) = toDual ⊥} =
      insert ⊥ ((univ.erase b).image y) := by
    ext z
    have hz : toDual z ⊔ toDual (ker (· = b)) = toDual ⊥ ↔ z ⊓ ker (· = b) = ⊥ := by
      rw [← _root_.toDual_inf, toDual_inj]
    simp only [mem_filter, mem_Icc, bot_le, le_top, and_self, true_and, hz, inf_ker_eq_bot_iff,
      mem_insert, mem_image, mem_erase, mem_univ, and_true]
    simp [y, eq_comm]
  have hbot : ⊥ ∉ (univ.erase b).image y := by
    simp only [mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    intro c hcb h
    have := ker_ite_rel_self b c
    rw [show (ker fun x => if x = b then c else x) = ⊥ from h] at this
    exact hcb (by simpa using this : b = c).symm
  have hinj : Set.InjOn y (univ.erase b : Finset α) := by
    intro c hc c' _ h
    have := ker_ite_rel_self b c
    rw [show (ker fun x => if x = b then c else x) = y c' from h] at this
    simpa [y, ker_def, (mem_erase.1 hc).1] using this.symm
  rwa [hset, sum_insert hbot, sum_image hinj] at hW

/-- The integer-valued form of `Setoid.mu_bot_top`, proved by induction on the cardinality. -/
private theorem mu_bot_top_int {β : Type*} [LocallyFiniteOrder (Setoid β)]
    [DecidableEq (Setoid β)] :
    mu ℤ (⊥ : Setoid β) ⊤ = (-1) ^ (Nat.card β - 1) * ((Nat.card β - 1).factorial : ℤ) := by
  induction hn : Nat.card β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  classical
  have := finite_of_locallyFiniteOrder (α := β)
  obtain hn2 | hn2 := lt_or_ge n 2
  · -- With at most one element, `⊥ = ⊤`.
    have : Subsingleton β := Finite.card_le_one_iff_subsingleton.1 (by omega)
    have hbt : (⊥ : Setoid β) = ⊤ := eq_top_iff.2 fun x y => by simp [Subsingleton.elim x y]
    rw [hbt, mu_self]
    simp [show n - 1 = 0 by omega]
  have : Nontrivial β := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨b⟩ : Nonempty β := inferInstance
  have := Fintype.ofFinite β
  have hW := mu_bot_top_add_sum_eq_zero b
  -- `[y c, ⊤]` is the lattice of equivalence relations on the quotient by `y c`, of size `n - 1`.
  have hterm : ∀ c ∈ univ.erase b, mu ℤ (ker fun x => if x = b then c else x) ⊤ =
      (-1) ^ (n - 2) * ((n - 2).factorial : ℤ) := by
    intro c hc
    let : LocallyFiniteOrder (Setoid (Quotient (ker fun x => if x = b then c else x))) :=
      LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
    rw [mu_top_eq_mu_bot_top, ih (n - 1) (by omega) ((card_quotient_ker_ite
      (mem_erase.1 hc).1).trans (by rw [hn])), Nat.sub_sub]
  rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ b), card_univ,
    ← Nat.card_eq_fintype_card, hn, nsmul_eq_mul] at hW
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [eq_neg_of_add_eq_zero_left hW]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ]
  push_cast
  ring

/-- On a type with `n` elements, the Möbius function of the lattice of equivalence relations
takes the value `μ(⊥, ⊤) = (-1) ^ (n - 1) (n - 1)!`. (A locally finite lattice of equivalence
relations forces the type to be finite; for the empty type both sides are `1`.) -/
theorem mu_bot_top {𝕜 β : Type*} [Ring 𝕜] [LocallyFiniteOrder (Setoid β)]
    [DecidableEq (Setoid β)] :
    mu 𝕜 (⊥ : Setoid β) ⊤ = (-1) ^ (Nat.card β - 1) * ((Nat.card β - 1).factorial : 𝕜) := by
  rw [← map_mu (Int.castAddHom 𝕜) Int.cast_one, mu_bot_top_int]
  simp

/-- The equivalence relation on `α` that relates two elements of one class `c` of `π` when the
relation `r c` on that class relates them. -/
private def ofBlocks (π : Setoid α) (r : ∀ c : Quotient π, Setoid {x // Quotient.mk π x = c}) :
    Setoid α where
  r x y := ∃ c, ∃ hx : Quotient.mk π x = c, ∃ hy : Quotient.mk π y = c, r c ⟨x, hx⟩ ⟨y, hy⟩
  iseqv :=
    { refl := fun x => ⟨_, rfl, rfl, (r _).refl' _⟩
      symm := fun ⟨c, hx, hy, h⟩ => ⟨c, hy, hx, (r c).symm' h⟩
      trans := fun {x y z} ⟨c, hx, hy, h⟩ ⟨c', hy', hz, h'⟩ => by
        obtain rfl : c' = c := hy'.symm.trans hy
        exact ⟨c', hx, hz, (r c').trans' h h'⟩ }

/-- `ofBlocks π` is an order embedding of the product of the lattices of equivalence relations on
the classes of `π` into the lattice of equivalence relations on `α`. -/
private def ofBlocksEmbedding (π : Setoid α) :
    (∀ c : Quotient π, Setoid {x // Quotient.mk π x = c}) ↪o Setoid α :=
  OrderEmbedding.ofMapLEIff (ofBlocks π) fun r r' => by
    constructor
    · intro h c a b hab
      obtain ⟨c', ha, hb, h'⟩ := h ⟨c, a.property, b.property, hab⟩
      obtain rfl : c' = c := ha.symm.trans a.property
      exact h'
    · rintro h x y ⟨c, hx, hy, hxy⟩
      exact ⟨c, hx, hy, h c hxy⟩

/-- Assembling the top relations on the classes of `π` gives `π`. -/
private theorem ofBlocks_top (π : Setoid α) : ofBlocks π ⊤ = π := by
  ext x y
  exact ⟨fun ⟨_, hx, hy, _⟩ => Quotient.exact (hx.trans hy.symm),
    fun h => ⟨_, rfl, (Quotient.sound h).symm, trivial⟩⟩

/-- Assembling the restrictions of `σ ≤ π` to the classes of `π` gives back `σ`. -/
private theorem ofBlocks_comap {σ π : Setoid α} (h : σ ≤ π) :
    ofBlocks π (fun _ => σ.comap Subtype.val) = σ := by
  ext x y
  exact ⟨fun ⟨_, _, _, hxy⟩ => hxy,
    fun hxy => ⟨_, rfl, (Quotient.sound (h hxy)).symm, hxy⟩⟩

/-- The relations assembled from relations on the classes of `π` are exactly those below `π`. -/
private theorem range_ofBlocksEmbedding (π : Setoid α) :
    Set.range (ofBlocksEmbedding π) = Set.Iic π := by
  ext s
  constructor
  · rintro ⟨r, rfl⟩ x y ⟨_, hx, hy, _⟩
    exact Quotient.exact (hx.trans hy.symm)
  · intro hs
    exact ⟨_, ofBlocks_comap hs⟩

/-- For `σ ≤ π`, the interval `[σ, π]` is the product over the classes `c` of `π` of the
intervals `[σ|_c, ⊤]` of equivalence relations on `c`, so `μ(σ, π)` is the product of the
`μ(σ|_c, ⊤)`. -/
private theorem mu_eq_prod_mu_comap {σ π : Setoid α}
    [LocallyFiniteOrder (Setoid α)] [DecidableEq (Setoid α)] [Fintype (Quotient π)]
    [∀ c, LocallyFiniteOrder (Setoid {x // Quotient.mk π x = c})]
    [∀ c, DecidableEq (Setoid {x // Quotient.mk π x = c})] (h : σ ≤ π) :
    mu ℤ σ π =
      ∏ c : Quotient π, mu ℤ (σ.comap (Subtype.val : {x // Quotient.mk π x = c} → α)) ⊤ := by
  classical
  have hf : (Set.range (ofBlocksEmbedding π)).OrdConnected := by
    rw [range_ofBlocksEmbedding]
    exact Set.ordConnected_Iic
  have := (ofBlocksEmbedding π).mu_map (𝕜 := ℤ) hf (fun c => σ.comap Subtype.val) ⊤
  simp only [ofBlocksEmbedding, OrderEmbedding.coe_ofMapLEIff, ofBlocks_comap h,
    ofBlocks_top] at this
  rw [this, mu_pi_apply]
  simp only [Pi.top_apply]

/-- The classes of the restriction of `σ ≤ π` to the class `c` of `π` correspond to the classes of
`σ` contained in `c`. -/
private theorem card_quotient_comap {σ π : Setoid α} (h : σ ≤ π) (c : Quotient π) :
    Nat.card (Quotient (σ.comap (Subtype.val : {x // Quotient.mk π x = c} → α))) =
      {C ∈ σ.classes | C ⊆ {x | Quotient.mk π x = c}}.ncard := by
  let f : {x // Quotient.mk π x = c} → Set α := fun x => {y | σ y x}
  have hker : σ.comap Subtype.val = ker f := by
    ext x y
    simp only [comap_rel, ker_def, f]
    refine ⟨fun hxy => Set.ext fun z => ⟨fun hz => σ.trans' hz hxy,
      fun hz => σ.trans' hz (σ.symm' hxy)⟩, fun hxy => ?_⟩
    simpa using (Set.ext_iff.1 hxy x).1 (σ.refl' x)
  have hrange : Set.range f = {C ∈ σ.classes | C ⊆ {x | Quotient.mk π x = c}} := by
    ext C
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨σ.mem_classes x, fun z hz => ?_⟩
      exact (Quotient.sound (h hz)).trans x.property
    · rintro ⟨⟨x, rfl⟩, hC⟩
      exact ⟨⟨x, hC (σ.refl' x)⟩, rfl⟩
  rw [hker, Nat.card_congr (quotientKerEquivRange f), hrange, Nat.card_coe_set_eq]

end Setoid

namespace TauCeti

open Setoid

/-- *The Möbius function of the lattice of set partitions*: for equivalence relations `σ ≤ π` on
a finite type, `μ(σ, π)` is the product over the classes `B` of `π` of `(-1) ^ (k - 1) (k - 1)!`,
where `k` is the number of classes of `σ` contained in `B`. -/
theorem mu_setoid {α : Type*} [Finite α] [LocallyFiniteOrder (Setoid α)]
    [DecidableEq (Setoid α)] {σ π : Setoid α} (h : σ ≤ π) :
    mu ℤ σ π = ∏ᶠ B ∈ π.classes,
      (-1) ^ ({C ∈ σ.classes | C ⊆ B}.ncard - 1) *
        (({C ∈ σ.classes | C ⊆ B}.ncard - 1).factorial : ℤ) := by
  classical
  have := Fintype.ofFinite (Quotient π)
  let _ : ∀ c : Quotient π, LocallyFiniteOrder (Setoid {x // Quotient.mk π x = c}) :=
    fun _ => LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  -- The classes of `π` are the fibres of `Quotient.mk π`.
  have hF : π.classes = Set.range fun c : Quotient π => {x | Quotient.mk π x = c} := by
    ext B
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Quotient.mk π x, Set.ext fun y => Quotient.eq⟩
    · rintro ⟨c, rfl⟩
      induction c using Quotient.inductionOn with
      | h x => exact ⟨x, Set.ext fun y => Quotient.eq⟩
  have hFinj : Function.Injective fun c : Quotient π => {x | Quotient.mk π x = c} := by
    intro c c' hcc'
    induction c using Quotient.inductionOn with
    | h x => simpa using congrArg (x ∈ ·) hcc'
  rw [mu_eq_prod_mu_comap h, hF, finprod_mem_range hFinj, finprod_eq_prod_of_fintype]
  refine prod_congr rfl fun c _ => ?_
  let _ : LocallyFiniteOrder
      (Setoid (Quotient (σ.comap (Subtype.val : {x // Quotient.mk π x = c} → α)))) :=
    LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  rw [mu_top_eq_mu_bot_top, mu_bot_top, card_quotient_comap h c]

end TauCeti
