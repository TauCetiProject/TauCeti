/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.ModelTheory.Encoding
import TauCeti.ModelTheory.Substructures

/-!
# The reflection theorem for continuous chains of substructures

Let `W` be a monotone, continuous chain of substructures of a first-order structure `M`, indexed
by a linearly ordered type `ι`, where continuity means that for every successor-limit index `b`,
the carrier of `W b` is the union of the carriers of `W a` for `a < b`.

The indices `β` for which `W β` is an elementary substructure of `M` are closed under nonempty
directed suprema (`FirstOrder.Language.Substructure.dirSupClosed_setOf_isElementary`): a finite
tuple in a union of elementary substructures lies in one of them, which already contains a
witness for any formula satisfied in `M`.

When `ι` is well-founded and its cofinality strictly exceeds both `max ℵ₀ L.card` and the
cardinality of every `W i`, and the `W i` cover `M`, the elementary indices also form a cofinal
subset and hence a club set (`FirstOrder.Language.Substructure.isClub_setOf_isElementary`). Given
any starting index, one repeatedly passes to a larger index that contains witnesses for all
formulas with parameters in the current substructure; the supremum of the resulting `ω`-sequence
is elementary by the Tarski–Vaught test.

## Main declarations

* `FirstOrder.Language.Substructure.dirSupClosed_setOf_isElementary`: the indices of elementary
  members of a monotone continuous chain of substructures are closed under directed suprema.
* `FirstOrder.Language.Substructure.isClub_setOf_isElementary`: when the chain covers `M` and the
  cofinality of the index order exceeds `max ℵ₀ L.card` and each `#(W i)`, the elementary indices
  form a club set.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12
  (Theorem 12.14, the reflection theorem).
-/

public section

universe u v w z

open Cardinal Order

namespace FirstOrder.Language.Substructure

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
variable {ι : Type z} [LinearOrder ι] {W : ι → L.Substructure M}

/-- At a supremum `b` of a nonempty set `t` not containing `b`, a monotone continuous chain
satisfies `W b = ⨆ a : t, W a`. -/
private theorem iSup_eq_of_isLUB_of_notMem (hmono : Monotone W)
    (hcont : ∀ b : ι, IsSuccLimit b → (W b : Set M) = ⋃ a < b, (W a : Set M))
    {t : Set ι} (ht₀ : t.Nonempty) (hdir_t : DirectedOn (· ≤ ·) t) {b : ι} (hb : IsLUB t b)
    (hbt : b ∉ t) : W b = ⨆ a : t, W a.val := by
  have : Nonempty t := ht₀.to_subtype
  have hdir : Directed (· ≤ ·) fun a : t ↦ W a.val := fun a c ↦
    let ⟨d, hd, had, hcd⟩ := hdir_t a.val a.prop c.val c.prop
    ⟨⟨d, hd⟩, hmono had, hmono hcd⟩
  ext x
  rw [← SetLike.mem_coe, hcont b (hb.isSuccLimit_of_notMem ht₀ hbt), Set.mem_iUnion₂,
    mem_iSup_of_directed hdir]
  constructor
  · rintro ⟨a, hab, hx⟩
    obtain ⟨c, hc, hac, -⟩ := hb.exists_between hab
    exact ⟨⟨c, hc⟩, hmono hac.le hx⟩
  · rintro ⟨⟨a, ha⟩, hx⟩
    exact ⟨a, (hb.1 ha).lt_of_ne (fun h ↦ hbt (h ▸ ha)), hx⟩

/-- In a monotone continuous chain of substructures indexed by a linear order, the indices at
which the substructure is elementary are closed under nonempty directed suprema. -/
theorem dirSupClosed_setOf_isElementary (hmono : Monotone W)
    (hcont : ∀ b : ι, IsSuccLimit b → (W b : Set M) = ⋃ a < b, (W a : Set M)) :
    DirSupClosed {β : ι | (W β).IsElementary} := by
  intro t ht ht₀ hdir_t b hb
  by_cases hbt : b ∈ t
  · exact ht hbt
  have hW : W b = ⨆ a : t, W a.val := iSup_eq_of_isLUB_of_notMem hmono hcont ht₀ hdir_t hb hbt
  have : Nonempty t := ht₀.to_subtype
  have hdir : Directed (· ≤ ·) fun a : t ↦ W a.val := fun a c ↦
    let ⟨d, hd, had, hcd⟩ := hdir_t a.val a.prop c.val c.prop
    ⟨⟨d, hd⟩, hmono had, hmono hcd⟩
  refine (W b).isElementary_of_exists fun n φ x a ha ↦ ?_
  let xsup : Fin n → ↥(⨆ i : t, W i.val) := fun j ↦ ⟨x j, hW ▸ (x j).prop⟩
  obtain ⟨i, hi⟩ := exists_forall_mem_of_directed hdir xsup
  let E : L.ElementarySubstructure M := ⟨W i.val, ht i.prop⟩
  let x' : Fin n → W i.val := fun j ↦ ⟨x j, hi j⟩
  have hcomp : E.subtype ∘ x' = ((↑) : W b → M) ∘ x := rfl
  have hex : φ.ex.Realize (E.subtype ∘ default) (E.subtype ∘ x') := by
    rw [Unique.eq_default (E.subtype ∘ default), hcomp, BoundedFormula.realize_ex]
    exact ⟨a, ha⟩
  rw [E.subtype.map_boundedFormula, BoundedFormula.realize_ex] at hex
  obtain ⟨c, hc⟩ := hex
  refine ⟨⟨c, hmono (hb.1 i.prop) c.prop⟩, ?_⟩
  have hmap := (E.subtype.map_boundedFormula φ default (Fin.snoc x' c)).2 hc
  rwa [Unique.eq_default (E.subtype ∘ default), Fin.comp_snoc, hcomp] at hmap

/-- For a single formula `φ` and a fixed index `α`, there is an index `β` such that every tuple
from `W α` for which `φ` has a witness in `M` has a witness in `W β`. -/
private theorem exists_witness_bound_formula (hmono : Monotone W)
    (hunion : ∀ x : M, ∃ i : ι, x ∈ W i) (hω : ℵ₀ < Order.cof ι)
    (hW : ∀ i : ι, Cardinal.lift.{z} #(W i) < Cardinal.lift.{w} (Order.cof ι))
    (α : ι) (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) :
    ∃ β : ι, ∀ (x : Fin n → W α) (a : M),
      φ.Realize default (Fin.snoc (((↑) : W α → M) ∘ x) a) →
        ∃ c ∈ W β, φ.Realize default (Fin.snoc (((↑) : W α → M) ∘ x) c) := by
  classical
  let w : (Fin n → W α) → ι := fun x ↦
    if h : ∃ a : M, φ.Realize default (Fin.snoc (((↑) : W α → M) ∘ x) a) then
      (hunion h.choose).choose
    else α
  have hcard : Cardinal.lift.{z} #(Fin n → W α) < Cardinal.lift.{w} (Order.cof ι) := by
    have hpow : #(Fin n → W α) ≤ max #(W α) ℵ₀ := by
      rw [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero]
      exact Cardinal.power_nat_le_max
    refine (Cardinal.lift_le.2 hpow).trans_lt ?_
    rw [Cardinal.lift_max, Cardinal.lift_aleph0]
    exact max_lt (hW α) (by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.2 hω)
  have hbdd : BddAbove (Set.range w) := by
    refine .of_not_isCofinal fun hcof ↦ hcard.not_ge ?_
    exact (Cardinal.lift_le.2 (Order.cof_le hcof)).trans Cardinal.mk_range_le_lift
  obtain ⟨β, hβ⟩ := hbdd
  refine ⟨β, fun x a ha ↦ ?_⟩
  have hex : ∃ a : M, φ.Realize default (Fin.snoc (((↑) : W α → M) ∘ x) a) := ⟨a, ha⟩
  have hmem : hex.choose ∈ W β := by
    have hw : w x = (hunion hex.choose).choose := dite_eq_left hex
    exact hmono (hw ▸ hβ (Set.mem_range_self x)) (hunion hex.choose).choose_spec
  exact ⟨hex.choose, hmem, hex.choose_spec⟩

/-- For every index `α`, there is a strictly larger index `β` containing witnesses for all
formulas with parameters from `W α`. -/
private theorem exists_witness_step (hmono : Monotone W)
    (hunion : ∀ x : M, ∃ i : ι, x ∈ W i) (hω : ℵ₀ < Order.cof ι)
    (hL : Cardinal.lift.{z} (max ℵ₀ L.card) < Cardinal.lift.{max u v} (Order.cof ι))
    (hW : ∀ i : ι, Cardinal.lift.{z} #(W i) < Cardinal.lift.{w} (Order.cof ι)) (α : ι) :
    ∃ β : ι, α < β ∧ ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) (x : Fin n → W α) (a : M),
      φ.Realize default (Fin.snoc (((↑) : W α → M) ∘ x) a) →
        ∃ c ∈ W β, φ.Realize default (Fin.snoc (((↑) : W α → M) ∘ x) c) := by
  have : Nonempty ι := ⟨α⟩
  have : NoMaxOrder ι := (noTopOrder_iff_noMaxOrder ι).1
    (Order.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans hω))
  choose f hf using fun p : Σ n, L.BoundedFormula Empty (n + 1) ↦
    exists_witness_bound_formula hmono hunion hω hW α p.1 p.2
  have hcard : Cardinal.lift.{z} #(Σ n, L.BoundedFormula Empty (n + 1)) <
      Cardinal.lift.{max u v} (Order.cof ι) := by
    have hinj : Function.Injective (fun p : Σ n, L.BoundedFormula Empty (n + 1) ↦
        (⟨p.1 + 1, p.2⟩ : Σ n, L.BoundedFormula Empty n)) := by
      rintro ⟨n₁, φ₁⟩ ⟨n₂, φ₂⟩ h
      cases h
      rfl
    have hle : #(Σ n, L.BoundedFormula Empty (n + 1)) ≤ max ℵ₀ L.card := by
      refine (Cardinal.mk_le_of_injective hinj).trans ?_
      simpa using BoundedFormula.card_le (L := L) (α := Empty)
    exact (Cardinal.lift_le.2 hle).trans_lt hL
  obtain ⟨β₀, hβ₀⟩ : BddAbove (Set.range f) := by
    refine .of_not_isCofinal fun hcof ↦ hcard.not_ge ?_
    exact (Cardinal.lift_le.2 (Order.cof_le hcof)).trans Cardinal.mk_range_le_lift
  obtain ⟨α', hα'⟩ := exists_gt α
  refine ⟨max α' β₀, hα'.trans_le (le_max_left _ _), fun n φ x a ha ↦ ?_⟩
  obtain ⟨c, hc, hφc⟩ := hf ⟨n, φ⟩ x a ha
  exact ⟨c, hmono ((hβ₀ (Set.mem_range_self ⟨n, φ⟩)).trans (le_max_right _ _)) hc, hφc⟩

/-- The indices of elementary members of a covering, monotone, continuous chain of substructures
are cofinal when the cofinality of the index order exceeds `max ℵ₀ L.card` and each `#(W i)`. -/
private theorem isCofinal_setOf_isElementary [WellFoundedLT ι] (hmono : Monotone W)
    (hcont : ∀ b : ι, IsSuccLimit b → (W b : Set M) = ⋃ a < b, (W a : Set M))
    (hunion : ∀ x : M, ∃ i : ι, x ∈ W i)
    (hL : Cardinal.lift.{z} (max ℵ₀ L.card) < Cardinal.lift.{max u v} (Order.cof ι))
    (hW : ∀ i : ι, Cardinal.lift.{z} #(W i) < Cardinal.lift.{w} (Order.cof ι)) :
    IsCofinal {β : ι | (W β).IsElementary} := by
  have hω : ℵ₀ < Order.cof ι := by
    have hle : Cardinal.lift.{z} (ℵ₀ : Cardinal.{max u v}) ≤
        Cardinal.lift.{z} (max ℵ₀ L.card) := Cardinal.lift_le.2 (le_max_left _ _)
    have hlt := hle.trans_lt hL
    rwa [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{max u v, z}, Cardinal.lift_lt] at hlt
  choose step hstep_lt hstep using exists_witness_step hmono hunion hω hL hW
  intro α₀
  let seq : ℕ → ι := fun k ↦ step^[k] α₀
  have hstrict : StrictMono seq :=
    strictMono_nat_of_lt_succ fun k ↦ by
      simpa only [seq, Function.iterate_succ_apply'] using hstep_lt (seq k)
  have hbdd : BddAbove (Set.range seq) := by
    refine .of_not_isCofinal fun hcof ↦ hω.not_ge ?_
    have hle : Cardinal.lift.{0} (Order.cof ι) ≤ Cardinal.lift.{z} #ℕ :=
      (Cardinal.lift_le.2 (Order.cof_le hcof)).trans Cardinal.mk_range_le_lift
    simpa only [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] using hle
  obtain ⟨β, hβ_ub, hβ_min⟩ := wellFounded_lt.has_min (upperBounds (Set.range seq)) hbdd
  have hLUB : IsLUB (Set.range seq) β := ⟨hβ_ub, fun γ hγ ↦ le_of_not_gt (hβ_min γ hγ)⟩
  have hnotmem : β ∉ Set.range seq := by
    rintro ⟨k, hk⟩
    exact (hstrict (Nat.lt_succ_self k)).not_ge (hk ▸ hLUB.1 ⟨k + 1, rfl⟩)
  have hdir_t : DirectedOn (· ≤ ·) (Set.range seq) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨seq (max i j), ⟨max i j, rfl⟩, hstrict.monotone (le_max_left i j),
      hstrict.monotone (le_max_right i j)⟩
  have hWβ : W β = ⨆ a : Set.range seq, W a.val :=
    iSup_eq_of_isLUB_of_notMem hmono hcont (Set.range_nonempty seq) hdir_t hLUB hnotmem
  have : Nonempty (Set.range seq) := (Set.range_nonempty seq).to_subtype
  have hdir : Directed (· ≤ ·) fun a : Set.range seq ↦ W a.val := fun a c ↦
    let ⟨d, hd, had, hcd⟩ := hdir_t a.val a.prop c.val c.prop
    ⟨⟨d, hd⟩, hmono had, hmono hcd⟩
  refine ⟨β, (W β).isElementary_of_exists fun n φ x a ha ↦ ?_, hLUB.1 ⟨0, rfl⟩⟩
  let xsup : Fin n → ↥(⨆ i : Set.range seq, W i.val) := fun j ↦ ⟨x j, hWβ ▸ (x j).prop⟩
  obtain ⟨⟨_, ⟨k, rfl⟩⟩, hi⟩ := exists_forall_mem_of_directed hdir xsup
  let x' : Fin n → W (seq k) := fun j ↦ ⟨x j, hi j⟩
  obtain ⟨c, hc, hφc⟩ := hstep (seq k) n φ x' a ha
  refine ⟨⟨c, hmono ?_ hc⟩, hφc⟩
  simpa only [seq, Function.iterate_succ_apply'] using hLUB.1 ⟨k + 1, rfl⟩

/-- **The reflection theorem.** Let `W` be a monotone, continuous chain of substructures of `M`
covering `M`, indexed by a well-ordered type `ι` whose cofinality strictly exceeds both
`max ℵ₀ L.card` and the cardinality of every `W i`. Then the indices `β` such that `W β` is an
elementary substructure of `M` form a club set in `ι`. -/
theorem isClub_setOf_isElementary [WellFoundedLT ι] (hmono : Monotone W)
    (hcont : ∀ b : ι, IsSuccLimit b → (W b : Set M) = ⋃ a < b, (W a : Set M))
    (hunion : ∀ x : M, ∃ i : ι, x ∈ W i)
    (hL : Cardinal.lift.{z} (max ℵ₀ L.card) < Cardinal.lift.{max u v} (Order.cof ι))
    (hW : ∀ i : ι, Cardinal.lift.{z} #(W i) < Cardinal.lift.{w} (Order.cof ι)) :
    IsClub {β : ι | (W β).IsElementary} :=
  ⟨dirSupClosed_setOf_isElementary hmono hcont,
    isCofinal_setOf_isElementary hmono hcont hunion hL hW⟩

end FirstOrder.Language.Substructure
