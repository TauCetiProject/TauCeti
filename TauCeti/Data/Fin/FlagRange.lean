/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.FlagRange
public import Mathlib.Order.Cover
public import Mathlib.Order.RelSeries
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Grade
import Mathlib.Order.LatticeIntervals
import TauCeti.Data.Fin.Basic

/-!
# Finite flags as ranges of saturated chains

In a bounded partial order, Mathlib's `Flag.rangeFin` turns a sequence
`⊥ = f₀ ⩿ f₁ ⩿ ⋯ ⩿ fₙ = ⊤` into the flag, that is the maximal chain, `{f₀, …, fₙ}`. Conversely every
finite flag is the range of a *saturated* sequence `⊥ = f₀ ⋖ f₁ ⋖ ⋯ ⋖ fₙ = ⊤`, the increasing
enumeration of its elements. Hence the maximal chains of a finite interval `[a, b]` correspond to
the saturated chains from `a` to `b`, in the form of a `RelSeries` of the covering relation.

## Main results

* `Flag.exists_rangeFin_eq`: a finite flag of a bounded partial order is the range of a saturated
  sequence from `⊥` to `⊤`.
* `TauCeti.natCard_flag_Icc_eq_natCard_relSeries`: a finite interval `[a, b]` with `a ≤ b` has as
  many maximal chains as there are saturated chains from `a` to `b`.
* `TauCeti.natCard_flag_Icc_bot_top`: a bounded order has as many maximal chains as its interval
  `[⊥, ⊤]`.
-/

public section

/-- Every finite flag of a bounded partial order is the range of a saturated sequence
`⊥ = f₀ ⋖ f₁ ⋖ ⋯ ⋖ fₙ = ⊤`. -/
theorem Flag.exists_rangeFin_eq {α : Type*} [PartialOrder α] [BoundedOrder α] (s : Flag α)
    [Finite s] :
    ∃ (n : ℕ) (f : Fin (n + 1) → α) (h0 : f 0 = ⊥) (hlast : f (Fin.last n) = ⊤)
      (hcovBy : ∀ k : Fin n, f k.castSucc ⋖ f k.succ),
      Flag.rangeFin f h0 hlast (fun k => (hcovBy k).wcovBy) = s := by
  classical
  have := Fintype.ofFinite s
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card s = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := s))
  let e : Fin (n + 1) ≃o s := Fintype.orderIsoFinOfCardEq s hn
  have h0 : (e 0 : α) = ⊥ := by rw [← bot_eq_zero, e.map_bot, Subtype.coe_bot s.bot_mem]
  have hlast : (e (Fin.last n) : α) = ⊤ := by
    rw [← Fin.top_eq_last, e.map_top, Subtype.coe_top s.top_mem]
  refine ⟨n, fun k => e k, h0, hlast,
    fun k => Flag.coe_covBy_coe.2 ((apply_covBy_apply_iff e).2 k.castSucc_covBy_succ),
    SetLike.ext fun x => ?_⟩
  rw [Flag.mem_rangeFin]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ (e k).property, fun hx => ⟨e.symm ⟨x, hx⟩, by rw [e.apply_symm_apply]⟩⟩

namespace TauCeti

/-- A finite interval `[a, b]` with `a ≤ b` has as many maximal chains as there are saturated chains
`a = x₀ ⋖ x₁ ⋖ ⋯ ⋖ xₙ = b`, counted over all lengths `n`. -/
theorem natCard_flag_Icc_eq_natCard_relSeries {α : Type*} [PartialOrder α] {a b : α}
    [Finite (Set.Icc a b)] (hab : a ≤ b) :
    Nat.card (Flag (Set.Icc a b)) =
      Nat.card ({p : RelSeries {(x, y) : α × α | x ⋖ y} | p.head = a ∧ p.last = b} : Set _) := by
  have : Fact (a ≤ b) := ⟨hab⟩
  have hcov {x y : Set.Icc a b} : (x : α) ⋖ y ↔ x ⋖ y :=
    Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc a b))
      (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact Set.ordConnected_Icc)
  let S := {p : RelSeries {(x, y) : α × α | x ⋖ y} | p.head = a ∧ p.last = b}
  have hmono (p : S) : StrictMono p.val.toFun :=
    Fin.strictMono_iff_lt_succ.2 fun i => CovBy.lt (p.val.step i)
  -- a saturated chain from `a` to `b` stays in `[a, b]`, where its range is a flag
  let toIcc (p : S) (i : Fin (p.val.length + 1)) : Set.Icc a b :=
    ⟨p.val i, p.property.1.ge.trans ((hmono p).monotone (Fin.zero_le i)),
      ((hmono p).monotone (Fin.le_last i)).trans p.property.2.le⟩
  have hIcc (p : S) : StrictMono (toIcc p) := fun i j hij => hmono p hij
  symm
  refine Nat.card_eq_of_bijective
    (fun p : S => Flag.rangeFin (toIcc p) (Subtype.ext p.property.1) (Subtype.ext p.property.2)
      fun i => (hcov.1 (p.val.step i)).wcovBy) ⟨fun p q hpq => ?_, fun s => ?_⟩
  · have hrange : Set.range (toIcc p) = Set.range (toIcc q) := Set.ext fun x => by
      simpa only [Flag.mem_rangeFin, Set.mem_range] using SetLike.ext_iff.1 hpq x
    obtain ⟨⟨m, f, hf⟩, hp⟩ := p
    obtain ⟨⟨n, g, hg⟩, hq⟩ := q
    -- both chains have as many entries as their common range
    obtain rfl : m = n := by
      have h := congrArg (fun t : Set (Set.Icc a b) => Nat.card t) hrange
      simpa [Nat.card_range_of_injective (hIcc _).injective] using h
    have h := (StrictMono.range_inj_of_wellFoundedLT (hIcc ⟨⟨m, f, hf⟩, hp⟩)
      (hIcc ⟨⟨m, g, hg⟩, hq⟩)).1 hrange
    obtain rfl : f = g := funext fun i => congrArg Subtype.val (congrFun h i)
    rfl
  · obtain ⟨n, f, h0, hlast, hf, rfl⟩ := s.exists_rangeFin_eq
    exact ⟨⟨⟨n, fun i => f i, fun i => hcov.2 (hf i)⟩, congrArg Subtype.val h0,
      congrArg Subtype.val hlast⟩, rfl⟩

/-- A bounded order has as many maximal chains as its interval `[⊥, ⊤]`. -/
@[simp]
theorem natCard_flag_Icc_bot_top (α : Type*) [Preorder α] [BoundedOrder α] :
    Nat.card (Flag (Set.Icc (⊥ : α) ⊤)) = Nat.card (Flag α) :=
  Nat.card_congr <| Flag.map <| (Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ

end TauCeti
