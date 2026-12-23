/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.OfFn
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Growth from a free family of bounded height

Suppose the identity has height at most one and left multiplication by each of `d` free
generators increases height by a factor of at most `c ≥ 0`. The positive words of length
`k` give `d ^ k` distinct elements of height at most `c ^ k`.
For `c > 1` this gives at least `T ^ (Real.logb c d) / d` elements up to any height `T ≥ 1`.

The finite sets of witnesses can be used even when the whole height ball is infinite.
In particular, the argument applies to matrix groups with a normalized submultiplicative norm and
requires no bound on the inverses. Passing from matrices to points in an orbit requires
a separate injectivity argument.

## References

* Z. Gao and P. Habegger, *Heights in families of abelian varieties and the Geometric
  Bogomolov Conjecture*, proof of Lemma 5.2.
-/

public section

namespace FreeGroup

variable {ι G : Type*} [Group G] {f : ι → G}

/-- Distinct positive words in a free family have distinct products, even when their lengths
differ. -/
theorem injective_prod_map_of_injective_lift (hf : Function.Injective (lift f)) :
    Function.Injective (fun w : List ι ↦ (w.map f).prod) := by
  let pos : ι → ι × Bool := fun i ↦ (i, true)
  have red (w : List ι) : IsReduced (w.map pos) := by
    apply isReduced_of_forall_snd_eq (e := true)
    simp [pos]
  intro u v h
  have heq : mk (u.map pos) = mk (v.map pos) := by
    apply hf
    simpa only [lift_mk, List.map_map, Function.comp_def, pos, Bool.cond_true] using h
  simpa [List.map_map, Function.comp_def, pos] using
    congrArg (List.map Prod.fst) ((red u).eq_of_mk_eq (red v) heq)

variable [Fintype ι] {H : G → ℝ} {c T : ℝ}

/-- A free family gives a finite set of exactly `(Fintype.card ι) ^ k` elements of height
at most `c ^ k` if the identity has height at most one and left multiplication by a generator
costs at most a factor `c`. -/
theorem exists_finset_card_eq_pow_of_injective_lift (hf : Function.Injective (lift f))
    (hc : 0 ≤ c) (h1 : H 1 ≤ 1) (hmul : ∀ i g, H (f i * g) ≤ c * H g) (k : ℕ) :
    ∃ s : Finset G, s.card = Fintype.card ι ^ k ∧ ∀ g ∈ s, H g ≤ c ^ k := by
  have bound (w : List ι) : H (w.map f).prod ≤ c ^ w.length := by
    induction w with
    | nil => simpa using h1
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact (hmul i _).trans (mul_le_mul_of_nonneg_left ih hc)
  let e : (Fin k → ι) ↪ G :=
    ⟨fun w ↦ ((List.ofFn w).map f).prod,
      (injective_prod_map_of_injective_lift hf).comp List.ofFn_injective⟩
  refine ⟨Finset.univ.map e, by simp, ?_⟩
  intro g hg
  obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hg
  simpa [e] using bound (List.ofFn w)

/-- At every real threshold `T ≥ 1`, a finite free family with height growth factor
`c > 1` and identity of height at most one gives at least `T ^ (Real.logb c d) / d` elements
of height at most `T`, where `d` is the size of the family. -/
theorem exists_finset_rpow_div_le_card_of_injective_lift
    (hf : Function.Injective (lift f)) (hc : 1 < c) (h1 : H 1 ≤ 1)
    (hmul : ∀ i g, H (f i * g) ≤ c * H g) (hT : 1 ≤ T) :
    ∃ s : Finset G, T ^ Real.logb c (Fintype.card ι) / Fintype.card ι ≤ (s.card : ℝ) ∧
      ∀ g ∈ s, H g ≤ T := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, by simp⟩
  have hd : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨s, hs, hb⟩ := exists_finset_card_eq_pow_of_injective_lift hf
    (zero_le_one.trans hc.le) h1 hmul ⌊Real.logb c T⌋₊
  refine ⟨s, ?_, fun g hg ↦ (hb g hg).trans (Real.pow_natFloor_logb_le_self hc hT)⟩
  rw [hs, Nat.cast_pow, div_le_iff₀ hd']
  calc
    _ = (Fintype.card ι : ℝ) ^ Real.logb c T :=
      Real.rpow_logb_comm (zero_lt_one.trans_le hT) hd'
    _ ≤ (Fintype.card ι : ℝ) ^ ((⌊Real.logb c T⌋₊ : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le hd (Nat.lt_floor_add_one _).le
    _ = _ := by rw [Real.rpow_add_one hd'.ne', Real.rpow_natCast]

end FreeGroup
