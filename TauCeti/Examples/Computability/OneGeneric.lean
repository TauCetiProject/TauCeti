/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
import TauCeti.Computability.OneGeneric.Embedding
import TauCeti.Computability.OneGeneric.Existence
import TauCeti.Computability.OneGeneric.Independence
import TauCeti.Computability.OneGeneric.Jump
import TauCeti.Computability.RE
import TauCeti.Data.List.Infix

/-!
# Examples: `1`-generic sets

* The set of even numbers is not `1`-generic. This is checked directly on the definition, with the
  c.e. set of strings having a `1` at some odd position, which contains no initial segment of the
  even numbers but extends each of them.
* There is a noncomputable low set, namely a `1`-generic one, and its parts in the even and in the
  odd numbers are Turing incomparable.
* Embedding a four-element Boolean algebra into the degrees below `0′` gives incomparable degrees
  there, and embedding the ordinal `ω + 1` gives a degree there with infinitely many below it.
-/

open TauCeti

-- No initial segment of the even numbers has a `1` at an odd position, but each has an extension
-- that does.
example : ¬{n : ℕ | Even n}.IsOneGeneric := fun h => by
  have hW : REPred (· ∈ {σ : List Bool | ∃ x, x % 2 = 1 ∧ σ[x]? = some true}) :=
    REPred.exists (r := fun p : List Bool × ℕ => p.2 % 2 = 1 ∧ p.1[p.2]? = some true)
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 1)).and
        (Primrec.eq.comp Primrec.list_getElem? (Primrec.const (some true)))).computablePred.to_re
  obtain ⟨σ, ⟨x, hx, hxσ⟩, hσ⟩ := h.exists_mem_extendsBits hW fun σ _ => by
    obtain ⟨τ, hτ, hget⟩ :=
      σ.exists_prefix_getElem?_eq_some (n := 2 * σ.length + 1) (by omega) true
    exact ⟨τ, ⟨_, by omega, hget⟩, hτ⟩
  have : Even x := (hσ.mem_iff hxσ).2 rfl
  grind

-- A low noncomputable set whose even and odd parts are Turing incomparable.
example : ∃ G : Set ℕ, G.Low ∧ ¬ComputablePred (· ∈ G) ∧
    ¬TuringReducible (G ∩ {n | Even n}).oracle (G ∩ {n | Even n}ᶜ).oracle ∧
    ¬TuringReducible (G ∩ {n | Even n}ᶜ).oracle (G ∩ {n | Even n}).oracle := by
  obtain ⟨G, hG, hlow⟩ := Set.exists_isOneGeneric_low
  have heven := Set.computablePred_mem_setOf_even
  have hinf : {n : ℕ | Even n}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := (2 * ·)) (fun _ _ h => by simpa using h) (by simp)
  have hinf' : {n : ℕ | Even n}ᶜ.Infinite :=
    Set.infinite_of_injective_forall_mem (f := (2 * · + 1)) (fun _ _ h => by simpa using h)
      (by simp)
  exact ⟨G, hlow, hG.not_computablePred,
    hG.not_inter_turingReducible_inter heven heven.not hinf disjoint_compl_right,
    hG.not_inter_turingReducible_inter heven.not heven hinf' disjoint_compl_left⟩

-- Distinct columns of a `1`-generic set are Turing incomparable.
example {G : Set ℕ} (hG : G.IsOneGeneric) {i j : ℕ} (hij : i ≠ j) :
    ¬TuringReducible ((Nat.pair · i) ⁻¹' G).oracle ((Nat.pair · j) ⁻¹' G).oracle :=
  hG.isVeryIndependent_preimage_pair.not_turingReducible hij

-- The jump of the degree of a low `1`-generic set is `0′`.
example : ∃ d : SetDegree, ⊥ < d ∧ d.jump = SetDegree.zeroJump := by
  obtain ⟨G, hG, hG'⟩ := Set.exists_isOneGeneric_turingReducible_jump_empty
  refine ⟨.of G, bot_lt_iff_ne_bot.2 fun h => hG.not_computablePred (SetDegree.of_eq_bot_iff.1 h),
    ?_⟩
  rw [hG.jump_setDegreeOf_eq_sup, sup_eq_right, ← SetDegree.of_jump_empty]
  exact SetDegree.of_le_of.2 hG'

-- There are incomparable degrees below `0′`: the images of two incomparable sets of Booleans.
example : ∃ d e : SetDegree, d ≤ .zeroJump ∧ e ≤ .zeroJump ∧ ¬d ≤ e ∧ ¬e ≤ d := by
  obtain ⟨f, hf⟩ := SetDegree.exists_orderEmbedding_le_zeroJump (Set Bool)
  exact ⟨f {true}, f {false}, hf _, hf _, by simp, by simp⟩

-- Some degree below `0′` lies above a strictly increasing sequence of degrees.
example : ∃ (d : SetDegree) (a : ℕ → SetDegree), d ≤ .zeroJump ∧ StrictMono a ∧ ∀ n, a n < d := by
  obtain ⟨f, hf⟩ := SetDegree.exists_orderEmbedding_le_zeroJump (WithTop ℕ)
  exact ⟨f ⊤, fun n => f n, hf _, f.strictMono.comp WithTop.coe_strictMono, fun n => by simp⟩
