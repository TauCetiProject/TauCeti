/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.WithBotTop

/-!
# The Möbius function in terms of an open interval

For `s < t` in a locally finite partial order, `μ(s, t)` is determined by the Möbius function
inside the open interval `(s, t)`:
`μ(s, t) = ∑_{a, b ∈ (s, t)} μ(a, b) - 1` (`IncidenceAlgebra.mu_eq_sum_Ioo_sum_Ioo_sub_one`).
Adjoining a new least element `⊥` and a new greatest element `⊤` to a finite partial order `P`
makes `P` the open interval `(⊥, ⊤)`, so `μ(⊥, ⊤) + 1` is the sum of all values of the Möbius
function of `P` (`IncidenceAlgebra.mu_withBot_withTop_eq_sum_sum_sub_one`).
-/

public section

open Finset

namespace IncidenceAlgebra

variable {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜]

/-- For `s < t`, the Möbius function satisfies `μ(s, t) = ∑_{a, b ∈ (s, t)} μ(a, b) - 1`. -/
theorem mu_eq_sum_Ioo_sum_Ioo_sub_one {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {s t : α} (hst : s < t) :
    mu 𝕜 s t = ∑ a ∈ Ioo s t, ∑ b ∈ Ioo s t, mu 𝕜 a b - 1 := by
  -- The recurrence `mu_eq_neg_sum_Ioc_of_ne` needs a ring, so prove the identity over `ℤ` first.
  have key : mu ℤ s t = ∑ a ∈ Ioo s t, ∑ b ∈ Ioo s t, mu ℤ a b - 1 := by
    have hb {b : α} (hb : b ∈ Ioo s t) : mu ℤ s b = -∑ a ∈ Ioo s t, mu ℤ a b := by
      obtain ⟨hsb, hbt⟩ := mem_Ioo.1 hb
      rw [mu_eq_neg_sum_Ioc_of_ne hsb.ne]
      exact congrArg _ <| sum_subset (Ioc_subset_Ioo_right hbt) fun a ha hab =>
        apply_eq_zero_of_not_le (fun h => hab (mem_Ioc.2 ⟨(mem_Ioo.1 ha).1, h⟩)) _
    rw [mu_eq_neg_sum_Ico_of_ne hst.ne, ← add_sum_Ioo_eq_sum_Ico hst, mu_self,
      sum_congr rfl fun b => hb, sum_neg_distrib, sum_comm]
    abel
  have h := congrArg (zmultiplesHom 𝕜 1) key
  simpa only [map_sub, map_sum, map_mu (zmultiplesHom 𝕜 (1 : 𝕜)) (one_zsmul 1),
    zmultiplesHom_apply, one_zsmul] using h

/-- For a finite partial order `P`, the value `μ(⊥, ⊤)` in `WithBot (WithTop P)`, that is, after
adjoining a new least and a new greatest element, is the sum of all values of the Möbius function
of `P`, minus `1`. -/
theorem mu_withBot_withTop_eq_sum_sum_sub_one {P : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] [LocallyFiniteOrder (WithBot (WithTop P))]
    [DecidableEq (WithBot (WithTop P))] :
    mu 𝕜 (⊥ : WithBot (WithTop P)) ⊤ = ∑ a : P, ∑ b : P, mu 𝕜 a b - 1 := by
  let f : P ↪o WithBot (WithTop P) :=
    OrderEmbedding.ofMapLEIff WithBotTop.coe fun _ _ => WithBotTop.coe_le_coe
  have hrange : Set.range f = Set.Ioo ⊥ ⊤ := by
    rw [OrderEmbedding.coe_ofMapLEIff, WithBotTop.range_coe]
  have hIoo : Ioo ⊥ ⊤ = univ.map f.toEmbedding := by
    apply coe_injective
    simp [hrange]
  rw [mu_eq_sum_Ioo_sum_Ioo_sub_one bot_lt_top, hIoo]
  simp [f.mu_map (hrange ▸ Set.ordConnected_Ioo)]

end IncidenceAlgebra
