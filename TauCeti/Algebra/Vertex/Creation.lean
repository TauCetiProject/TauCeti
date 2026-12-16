/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Dong

/-!
# Translation from state differentiation and a zero-mode witness

Creation and state differentiation give factorial-scaled vacuum identities over arbitrary
coefficient rings. Over a module with injective positive-integer actions, they determine
the vacuum coefficients; locality and an actual zero-mode witness then
supply operator translation covariance, without assuming it in advance.

We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational work and the
maintained Lean VOA source. Adaptation by Jin-Cheng Guu, aided by Muse Spark and Codex.
The ungraded case without a zero-mode witness is not covered by the covariance theorem.
-/

public section
noncomputable section

namespace TauCeti.StateField

open VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- With injective positive-integer actions, a zero-mode state supplies commutator covariance
from VOA3, creation and all-state locality. The zero-mode witness is the actual L(−1) operator. -/
theorem lie_ncoeff_of_state_derivative [HasUniqueDiv V]
    (F : V → VertexOperator R V) (vac w : V) (T : Module.End R V)
    (hc : ∀ a : V, ((F a)[[-1]]) vac = a)
    (hn : ∀ (a : V) (n : ℤ), 0 ≤ n → ((F a)[[n]]) vac = 0)
    (hd : ∀ a : V, F (T a) = derivative (F a))
    (hw : (F w)[[0]] = T)
    (hl : ∀ a b : V, ∃ N : ℕ, (F a).IsLocalOfOrder (F b) N)
    (a : V) (n : ℤ) : ⁅T, (F a)[[n]]⁆ = (derivative (F a))[[n]] := by
  have hT : T vac = 0 := by
    rw [← hw]
    exact hn w 0 le_rfl
  have he : nthProduct 0 (F w) (F a) = F (T a) := by
    apply eq_of_ncoeff_apply_vacuum_eq F vac hc
    · intro b
      obtain ⟨Nwa, hwa⟩ := hl w a
      obtain ⟨Nwb, hwb⟩ := hl w b
      obtain ⟨Nab, hab⟩ := hl a b
      exact ⟨_, hwa.nthProduct_left hwb hab 0⟩
    · exact hl (T a)
    · intro m
      rw [ncoeff_nthProduct_zero, hw, Ring.lie_def, LinearMap.sub_apply,
        mul_apply_eq_comp, mul_apply_eq_comp, hT, map_zero, sub_zero]
      exact apply_ncoeff_apply_vacuum_of_state_derivative F vac T hc hn hd a m
  have e := congrArg (fun B : VertexOperator R V => B[[n]]) he
  rw [ncoeff_nthProduct_zero, hw, hd] at e
  exact e

end TauCeti.StateField
