/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Dong

/-!
# Translation from state differentiation and a zero-mode witness

This file proves operator translation covariance from creation, vanishing of all nonnegative
vacuum modes, state differentiation, all-state locality and an actual zero-mode witness,
over a module with injective positive-integer actions. Covariance is not assumed in advance.

The state-differentiation vacuum results used here are in `HasseDeriv.lean`:
`TauCeti.StateField.factorial_smul_ncoeff_apply_vacuum_of_state_derivative`,
`TauCeti.StateField.ncoeff_apply_vacuum_neg_of_state_derivative` and
`TauCeti.StateField.apply_ncoeff_apply_vacuum_of_state_derivative`. Creation and state
differentiation determine the negative vacuum coefficients under integer-action injectivity;
vanishing of nonnegative vacuum modes is also needed for the complete vacuum comparison.

The underlying vacuum/translation comparison adapts Fedor K. Popov's Lean_VOA
formalization of Leonardo Rastelli's mathematics: `VOA/Core/Identities.lean`, revision
`faedf8eb9e3fe275d3ac09e645aac694e496e965`, declarations
`VOA.VertexOperatorAlgebra.Y_T`, `VOA.VertexOperatorAlgebra.mode_Y_T`,
`VOA.VertexOperatorAlgebra.Y_Tpow` and `VOA.VertexOperatorAlgebra.creation_pow`.
The related module comparison is in `VOA/Modules/Translation.lean` at the same revision,
`VOA.module_iterate0` and `VOA.act_T_covariance`.
This file generalizes the comparison to the explicit hypotheses above; it does not assume
the source's complex VOA record or its already available covariance law.
We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational work.
The source's Apache-2.0 copyright and author credit are retained above.
Adaptation by Jin-Cheng Guu, aided by Muse Spark and Codex.
The ungraded case without a zero-mode witness is not covered by the covariance theorem.
-/

public section
noncomputable section

namespace TauCeti.StateField

open VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- With injective positive-integer actions, creation, vanishing of all nonnegative vacuum
modes, state differentiation `F (T a) = derivative (F a)`, all-state locality and a state `w`
with `(F w)[[0]] = T` imply commutator covariance. -/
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
