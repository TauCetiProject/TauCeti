/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Instances.Rat
import TauCeti.ModelTheory.Ramsey.LinearOrder

/-!
# Regression examples: Pestov's theorem needs the discrete topology

Pestov's theorem, `TauCeti.extremelyAmenable_autGroup_rat`, is stated for a copy of `ℚ` with the
discrete topology, where the stabilizer of every point in `Aut(ℚ, <)` is open. With the order
topology of `ℚ` the stabilizer of `0` is not open: the translations `x ↦ x + ε` are order
automorphisms, they tend to the identity as `ε` tends to `0`, and only the translation by `0` fixes
`0`.
-/

open FirstOrder Language

-- With the order topology on `ℚ`, the stabilizer of `0` in `Aut(ℚ, <)` is not open.
example :
    letI := Language.orderStructure ℚ
    ¬IsOpen (MulAction.stabilizer (Language.order.autGroup ℚ) (0 : ℚ) :
      Set (Language.order.autGroup ℚ)) := by
  let := Language.orderStructure ℚ
  -- the translation by `ε`, as an automorphism of `(ℚ, <)`
  let τ : ℚ → Language.order.autGroup ℚ := fun ε =>
    ⟨(StrongHomClass.toEquiv (OrderIso.addRight ε)).toEquiv, Equiv.toEquiv_mem_autGroup _⟩
  have hτ (ε x : ℚ) : (τ ε : Equiv.Perm ℚ) x = x + ε := rfl
  have hτ_inv (ε x : ℚ) : (τ ε : Equiv.Perm ℚ)⁻¹ x = x - ε :=
    Equiv.Perm.inv_eq_iff_eq.2 (by simp [hτ])
  have hcont : Continuous τ := by
    refine Continuous.subtype_mk (Equiv.Perm.continuous_iff.2 ⟨fun x => ?_, fun x => ?_⟩) _
    · exact (continuous_const.add continuous_id).congr fun ε => (hτ ε x).symm
    · exact (continuous_const.sub continuous_id).congr fun ε => (hτ_inv ε x).symm
  intro h
  have hpre : τ ⁻¹' (MulAction.stabilizer (Language.order.autGroup ℚ) (0 : ℚ)) = {0} := by
    ext ε
    simp [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def, hτ]
  exact not_isOpen_singleton (0 : ℚ) (hpre ▸ h.preimage hcont)
