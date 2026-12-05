/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.RelationalConfiguration.GraphClass
import TauCeti.ModelTheory.RelationalConfiguration.PermSpace

/-!
# Regression examples: characterisations of Borel completeness

* `graphClass` satisfies the graph criterion and receives the orbit relation of the evaluation
  action of `S∞` on `ℕ`, a Polish `S∞`-space with a single orbit.
* The empty class fails the graph criterion, since `graphClass` is nonempty, and it does not
  receive the orbit relation of the evaluation action of `S∞` on `ℕ`.
* For the trivial action of `S∞` on Cantor space, the orbit relation is equality, so a Borel
  complete class receives equality on Cantor space, as a continuous `S∞`-space.
* The logic action on the codes of a countable relational language recovers isomorphism of those
  codes.
-/

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration

-- `graphClass` satisfies the graph criterion.
example : (classIso graphClass).BorelReducible (classIso graphClass) :=
  borelComplete_iff_graphClass.1 borelComplete_graphClass

-- `graphClass` receives the orbit relation of the evaluation action on `ℕ`.
example : (MulAction.orbitRel (Equiv.Perm ℕ) ℕ).BorelReducible (classIso graphClass) :=
  borelComplete_graphClass.borelReducible_orbitRel_of_continuousSMul

-- The empty class fails the graph criterion: the code of the empty graph has nowhere to go.
example :
    ¬ (classIso graphClass).BorelReducible
      (classIso (∅ : Set (RelationalConfiguration Language.graph ℕ))) := by
  rw [borelReducible_classIso_empty_iff]
  exact Set.ne_empty_iff_nonempty.2 ⟨_, toRelationalConfiguration_mem_graphClass ⊥⟩

-- The empty class does not receive the orbit relation of the evaluation action on `ℕ`.
example : ¬ (MulAction.orbitRel (Equiv.Perm ℕ) ℕ).BorelReducible
    (classIso (∅ : Set (RelationalConfiguration Language.graph ℕ))) := by
  intro h
  obtain ⟨f, -, -⟩ := Setoid.borelReducible_iff.1 h
  exact (f 0).property

-- The trivial action on Cantor space is jointly continuous and has equality as orbit relation, so
-- a Borel complete class receives equality on Cantor space.
section Trivial

variable {L : Language} [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}

example (hK : BorelComplete K) : (⊥ : Setoid (ℕ → Bool)).BorelReducible (classIso K) := by
  let : MulAction (Equiv.Perm ℕ) (ℕ → Bool) :=
    MulAction.compHom _ (1 : Equiv.Perm ℕ →* Function.End (ℕ → Bool))
  have h (g : Equiv.Perm ℕ) (x : ℕ → Bool) : g • x = x := by simp [MulAction.compHom_smul_def]
  have : ContinuousSMul (Equiv.Perm ℕ) (ℕ → Bool) :=
    ⟨by simpa only [Function.uncurry_def, h] using continuous_snd⟩
  have horbit : MulAction.orbitRel (Equiv.Perm ℕ) (ℕ → Bool) = ⊥ := by
    ext x y
    simp [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, h, eq_comm]
  rw [← horbit]
  exact hK.borelReducible_orbitRel_of_continuousSMul

end Trivial

-- The logic action on the codes of a countable relational language is a Polish `S∞`-space whose
-- orbit relation is isomorphism.
example (L' : Language.{0, 0}) [L'.IsRelational] [∀ n, Countable (L'.Relations n)]
    {L : Language} [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    (hK : BorelComplete K) : (isoSetoid L' ℕ).BorelReducible (classIso K) := by
  rw [isoSetoid_eq_orbitRel]
  exact hK.borelReducible_orbitRel_of_continuousSMul
