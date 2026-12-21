/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.OneElement
public import TauCeti.ModelTheory.Scott.NatPredicate

/-!
# Continuum many one-element models

In the language with unary predicates indexed by `ℕ`, the sentence `TauCeti.oneElementSentence`
asserting that there is exactly one element has continuum many countable models up to
isomorphism. Each model records an arbitrary sequence of truth values for the predicates. The
configurations on `Fin 1` form a copy of Cantor space (`configuration`), and no two distinct
configurations are isomorphic.

The perfect-set witness is entirely on `Fin 1`: the sentence has no models on `ℕ`, on the empty
carrier, or on any `Fin n` with `n ≠ 1`. Thus counting only models on `ℕ` would miss all its
models, not merely a countable contribution. In particular, a vacuous bound on ranks of its
models on `ℕ` cannot rule out continuum many finite models.

The models are `TauCeti.natPredicateLanguage`-structures built from `TauCeti.natPredicateStructure`.
The count is the case of countably infinitely many relation symbols of
`TauCeti.countableModelCount_oneElementSentence`.
-/

public section

open FirstOrder FirstOrder.Language Cardinal Set

namespace TauCeti.NatPredicateCounting

open RelationalConfiguration

private noncomputable def code (z : ℕ → Bool) :
    RelationalConfiguration natPredicateLanguage (Fin 1) :=
  letI := natPredicateStructure {i | z i = true}
  (Equiv.ofUnique Unit (Fin 1)).encodeVia

private theorem eval_code (z : ℕ → Bool) (i : ℕ) (x : Fin 1 → Fin 1) :
    (code z).eval (atom (NatPredicateRel.pred i) x) = z i := by
  exact (@Equiv.eval_encodeVia natPredicateLanguage Unit (Fin 1)
    (natPredicateStructure {i | z i = true}) (Equiv.ofUnique Unit (Fin 1)) 1
    (NatPredicateRel.pred i) x).trans (by simp [relMap_natPredicateStructure])

/-- A Boolean sequence specifies the truth values of all the unary predicates on `Fin 1`.
This is a homeomorphism: every one-element configuration is obtained uniquely this way. -/
noncomputable def configuration :
    (ℕ → Bool) ≃ₜ RelationalConfiguration natPredicateLanguage (Fin 1) where
  toFun := code
  invFun c i := c.eval (atom (NatPredicateRel.pred i) (fun _ => 0))
  left_inv z := funext fun i => eval_code z i _
  right_inv c := by
    apply RelationalConfiguration.ext
    intro a
    induction a using Atom.induction_atom with
    | h R x =>
      cases R with
      | pred i =>
        -- Every tuple into `Fin 1` is the constant tuple used by the inverse map.
        have hx : x = fun _ => (0 : Fin 1) := Subsingleton.elim _ _
        simp [eval_code, hx]
  continuous_toFun := continuous_iff.2 fun a => by
    induction a using Atom.induction_atom with
    | h R x =>
      cases R with
      | pred i => simpa only [eval_code] using (continuous_apply i :
          Continuous fun z : ℕ → Bool => z i)
  continuous_invFun := continuous_pi fun i => continuous_eval _

/-- The coordinate for predicate `i` is the `i`th bit, independently of the argument tuple. -/
@[simp]
theorem eval_configuration (z : ℕ → Bool) (i : ℕ) (x : Fin 1 → Fin 1) :
    (configuration z).eval (atom (NatPredicateRel.pred i) x) = z i := by
  exact eval_code z i x

/-- The inverse homeomorphism reads the truth values of the unary predicates. -/
@[simp]
theorem configuration_symm_apply (c : RelationalConfiguration natPredicateLanguage (Fin 1))
    (i : ℕ) : configuration.symm c i = c.eval (atom (NatPredicateRel.pred i) (fun _ => 0)) :=
  (rfl)

/-- The sentence has exactly continuum many countable models, all with one element: the
language has countably infinitely many relation symbols. -/
theorem countableModelCount_oneElementSentence :
    countableModelCount (oneElementSentence natPredicateLanguage) = 𝔠 :=
  (hasPerfectlyManyCountableModels_oneElementSentence_iff.2 inferInstance).countableModelCount_eq

end TauCeti.NatPredicateCounting
