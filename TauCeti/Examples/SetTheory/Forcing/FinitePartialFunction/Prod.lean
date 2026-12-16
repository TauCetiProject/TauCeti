/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Forcing.FinitePartialFunction.ChainCondition
import TauCeti.SetTheory.Forcing.FinitePartialFunction.Prod

/-!
# Regression examples: Cohen forcing as a product

Cohen conditions over the coordinates `ℕ` split along the even and the odd coordinates, and Cohen
conditions over a sum of coordinate types split along the two summands.

* The inclusions of a set of coordinates and of its complement have complementary ranges, so
  `Fn(ℕ, 2)` is order isomorphic to `Fn(E, 2) × Fn(Eᶜ, 2)` for the set `E` of even numbers.
* The condition `{0 ↦ true, 1 ↦ false}` corresponds to the pair of `{0 ↦ true}` on the even
  coordinates and `{1 ↦ false}` on the odd ones.
* The two injections into a sum have complementary ranges, so `Fn(ι ⊕ κ, 2)` is order isomorphic
  to `Fn(ι, 2) × Fn(κ, 2)`.
* The product of the Cohen forcings on a set of coordinates and on its complement has the Knaster
  property, transported from the Knaster property of `Fn(ℕ, 2)`.
-/

open TauCeti.Forcing FinitePartialFunction

-- The inclusions of a set of coordinates and of its complement have complementary ranges.
example (s : Set ℕ) :
    IsCompl (Set.range (Function.Embedding.subtype (· ∈ s)))
      (Set.range (Function.Embedding.subtype (· ∈ sᶜ))) := by
  simp only [Function.Embedding.coe_subtype, Subtype.range_coe]
  exact isCompl_compl

-- Cohen forcing on `ℕ` is the product of Cohen forcing on the even and on the odd coordinates.
noncomputable example : FinitePartialFunction (fun _ : ℕ => Bool) ≃o
    FinitePartialFunction (fun _ : {n : ℕ | Even n} => Bool) ×
      FinitePartialFunction fun _ : ↥{n : ℕ | Even n}ᶜ => Bool :=
  orderIsoProdOfIsCompl (f := .subtype _) (g := .subtype _) <| by
    simp only [Function.Embedding.coe_subtype, Subtype.range_coe]
    exact isCompl_compl

-- `{0 ↦ true, 1 ↦ false}` has the even part `{0 ↦ true}` and the odd part `{1 ↦ false}`.
example :
    let e := orderIsoProdOfIsCompl (β := fun _ : ℕ => Bool)
      (f := .subtype (· ∈ {n : ℕ | Even n})) (g := .subtype (· ∈ {n : ℕ | Even n}ᶜ)) <| by
        simp only [Function.Embedding.coe_subtype, Subtype.range_coe]
        exact isCompl_compl
    let p : FinitePartialFunction (fun _ : ℕ => Bool) :=
      ((∅ : FinitePartialFunction _).insert 0 true).insert 1 false
    (e p).1.lookup ⟨0, even_zero⟩ = some true ∧
      (e p).2.lookup ⟨1, Nat.not_even_one⟩ = some false := by
  simp [lookup_insert_of_ne]

-- Cohen forcing on a sum of coordinate types is the product of the Cohen forcings.
noncomputable example {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    FinitePartialFunction (fun _ : ι ⊕ κ => Bool) ≃o
      FinitePartialFunction (fun _ : ι => Bool) × FinitePartialFunction fun _ : κ => Bool :=
  orderIsoProdOfIsCompl (f := .inl) (g := .inr) Set.isCompl_range_inl_range_inr

-- The product of Cohen forcing on a set of coordinates and on its complement has the Knaster
-- property, transported from the Knaster property of `Fn(ℕ, 2)`.
example (s : Set ℕ) [DecidablePred (· ∈ s)] :
    IsKnaster
      (FinitePartialFunction (fun _ : s => Bool) × FinitePartialFunction fun _ : ↥sᶜ => Bool) := by
  refine (orderIsoProdOfIsCompl (β := fun _ : ℕ => Bool) (f := .subtype _) (g := .subtype _)
    ?_).isKnaster_iff.1 isKnaster
  simp only [Function.Embedding.coe_subtype, Subtype.range_coe]
  exact isCompl_compl
