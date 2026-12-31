/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Quotients

/-!
# First-order quotient structures from invariant graphs

Given a setoid `s` on a type `D`, `s`-invariant relation predicates, and `s`-invariant function
graphs that are total on `D` and single-valued modulo `s`, this file constructs the induced
`L`-structure `Setoid.structureOfInvariantGraphs` on `Quotient s` without choosing definable
representatives.

This adapts Aaron Anderson's `FirstOrder.Language.Prestructure` and
`FirstOrder.Language.quotientStructure` (together with `relMap_quotient_mk'` and
`funMap_quotient_mk'`) from total operations on `D` to total, single-valued, `s`-invariant
function graphs on `D`.

## Main definitions

* `Setoid.structureOfInvariantGraphs`: the `L`-structure on `Quotient s` induced by `s`-invariant
  relation predicates and total, single-valued, `s`-invariant function graphs.

## Main results

* `Setoid.relMap_structureOfInvariantGraphs_mk`: evaluation of relation symbols on quotient classes.
* `Setoid.funMap_structureOfInvariantGraphs_mk_iff`: characterization of function symbols on
  quotient classes via the supplying graph.

## References

* Aaron Anderson, `Mathlib.ModelTheory.Quotients` (`FirstOrder.Language.Prestructure`,
  `FirstOrder.Language.quotientStructure`, `FirstOrder.Language.relMap_quotient_mk'`,
  `FirstOrder.Language.funMap_quotient_mk'`).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace Setoid

section InvariantGraphs

variable {L : Language.{u, v}} {D : Type w} (s : Setoid D)
  (relRep : ∀ {n : ℕ}, L.Relations n → (Fin n → D) → Prop)
  (hrel_congr : ∀ {n : ℕ} (R : L.Relations n) (x y : Fin n → D),
    (∀ i, s.r (x i) (y i)) → relRep R x = relRep R y)
  (funRep : ∀ {n : ℕ}, L.Functions n → (Fin n → D) → D → Prop)
  (hfun_congr : ∀ {n : ℕ} (f : L.Functions n) (x₁ x₂ : Fin n → D) (y₁ y₂ : D),
    (∀ i, s.r (x₁ i) (x₂ i)) → s.r y₁ y₂ → (funRep f x₁ y₁ ↔ funRep f x₂ y₂))
  (hfun_tot : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → D), ∃ y, funRep f x y)
  (hfun_uniq : ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → D) (y₁ y₂ : D),
    funRep f x y₁ → funRep f x y₂ → s.r y₁ y₂)

/-- The `Language.Prestructure` built from `s`-invariant relation predicates and total,
single-valued, `s`-invariant function graphs, adapting Aaron Anderson's
`FirstOrder.Language.Prestructure`. -/
@[instance_reducible]
private noncomputable def prestructureOfInvariantGraphs : L.Prestructure s where
  toStructure :=
    { RelMap := fun R x => relRep R x
      funMap := fun f x => Classical.choose (hfun_tot f x) }
  fun_equiv := fun {_ f} x₁ x₂ hx =>
    hfun_uniq f x₁ _ _ (Classical.choose_spec (hfun_tot f x₁))
      ((hfun_congr f x₁ x₂ _ _ hx (s.refl _)).2 (Classical.choose_spec (hfun_tot f x₂)))
  rel_equiv := fun {_ R} x y h => hrel_congr R x y h

/-- Given a setoid `s` on `D`, `s`-invariant relation predicates, and `s`-invariant function
graphs that are total on `D` and single-valued modulo `s`, construct the induced `L`-structure on
`Quotient s` without choosing definable representatives.

Adapted from Aaron Anderson's `FirstOrder.Language.quotientStructure` in
`Mathlib.ModelTheory.Quotients`. -/
@[instance_reducible]
noncomputable def structureOfInvariantGraphs : L.Structure (Quotient s) :=
  letI : L.Prestructure s :=
    prestructureOfInvariantGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
  Language.quotientStructure

/-- Evaluation of relation symbols in `structureOfInvariantGraphs` on quotient classes, adapted
from Aaron Anderson's `FirstOrder.Language.relMap_quotient_mk'`. -/
@[simp]
theorem relMap_structureOfInvariantGraphs_mk {n : ℕ} (R : L.Relations n) (x : Fin n → D) :
    @Structure.RelMap L (Quotient s)
      (structureOfInvariantGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq)
      n R (fun i => Quotient.mk s (x i)) ↔ relRep R x := by
  let : L.Prestructure s :=
    prestructureOfInvariantGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
  exact relMap_quotient_mk' s R x

/-- Evaluation of function symbols in `structureOfInvariantGraphs` is characterized by `funRep`,
adapted from Aaron Anderson's `FirstOrder.Language.funMap_quotient_mk'`. -/
@[simp]
theorem funMap_structureOfInvariantGraphs_mk_iff {n : ℕ} (f : L.Functions n)
    (x : Fin n → D) (y : D) :
    @Structure.funMap L (Quotient s)
      (structureOfInvariantGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq)
      n f (fun i => Quotient.mk s (x i)) = Quotient.mk s y ↔ funRep f x y := by
  let : L.Prestructure s :=
    prestructureOfInvariantGraphs s relRep hrel_congr funRep hfun_congr hfun_tot hfun_uniq
  rw [funMap_quotient_mk' s f x, Quotient.eq]
  have hspec := Classical.choose_spec (hfun_tot f x)
  exact ⟨fun hr => (hfun_congr f x x _ y (fun i => s.refl (x i)) hr).1 hspec,
    fun hy => hfun_uniq f x _ y hspec hy⟩

end InvariantGraphs

end Setoid
