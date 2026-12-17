/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Descriptive.Tree
public import TauCeti.Computability.TuringDegree
import TauCeti.Computability.Hierarchy.Basic

/-!
# Encodings of descriptive trees and infinite binary branches

This file defines encodings of descriptive trees `T : Descriptive.tree α` into `ℕ` via
`Encodable.encode` (`TauCeti.Computability.encodeTree`) and of
infinite binary branches `f : ℕ → Bool` into `Set ℕ` (`TauCeti.Computability.pathSet`), together
with the Turing-reducibility bridge
`TauCeti.Computability.computableIn_iff_turingReducible_pathSet`.

## Main definitions

* `TauCeti.Computability.encodeTree`: encode a descriptive tree as a subset of `ℕ`.
* `TauCeti.Computability.pathSet`: encode an infinite binary sequence `f : ℕ → Bool` as
  `{n | f n = true}`.

## Main results

* `TauCeti.Computability.mem_encodeTree`, `TauCeti.Computability.encode_mem_encodeTree_iff`,
  `TauCeti.Computability.mem_pathSet`: membership characterizations.
* `TauCeti.Computability.encodeTree_injective`, `TauCeti.Computability.pathSet_injective`:
  injectivity of the tree and path codings.
* `TauCeti.Computability.computableIn_iff_turingReducible_pathSet`: `f : ℕ → Bool` is
  `P`-computable if and only if `pathSet f` is Turing reducible to `P`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§2.8, 4.6.3.
-/

public section

namespace TauCeti.Computability

/-- Encode a descriptive tree `T : Descriptive.tree α` as a subset of `ℕ` via `Encodable.encode`.
-/
def encodeTree {α : Type*} [Encodable α] (T : Descriptive.tree α) : Set ℕ :=
  Encodable.encode '' (T : Set (List α))

/-- Code an infinite binary branch `f : ℕ → Bool` as `{n | f n = true}`. -/
def pathSet (f : ℕ → Bool) : Set ℕ :=
  {n | f n = true}

/-- Encoding descriptive trees into `Set ℕ` is injective. -/
theorem encodeTree_injective {α : Type*} [Encodable α] :
    Function.Injective (encodeTree (α := α)) :=
  (Set.image_injective.2 Encodable.encode_injective).comp SetLike.coe_injective

/-- Coding infinite binary branches as subsets of `ℕ` is injective. -/
theorem pathSet_injective : Function.Injective pathSet := fun _ _ h =>
  funext fun n => Bool.eq_iff_iff.2 (Set.ext_iff.1 h n)

/-- Membership in `encodeTree T` unfolds to image under `Encodable.encode`. -/
theorem mem_encodeTree {α : Type*} [Encodable α] {T : Descriptive.tree α} {n : ℕ} :
    n ∈ encodeTree T ↔ ∃ σ ∈ T, Encodable.encode σ = n :=
  Iff.rfl

/-- The code of a finite sequence lies in `encodeTree T` if and only if the sequence lies in `T`. -/
@[simp]
theorem encode_mem_encodeTree_iff {α : Type*} [Encodable α] {T : Descriptive.tree α}
    {σ : List α} : Encodable.encode σ ∈ encodeTree T ↔ σ ∈ T :=
  Encodable.encode_injective.mem_set_image

/-- Membership in `pathSet f` means `f n = true`. -/
@[simp]
theorem mem_pathSet {f : ℕ → Bool} {n : ℕ} : n ∈ pathSet f ↔ f n = true :=
  Iff.rfl

/-- A sequence `f : ℕ → Bool` is computable relative to `P` if and only if its coded set
`pathSet f` is Turing reducible to `P`. -/
theorem computableIn_iff_turingReducible_pathSet {P : Set ℕ} {f : ℕ → Bool} :
    ComputableIn {P.oracle} f ↔ TuringReducible (pathSet f).oracle P.oracle := by
  rw [← TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible,
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
  refine ⟨fun hf => ⟨f, hf, fun _ => mem_pathSet.symm⟩, ?_⟩
  rintro ⟨b, hb, hbf⟩
  have hbeq : b = f := funext fun n => Bool.eq_iff_iff.2 ((hbf n).trans mem_pathSet)
  exact hbeq ▸ hb

end TauCeti.Computability
