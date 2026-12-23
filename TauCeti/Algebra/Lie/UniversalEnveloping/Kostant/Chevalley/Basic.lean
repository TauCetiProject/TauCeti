/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Lie.Chevalley.BaseChange
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Form
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.CartanLattice

/-!
# The Kostant form over the full cocharacter lattice

Let `P` be a finite integral root pairing with a table `c` of Chevalley constants, and let `bY` be
an integral basis of the whole cocharacter lattice `Y`. This file records two facts on the Kostant
form of all root vectors and the Cartan vectors of `bY` that need no straightening.

## Main results

* `RootPairing.ChevalleyLieAlgebra.ringChoose_cartan_mem_kostantForm`: the form contains the
  binomial coefficients of the Cartan vector of every cocharacter.
* `RootPairing.ChevalleyLieAlgebra.span_kostantForm_root_cartan_eq_top`: the form spans the rational
  enveloping algebra.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.12.
-/

public section

namespace RootPairing.ChevalleyLieAlgebra

open Module Set TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance] TauCeti.moduleNNRat

variable {ι X Y J : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) (bY : Basis J ℤ Y)

local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)
local notation "E" => (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
local notation "H" => (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))
local notation "h[" y "]" => _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c y)

/-- The Kostant form over the full cocharacter lattice contains the binomial coefficients of the
Cartan vector of every cocharacter, not only of the members of the basis `bY`. -/
theorem ringChoose_cartan_mem_kostantForm (y : Y) (n : ℕ) :
    Ring.choose h[y] n ∈ kostantForm E H :=
  ringChoose_mem_kostantForm_of_mem_span _ _
    (fun j k ↦ tmul_cartan_lie_tmul_cartan c (bY j) (bY k))
    (tmul_cartan_mem_span_tmul_cartan_basis c bY y) n

/-- The Kostant form over the full cocharacter lattice spans the rational enveloping algebra. -/
theorem span_kostantForm_root_cartan_eq_top :
    Submodule.span ℚ (kostantForm E H : Set U) = ⊤ := by
  refine TauCeti.UniversalEnvelopingAlgebra.span_kostantForm_eq_top _ _ (top_unique ?_)
  have hspan := ((basis c bY).baseChange ℚ).span_eq
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, LieSubalgebra.top_toSubmodule, ← hspan]
  refine Submodule.span_le.2 (range_subset_iff.2 fun k ↦ LieSubalgebra.subset_lieSpan ?_)
  rcases k with j | i
  · exact .inr ⟨j, by simp⟩
  · exact .inl ⟨i, by simp⟩

end RootPairing.ChevalleyLieAlgebra
