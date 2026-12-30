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
an integral basis of the whole cocharacter lattice `Y`. This file records the facts on the Kostant
form of all root vectors and the Cartan vectors of `bY` that need no straightening, and defines the
ordered products of divided powers of root vectors.

## Main definitions and results

* `RootPairing.ChevalleyLieAlgebra.ringChoose_cartan_mem_kostantForm`: the form contains the
  binomial coefficients of the Cartan vector of every cocharacter.
* `RootPairing.ChevalleyLieAlgebra.kostantForm_root_cartan_eq`: the form does not depend on the
  basis `bY`.
* `RootPairing.ChevalleyLieAlgebra.span_kostantForm_root_cartan_eq_top`: the form spans the rational
  enveloping algebra.
* `RootPairing.ChevalleyLieAlgebra.rootMonomial`: the product of the divided powers of the root
  vectors along a finite sequence of roots.
* `RootPairing.ChevalleyLieAlgebra.rootMonomial_mem_kostantForm`: the form contains every root
  monomial.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.12.
-/

public section

namespace RootPairing.ChevalleyLieAlgebra

open Module Set TauCeti.Associative TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance] TauCeti.moduleNNRat

variable {ι X Y J : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) (bY : Basis J ℤ Y)

local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c)
local notation "E" => (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
local notation "H" => (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))
local notation "e[" i "]" => _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i)
local notation "h[" y "]" => _root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c y)

/-- The Kostant form over the full cocharacter lattice contains the binomial coefficients of the
Cartan vector of every cocharacter, not only of the members of the basis `bY`. -/
theorem ringChoose_cartan_mem_kostantForm (y : Y) (n : ℕ) :
    Ring.choose h[y] n ∈ kostantForm E H :=
  ringChoose_mem_kostantForm_of_mem_span _ _
    (fun j k ↦ tmul_cartan_lie_tmul_cartan c (bY j) (bY k))
    (tmul_cartan_mem_span_tmul_cartan_basis c bY y) n

/-- The Kostant form over the full cocharacter lattice does not depend on the integral basis of the
lattice. -/
theorem kostantForm_root_cartan_eq {J' : Type*} (bY' : Basis J' ℤ Y) :
    kostantForm E H = kostantForm E fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY' j) :=
  kostantForm_eq_of_cartan_span_eq _ _ _
    (fun i j ↦ tmul_cartan_lie_tmul_cartan c (bY i) (bY j))
    (le_antisymm
      (Submodule.span_le.2 <| range_subset_iff.2 fun j ↦
        tmul_cartan_mem_span_tmul_cartan_basis c bY' (bY j))
      (Submodule.span_le.2 <| range_subset_iff.2 fun j ↦
        tmul_cartan_mem_span_tmul_cartan_basis c bY (bY' j)))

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

/-! ### Root monomials -/

variable {m : ℕ}

/-- The **root monomial** of a sequence `t` of roots and a sequence `a` of exponents: the product
`e_{t 0}^{(a 0)} e_{t 1}^{(a 1)} ⋯` of the divided powers of the root vectors, in the order of the
sequence. For an enumeration `t` of the negative roots these are the ordered lowering monomials. -/
noncomputable def rootMonomial (t : Fin m → ι) (a : Fin m → ℕ) : U :=
  (List.ofFn fun k ↦ dividedPower (a k) e[t k]).prod

theorem rootMonomial_def (t : Fin m → ι) (a : Fin m → ℕ) :
    rootMonomial c t a = (List.ofFn fun k ↦ dividedPower (a k) e[t k]).prod :=
  (rfl)

/-- The root monomial with all exponents zero is `1`. -/
@[simp]
theorem rootMonomial_zero (t : Fin m → ι) : rootMonomial c t 0 = 1 := by
  simp [rootMonomial]

/-- The root monomial of the empty sequence is `1`. -/
@[simp]
theorem rootMonomial_empty (t : Fin 0 → ι) (a : Fin 0 → ℕ) : rootMonomial c t a = 1 := by
  simp [rootMonomial]

/-- A root monomial splits off its first factor. -/
theorem rootMonomial_succ (t : Fin (m + 1) → ι) (a : Fin (m + 1) → ℕ) :
    rootMonomial c t a =
      dividedPower (a 0) e[t 0] * rootMonomial c (fun k ↦ t k.succ) (fun k ↦ a k.succ) := by
  simp [rootMonomial, List.ofFn_succ]

/-- Every root monomial lies in the Kostant form. -/
theorem rootMonomial_mem_kostantForm (t : Fin m → ι) (a : Fin m → ℕ) :
    rootMonomial c t a ∈ kostantForm E H :=
  Subring.list_prod_mem _ fun _ hx ↦ by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact dividedPower_mem_kostantForm E H (t k) (a k)

end RootPairing.ChevalleyLieAlgebra
