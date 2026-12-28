/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic
public import TauCeti.Algebra.Module.Filtration.Factors

/-!
# Weyl filtrations

Let `U_k = k ⊗_A U_A` be the specialized integral form of a quantized enveloping algebra over a
field `k`, at any `q ∈ kˣ`. A `U_k`-module has a Weyl filtration if it has a finite filtration by
submodules whose factors are Weyl modules `Δ(λ) = k ⊗_A V_A(λ)` (`weylModule`) with `λ` dominant.
This file defines the notion and shows that it passes to isomorphic modules, extensions and finite
direct sums.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.HasWeylFiltration`: `M` has a finite filtration by
  `U_k`-submodules with factors `Δ(λ)`, `λ` dominant. No grading of `M` is required.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.hasWeylFiltration_weylModule`: `Δ(λ)` has one.
* `TauCeti.QuantizedEnvelopingAlgebra.HasWeylFiltration.of_exact`: an extension of modules with Weyl
  filtrations has a Weyl filtration.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {lam : X}

variable (D k) in
/-- **A Weyl filtration** of a `U_k`-module `M`: a finite filtration of `M` by `U_k`-submodules
whose factors are Weyl modules `Δ(λ)`, `λ` dominant. No grading is required of `M`. For the
description by chains see `Submodule.hasFiltrationFactors_iff_exists_chain`. -/
def HasWeylFiltration (M : Type*) [AddCommGroup M] [Module (IntegralFormBaseChange D k) M] :
    Prop :=
  ∃ s : Multiset {lam : X // D.IsDominant lam},
    (⊤ : Submodule (IntegralFormBaseChange D k) M).HasFiltrationFactors
      (fun lam : {lam : X // D.IsDominant lam} => weylModule D k lam.val) s

variable {M N Q : Type*} [AddCommGroup M] [Module (IntegralFormBaseChange D k) M]
  [AddCommGroup N] [Module (IntegralFormBaseChange D k) N]
  [AddCommGroup Q] [Module (IntegralFormBaseChange D k) Q]

/-- The defining property of a Weyl filtration. -/
theorem hasWeylFiltration_iff : HasWeylFiltration D k M ↔
    ∃ s : Multiset {lam : X // D.IsDominant lam},
      (⊤ : Submodule (IntegralFormBaseChange D k) M).HasFiltrationFactors
        (fun lam : {lam : X // D.IsDominant lam} => weylModule D k lam.val) s :=
  Iff.rfl

/-- The zero module has the empty Weyl filtration. -/
theorem hasWeylFiltration_of_subsingleton [Subsingleton M] : HasWeylFiltration D k M :=
  ⟨0, Submodule.hasFiltrationFactors_zero_iff.mpr (Subsingleton.elim _ _)⟩

variable (D k lam) in
/-- **`Δ(λ)` has a Weyl filtration**: `0 ⊆ Δ(λ)` for `λ` dominant, and the empty one otherwise,
since then `Δ(λ) = 0`. -/
theorem hasWeylFiltration_weylModule : HasWeylFiltration D k (weylModule D k lam) := by
  by_cases hlam : D.IsDominant lam
  · exact ⟨{⟨lam, hlam⟩}, (Submodule.hasFiltrationFactors_top_singleton_iff
      (V := fun mu : {mu : X // D.IsDominant mu} => weylModule D k mu.val)
      (i := ⟨lam, hlam⟩)).mpr ⟨LinearEquiv.refl (IntegralFormBaseChange D k) (weylModule D k lam)⟩⟩
  · have := subsingleton_weylModule_of_not_isDominant (k := k) hlam
    exact hasWeylFiltration_of_subsingleton

/-- **Extensions**: if `0 → N → M → Q → 0` is exact and `N` and `Q` have Weyl filtrations, then
so does `M`. -/
theorem HasWeylFiltration.of_exact (hN : HasWeylFiltration D k N) (hQ : HasWeylFiltration D k Q)
    {f : N →ₗ[IntegralFormBaseChange D k] M} {g : M →ₗ[IntegralFormBaseChange D k] Q}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    HasWeylFiltration D k M :=
  let ⟨_, hs⟩ := hN
  let ⟨_, ht⟩ := hQ
  ⟨_, .add_of_exact hf hg hfg hs ht⟩

/-- Weyl filtrations transport along `U_k`-linear isomorphisms. -/
theorem HasWeylFiltration.of_linearEquiv (h : HasWeylFiltration D k M)
    (e : M ≃ₗ[IntegralFormBaseChange D k] N) : HasWeylFiltration D k N :=
  let ⟨_, hs⟩ := h
  ⟨_, e.hasFiltrationFactors_top_iff.mp hs⟩

/-- **Extensions by a submodule**: if `N ⊆ M` and `M / N` have Weyl filtrations, so does `M`.
With `M / N ≅ Δ(λ)` (`hasWeylFiltration_weylModule`) this extends a Weyl filtration by one
step. -/
theorem HasWeylFiltration.of_submodule {P : Submodule (IntegralFormBaseChange D k) M}
    (hP : HasWeylFiltration D k P) (hQ : HasWeylFiltration D k (M ⧸ P)) :
    HasWeylFiltration D k M :=
  hP.of_exact hQ P.injective_subtype P.mkQ_surjective (LinearMap.exact_subtype_mkQ P)

/-- **Direct sums**: `M × N` has a Weyl filtration when `M` and `N` do. -/
theorem HasWeylFiltration.prod (hM : HasWeylFiltration D k M) (hN : HasWeylFiltration D k N) :
    HasWeylFiltration D k (M × N) :=
  let ⟨_, hs⟩ := hM
  let ⟨_, ht⟩ := hN
  ⟨_, hs.prod ht⟩

/-- **Finite direct sums**: `Π i, M i` has a Weyl filtration when every `M i` does, for a finite
index type. -/
theorem HasWeylFiltration.pi {ι' : Type*} [Finite ι'] {M : ι' → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (IntegralFormBaseChange D k) (M i)]
    (h : ∀ i, HasWeylFiltration D k (M i)) : HasWeylFiltration D k (∀ i, M i) := by
  cases nonempty_fintype ι'
  choose s hs using h
  exact ⟨_, .pi hs⟩

end TauCeti.QuantizedEnvelopingAlgebra
