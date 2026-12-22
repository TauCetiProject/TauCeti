/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt

/-!
# Integrality outside finitely many places and their conjugates

Let `E` be a CM field, `S` a finite set of finite places of `E`, and `T = S ∪ conj S`
(`NumberField.IsCMField.conjClosure S`). Any finite set of finite adeles of `E` is integral outside
`T` when `S` is large enough. The remaining conditions on such data are then conditions over the
product `E_T` of the completions at `T` (`NumberField.IsCMField.CompletionsAt E S`).

## Main results

* `NumberField.IsCMField.CompletionsAt.eventually_mem_sIntegralAdeles`: a finite adele is integral
  outside `S ∪ conj S` for all sufficiently large `S`.
* `NumberField.IsCMField.CompletionsAt.exists_forall_mem_sIntegralAdeles`: some `S` works for the
  elements of a finite subset of `Eˣ` and their inverses, a finite set of finite adeles, and an
  invertible matrix and its inverse.

## Attribution

Adapted from `New.Filling.eventually_mem_integralOff` and `New.Filling.exists_places_integralOff` in
`src/New/Spanning/MainTerm/FillingLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC). The
source states them for the data of a filling; here the adeles and the matrix are arbitrary.
-/

public section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  NumberField.IsCMField TauCeti
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {S : Finset (HeightOneSpectrum (𝓞 E))}

/-- A finite adele is integral outside `S ∪ conj S` for all sufficiently large finite sets `S` of
finite places. -/
theorem eventually_mem_sIntegralAdeles (a : 𝔸ᶠ[E]) :
    ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 E)) in atTop,
      a ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_mem_sIntegralAdeles a
  filter_upwards [eventually_ge_atTop S₀] with S hS
  exact sIntegralAdeles_mono (𝓞 E) E
    ((Finset.coe_subset.2 hS).trans Set.subset_union_left) hS₀

/-- **Finitely many data are integral outside finitely many places.** Let `T₀` be a finite set of
nonzero elements of `E`, `A` a finite set of finite adeles, and `b` an invertible matrix over the
finite adeles. There is a finite set `S` of finite places such that, outside `T = S ∪ conj S`, the
elements of `T₀` and their inverses, the elements of `A`, and the entries of `b` and of `b⁻¹` are
integral. -/
theorem exists_forall_mem_sIntegralAdeles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T₀ : Finset Eˣ) (A : Finset 𝔸ᶠ[E]) (b : GL ι 𝔸ᶠ[E]) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 E)),
      (∀ t ∈ T₀, algebraMap E 𝔸ᶠ[E] t ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) ∧
        algebraMap E 𝔸ᶠ[E] ↑t⁻¹ ∈ sIntegralAdeles (𝓞 E) E (conjClosure S)) ∧
      (∀ a ∈ A, a ∈ sIntegralAdeles (𝓞 E) E (conjClosure S)) ∧
      ∀ i j, b.val i j ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) ∧
        b⁻¹.val i j ∈ sIntegralAdeles (𝓞 E) E (conjClosure S) := by
  refine Eventually.exists (f := atTop) ?_
  simp only [eventually_and, eventually_all, eventually_all_finset, eventually_mem_sIntegralAdeles,
    implies_true, and_self]

end NumberField.IsCMField.CompletionsAt
