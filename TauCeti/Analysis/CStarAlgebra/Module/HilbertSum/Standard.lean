/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.HilbertSum
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Self

/-!
# The standard Hilbert module of a C⋆-algebra

The *standard module* `H_A = ℓ²(ℕ, A)` of a C⋆-algebra `A` is the Hilbert direct sum
`TauCeti.standardModule A` of countably many copies of the right self-module of `A`: the sequences
`a : ℕ → A` for which `∑ n, star (a n) * a n` converges in the norm of `A`, with
`⟨a, b⟩_A = ∑' n, star (a n) * b n` (`TauCeti.standardModule.unop_inner`). It is the module that
absorbs every countably generated Hilbert module in Kasparov's stabilization theorem,
`TauCeti.Analysis.CStarAlgebra.Module.Stabilization`.

A countable Hilbert direct sum of countably generated modules is countably generated
(`CStarModule.IsCountablyGenerated.hilbertSum`). Consequently `H_A` is countably generated exactly
when `A` is σ-unital, that is, has a strictly positive element
(`TauCeti.standardModule.isCountablyGenerated_iff`). For a C⋆-algebra that is not σ-unital, such as
`K(H)` for a nonseparable Hilbert space `H`
(`CStarModule.not_exists_isStrictlyPositive_compactOperatorIdeal`), the standard module is not
countably generated.

## Main declarations

* `TauCeti.standardModule`: the standard module `H_A`.
* `TauCeti.standardModule.isCountablyGenerated_iff`: `H_A` is countably generated if and only if
  `A` is σ-unital.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

open MulOpposite TauCeti

namespace TauCeti

variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The **standard module** `H_A = ℓ²(ℕ, A)` of a C⋆-algebra `A`: the Hilbert direct sum of
countably many copies of the right self-module of `A`. Its elements are the sequences `a` for which
`∑ n, star (a n) * a n` converges in norm (`TauCeti.mem_standardModule_iff`), not those with
`∑ n, ‖a n‖ ^ 2 < ∞`. -/
noncomputable abbrev standardModule : Submodule ℂ (HilbertSumCarrier fun _ : ℕ ↦ A) :=
  hilbertSum Aᵐᵒᵖ fun _ : ℕ ↦ A

variable {A}

/-- A sequence `a` lies in the standard module exactly when `∑ n, star (a n) * a n` converges in
norm. -/
theorem mem_standardModule_iff {a : HilbertSumCarrier fun _ : ℕ ↦ A} :
    a ∈ standardModule A ↔
      Summable fun n ↦ star ((a : ℕ → A) n) * (a : ℕ → A) n := by
  rw [mem_hilbertSum_iff, ← summable_unop]
  simp

namespace standardModule

/-- For an element `a` of the standard module the series `∑ n, star (a n) * a n` converges. -/
theorem summable_star_mul_self (a : standardModule A) : Summable fun n ↦ star (a n) * a n :=
  mem_standardModule_iff.mp a.property

/-- The inner product of the standard module is `⟨a, b⟩_A = ∑' n, star (a n) * b n`. -/
theorem unop_inner (a b : standardModule A) :
    unop (inner Aᵐᵒᵖ a b) = ∑' n, star (a n) * b n := by
  rw [hilbertSum.inner_def, ← tsum_unop]
  simp

/-- The standard module `H_A` is countably generated if and only if `A` is σ-unital, that is, has a
strictly positive element. -/
theorem isCountablyGenerated_iff :
    CStarModule.IsCountablyGenerated Aᵐᵒᵖ (standardModule A) ↔
      ∃ a : A, CStarAlgebra.IsStrictlyPositive a := by
  rw [← CStarModule.isCountablyGenerated_self_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ .hilbertSum fun _ ↦ h⟩
  -- `A` is the image of `H_A` under a coordinate projection.
  let p := (hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) 0).adjoint
  refine h.of_denseRange p.toContinuousLinearMap (Function.Surjective.denseRange fun a ↦
    ⟨hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) 0 a, ?_⟩) p.map_smul_coeff
  simp [p]

end standardModule

end TauCeti
