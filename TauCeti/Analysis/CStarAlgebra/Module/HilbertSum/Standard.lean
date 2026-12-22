/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Self
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum

/-!
# The standard Hilbert module of a C⋆-algebra

The *standard module* `H_A = ℓ²(ℕ, A)` of a C⋆-algebra `A` is the Hilbert direct sum
`TauCeti.standardModule A` of countably many copies of the right self-module of `A`: the sequences
`a : ℕ → A` for which `∑ n, star (a n) * a n` converges in the norm of `A`, with
`⟨a, b⟩_A = ∑' n, star (a n) * b n` (`TauCeti.standardModule.unop_inner`). It is the module that
absorbs every countably generated Hilbert module in Kasparov's stabilization theorem,
`TauCeti.Analysis.CStarAlgebra.Module.Stabilization`.

A countable Hilbert direct sum of countably generated modules is countably generated
(`CStarModule.IsCountablyGenerated.hilbertSum`), and so is an orthogonally complemented submodule
of a countably generated module
(`CStarModule.IsCountablyGenerated.of_isOrthogonallyComplemented`). Consequently `H_A` is countably
generated exactly when `A` is σ-unital, that is, has a strictly positive element
(`TauCeti.standardModule.isCountablyGenerated_iff`). The standard module of a general C⋆-algebra is
not countably generated.

## Main declarations

* `TauCeti.standardModule`: the standard module `H_A`.
* `TauCeti.hilbertSum.eq_top_of_isClosed`: a closed subspace of a Hilbert direct sum that contains
  every summand is everything.
* `CStarModule.IsCountablyGenerated.hilbertSum`,
  `CStarModule.IsCountablyGenerated.of_isOrthogonallyComplemented`: permanence of countable
  generation.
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

section HilbertSum

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

/-- A norm-closed subspace of the Hilbert direct sum that contains the image of every summand is
the whole module. -/
theorem hilbertSum.eq_top_of_isClosed [DecidableEq ι] {N : Submodule ℂ (hilbertSum A E)}
    (hN : IsClosed (N : Set (hilbertSum A E))) (h : ∀ i x, hilbertSum.single A E i x ∈ N) :
    N = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ hN.mem_of_tendsto (hilbertSum.hasSum_single x)
    (Filter.Eventually.of_forall fun _ ↦ N.sum_mem fun i _ ↦ h i (x i))

/-- A countable Hilbert direct sum of countably generated Hilbert C⋆-modules is countably
generated. -/
theorem _root_.CStarModule.IsCountablyGenerated.hilbertSum [Countable ι]
    (h : ∀ i, CStarModule.IsCountablyGenerated A (E i)) :
    CStarModule.IsCountablyGenerated A (hilbertSum A E) := by
  classical
  choose s hs hd using fun i ↦ CStarModule.isCountablyGenerated_iff.mp (h i)
  refine CStarModule.isCountablyGenerated_of_topologicalClosure_eq_top
    (s := ⋃ i, hilbertSum.single A E i '' s i)
    (Set.countable_iUnion fun i ↦ (hs i).image _) ?_
  refine hilbertSum.eq_top_of_isClosed (Submodule.isClosed_topologicalClosure _) fun i x ↦ ?_
  -- The vectors sent into the closed span by the inclusion form a closed subspace of `E i`
  -- containing the generated one, which is dense.
  refine (hd i).induction (P := fun x ↦ hilbertSum.single A E i x ∈ Submodule.topologicalClosure _)
    (fun z hz ↦ Submodule.le_topologicalClosure _ ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage (hilbertSum.single A E i).continuous) x
  refine Submodule.span_induction (fun z ⟨a, y, hy, hz⟩ ↦ ?_) ?_ (fun _ _ _ _ h₁ h₂ ↦ ?_)
    (fun c _ _ h₁ ↦ ?_) hz
  · refine Submodule.subset_span ⟨a, _, Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩, ?_⟩
    rw [← hz, AdjointableMap.map_smul_coeff]
  · simp
  · rw [map_add]
    exact add_mem h₁ h₂
  · rw [map_smul]
    exact Submodule.smul_mem _ c h₁

end HilbertSum

/-- An orthogonally complemented submodule of a countably generated Hilbert C⋆-module is countably
generated, by the projections of the generators. -/
theorem _root_.CStarModule.IsCountablyGenerated.of_isOrthogonallyComplemented {A E : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SMul A E] [CStarModule A E] (h : CStarModule.IsCountablyGenerated A E)
    {F : CStarSubmodule A E} (hF : F.IsOrthogonallyComplemented) :
    CStarModule.IsCountablyGenerated A F :=
  h.of_denseRange hF.orthogonalProjectionOnto
    (Function.LeftInverse.surjective hF.orthogonalProjectionOnto_apply_self).denseRange
    hF.orthogonalProjectionOnto_smul_coeff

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
