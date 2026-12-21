/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Brace
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.BraceInsertion

/-!
# Multi-braces of Taylor maps

Let `M` carry an internal `ℤ`-grading `G`.  Following Getzler and Jones, the **multi-brace**
`F{g₁, …, gᵣ}` of Taylor maps `F, g₁, …, gᵣ : Tᶜ(M) → M` of the reduced tensor coalgebra (suspended
Hochschild cochains, when `M` is a suspension `sA`) is the sum over all ways of inserting
`g₁, …, gᵣ`, in this order, into disjoint blocks of consecutive inputs of `F`, each `gᵢ` carrying
the Koszul sign of passing the inputs before its block.  For one operation it is the brace
`F{g} = F ∘ D g` of `TauCeti.ReducedTensorWords.brace`, and for none it is `F`.

The insertions themselves are the endomorphism of words `TauCeti.TensorWords.braceInsertion G L`
of `TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.BraceInsertion`; inserting one operation is
its graded Taylor expansion, which identifies the one-operation multi-brace with the brace.  The
brace relation, expressing a multi-brace of a multi-brace as a signed sum of multi-braces, is in
`TauCeti.LinearAlgebra.TensorCoalgebra.MultiBrace.Relation`.

## Main definitions

* `TauCeti.ReducedTensorWords.multiBrace`: the multi-brace `F{g₁, …, gᵣ}`.

## Main results

* `TauCeti.ReducedTensorWords.multiBrace_nil` and `TauCeti.ReducedTensorWords.multiBrace_singleton`:
  `F{} = F` and `F{g}` is the brace.
* `TauCeti.ReducedTensorWords.multiBrace_comp_reducedProjection`: the multi-brace read on the
  positive-length part of a word of the coaugmented tensor coalgebra.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Illinois
  Journal of Mathematics 34 (1990), 256--283, Section 1.
* M. Gerstenhaber and A. A. Voronov, *Homotopy G-algebras and moduli space operad*,
  International Mathematics Research Notices 1995, no. 3, 141--153.
-/

public section

universe uR uM

namespace TauCeti

namespace ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- The **multi-brace** `F{g₁, …, gᵣ}` of Taylor maps of the reduced tensor coalgebra, for the list
`L = [(g₁, q₁), …, (gᵣ, qᵣ)]` of operations `gᵢ` with twist parameters `qᵢ`: on a word, the sum
over all ways of inserting `g₁, …, gᵣ` in this order into disjoint blocks of consecutive letters,
each `gᵢ` with the Koszul sign of passing the letters before its block, followed by `F`.  For
the empty list it is `F`, and for a single operation it is the brace `F{g}`. -/
noncomputable def multiBrace (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) : ReducedTensorWords R M →ₗ[R] M :=
  F ∘ₗ TensorWords.restrictReduced (TensorWords.braceInsertion G L)

theorem multiBrace_def (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G F L = F ∘ₗ TensorWords.restrictReduced (TensorWords.braceInsertion G L) :=
  (rfl)

/-- The multi-brace of `F`, read on the positive-length part of a word of the coaugmented tensor
coalgebra, is `F` read on the positive-length part of the inserted words. -/
theorem multiBrace_comp_reducedProjection (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G F L ∘ₗ TensorWords.reducedProjection R M =
      F ∘ₗ TensorWords.reducedProjection R M ∘ₗ TensorWords.braceInsertion G L := by
  refine LinearMap.ext fun w ↦ ?_
  conv_rhs => rw [← TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit R M w]
  simp [multiBrace_def, Algebra.algebraMap_eq_smul_one,
    TensorWords.reducedProjection_braceInsertion_one]

/-- The multi-brace with no operations is the Taylor map itself: `F{} = F`. -/
@[simp]
theorem multiBrace_nil (F : ReducedTensorWords R M →ₗ[R] M) : multiBrace G F [] = F :=
  LinearMap.ext fun w ↦ by simp [multiBrace_def]

/-- The multi-brace with one operation is the brace: `F{g} = TauCeti.ReducedTensorWords.brace`. -/
@[simp]
theorem multiBrace_singleton (F g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    multiBrace G F [(g, q)] = brace G F g q := by
  rw [multiBrace_def, TensorWords.restrictReduced_braceInsertion_singleton, brace_def]

/-- The multi-brace is additive in the outer Taylor map. -/
@[simp]
theorem multiBrace_add_left (F₁ F₂ : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G (F₁ + F₂) L = multiBrace G F₁ L + multiBrace G F₂ L :=
  LinearMap.add_comp _ _ _

/-- The multi-brace is `R`-linear in the outer Taylor map. -/
@[simp]
theorem multiBrace_smul_left (c : R) (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G (c • F) L = c • multiBrace G F L :=
  LinearMap.smul_comp _ _ _

/-- The multi-brace of the zero map vanishes. -/
@[simp]
theorem multiBrace_zero_left (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G 0 L = 0 :=
  LinearMap.zero_comp _

end ReducedTensorWords

end TauCeti
