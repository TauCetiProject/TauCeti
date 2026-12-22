/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Kernel
public import TauCeti.RingTheory.GradedAlgebra.Generators
public import TauCeti.RingTheory.GradedAlgebra.Rescale

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The root-lattice grading of the Serre presentation

Let `D` be a symmetrizable Cartan datum and `q` an element of a field `K`. The algebra
`T / I_S = TauCeti.HalfSerre D q` presented by the simple generators `θᵢ` and the quantum Serre
relations is graded by `Q⁺ = ι →₀ ℕ`, with `θᵢ` of degree `αᵢ`: the piece of degree `ν` is spanned
by the words in the `θᵢ` of multidegree `ν` (`TauCeti.halfSerreGradedPiece`).

Each piece is finite-dimensional, since only finitely many words have a given multidegree, and the
piece of degree `0` is the line `K · 1`, nonzero because `T / I_S` is nontrivial.
The pieces multiply according to the grading, and they form an internal direct sum for every `q`:
each quantum Serre relation is homogeneous, of multidegree `(1 - aᵢⱼ) αᵢ + αⱼ`, so the algebra map
sending `θᵢ` to its own summand of `⨁ ν, halfSerreGradedPiece D q ν` is well defined.
The same homogeneity argument gives the grading for arbitrary power coefficients over a
commutative ring.

## Main definitions

* `TauCeti.SerrePresentation.gradedPiece D c ν`: the span of the words of multidegree `ν` in the
  Serre presentation with power coefficients `c` over a commutative ring `R`.
* `TauCeti.halfSerreGradedPiece D q ν`: the span of the words of multidegree `ν` in `T / I_S`.

## Main results

* `TauCeti.iSup_halfSerreGradedPiece`: the pieces span `T / I_S`.
* `TauCeti.isInternal_halfSerreGradedPiece`: they form an internal direct sum, for every `q`.
* `TauCeti.SerrePresentation.isInternal_gradedPiece`: the pieces of the Serre presentation over
  `R` form an internal direct sum.
* Each `TauCeti.SerrePresentation.gradedPiece D c ν` is a finite `R`-module (instance).
* `TauCeti.halfSerreGradedPiece_zero`, `TauCeti.finrank_halfSerreGradedPiece_zero`: the piece of
  degree `0` is `K · 1`, of dimension one.
* `TauCeti.serreSum_mem_wordSpan`: the degree of the quantum Serre element of the free algebra.

The finiteness and the degree-`0` piece are instances of the general facts
`TauCeti.GradedAlgebra.finite_wordSpan_single` and `TauCeti.GradedAlgebra.wordSpan_single_zero`
about word spans for the multidegree grading.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2 and §3.1.
-/

public section

open scoped DirectSum

noncomputable section

namespace TauCeti

open FreeAlgebra

namespace SerrePresentation

open QuantizedEnvelopingAlgebra _root_.DirectSum

variable {I X Y R : Type*} [AddCommGroup X] [AddCommGroup Y] [CommRing R]
variable (D : CartanDatum I X Y) (c : I → ℕ → R)

/-- The span of the simple-generator words of multidegree `ν` in the Serre presentation. -/
abbrev gradedPiece (ν : I →₀ ℕ) : Submodule R (HalfSerre D c) :=
  GradedAlgebra.wordSpan R (generator D c) (fun i => Finsupp.single i 1) ν

instance : SetLike.GradedMonoid (gradedPiece D c) :=
  GradedAlgebra.wordSpan_gradedMonoid _ _

/-- A simple generator has the multidegree of its simple root. -/
theorem generator_mem_gradedPiece (i : I) :
    generator D c i ∈ gradedPiece D c (Finsupp.single i 1) :=
  GradedAlgebra.mem_wordSpan_self _ _ i

/-- The graded pieces span the Serre presentation. -/
theorem iSup_gradedPiece : ⨆ ν, gradedPiece D c ν = ⊤ := by
  unfold gradedPiece
  rw [GradedAlgebra.iSup_wordSpan, adjoin_range_generator, Algebra.top_toSubmodule]

/-- Each multidegree piece of the Serre presentation is finitely generated. -/
instance (ν : I →₀ ℕ) : Module.Finite R (gradedPiece D c ν) :=
  GradedAlgebra.finite_wordSpan_single R _ ν

/-- The homogeneous Serre relations allow each generator to be sent to its own summand. -/
private def decompose [DecidableEq I] : HalfSerre D c →ₐ[R] ⨁ ν, gradedPiece D c ν :=
  lift D c (fun i => of (fun ν => gradedPiece D c ν) (Finsupp.single i 1)
    ⟨generator D c i, generator_mem_gradedPiece D c i⟩) fun i j hij => by
      rw [serreSumWithCoefficients_of]
      exact of_mk_eq_zero _ _ (serreSumWithCoefficients_generator D c hij)

/-- The multidegree pieces of the Serre presentation form an internal direct sum. -/
theorem isInternal_gradedPiece [DecidableEq I] : IsInternal (gradedPiece D c) := by
  refine GradedAlgebra.isInternal_wordSpan_of_algHom _ _ (decompose D c) ?_ ?_
  · apply algHom_ext
    intro i
    simp [decompose]
  · intro i
    simp only [decompose, lift_generator]
    exact of_mem_summand (R := R) _ _

/-- The Serre presentation is graded by the positive root degree monoid. -/
instance [DecidableEq I] : GradedAlgebra (gradedPiece D c) :=
  (isInternal_gradedPiece D c).gradedAlgebra

end SerrePresentation

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

/-- The piece of multidegree `ν ∈ Q⁺ = I →₀ ℕ` of `T / I_S`: the span of the words
`θᵢ₁ ⋯ θᵢₙ` with `αᵢ₁ + ⋯ + αᵢₙ = ν`. -/
abbrev halfSerreGradedPiece (ν : I →₀ ℕ) : Submodule K (HalfSerre D q) :=
  SerrePresentation.gradedPiece D (QuantizedEnvelopingAlgebra.serreCoefficients D q) ν

/-- A simple generator lies in the multidegree of its simple root. -/
theorem halfSerreGenerator_mem_halfSerreGradedPiece (i : I) :
    halfSerreGenerator D q i ∈ halfSerreGradedPiece D q (Finsupp.single i 1) :=
  SerrePresentation.generator_mem_gradedPiece D (QuantizedEnvelopingAlgebra.serreCoefficients D q) i

/-- The graded pieces span `T / I_S`. -/
theorem iSup_halfSerreGradedPiece : ⨆ ν, halfSerreGradedPiece D q ν = ⊤ :=
  SerrePresentation.iSup_gradedPiece D (QuantizedEnvelopingAlgebra.serreCoefficients D q)

/-- The piece of degree `0` of `T / I_S` is the line `K · 1`. -/
theorem halfSerreGradedPiece_zero : halfSerreGradedPiece D q 0 = K ∙ 1 :=
  GradedAlgebra.wordSpan_single_zero K _

/-- The piece of degree `0` of `T / I_S` is one-dimensional. -/
theorem finrank_halfSerreGradedPiece_zero : Module.finrank K (halfSerreGradedPiece D q 0) = 1 := by
  rw [halfSerreGradedPiece_zero, finrank_span_singleton one_ne_zero]

/-- The augmentation kills every homogeneous element of nonzero multidegree. -/
theorem halfSerreAugmentation_eq_zero_of_mem {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q ν) : halfSerreAugmentation D q x = 0 := by
  exact (halfSerreAugmentation D q).eq_zero_of_mem_wordSpan
    (e := halfSerreGenerator D q) (by simp) hν hx

/-- The quantum Serre element of the free algebra for `(i, j)` has degree `(1 - aᵢⱼ)αᵢ + αⱼ`, where
`1 - aᵢⱼ` is the natural number `D.serreLength i j`, which is zero for `i = j`. -/
theorem serreSum_mem_wordSpan (i j : I) :
    QuantizedEnvelopingAlgebra.serreSum D q (FreeAlgebra.ι K) i j ∈
      GradedAlgebra.wordSpan K (FreeAlgebra.ι K) (fun i => Finsupp.single i 1)
        (D.serreLength i j • Finsupp.single i 1 + Finsupp.single j 1) := by
  rw [QuantizedEnvelopingAlgebra.serreSum_eq_serreSumWithCoefficients]
  exact QuantizedEnvelopingAlgebra.serreSumWithCoefficients_mem_graded D _
    (GradedAlgebra.mem_wordSpan_self (FreeAlgebra.ι K) (fun i => Finsupp.single i 1) i)
    (GradedAlgebra.mem_wordSpan_self (FreeAlgebra.ι K) (fun i => Finsupp.single i 1) j)

/-! ### The pieces form a direct sum -/

section DirectSum

open _root_.DirectSum

variable [DecidableEq I]

/-- **The grading of `T / I_S`.** For every `q`, the pieces `halfSerreGradedPiece D q ν`,
`ν ∈ Q⁺`, form an internal direct sum decomposition of `T / I_S`: the quantum Serre relations are
homogeneous, so the multidegree grading of the free algebra descends. -/
theorem isInternal_halfSerreGradedPiece : IsInternal (halfSerreGradedPiece D q) :=
  SerrePresentation.isInternal_gradedPiece D (QuantizedEnvelopingAlgebra.serreCoefficients D q)

/-- Rescaling by a character of the multidegree acts on the simple generators by the
values of the character on their degrees. -/
theorem rescale_halfSerreGradedPiece (φ : AddChar (I →₀ ℕ) K) :
    (GradedAlgebra.rescale (halfSerreGradedPiece D q) φ).toAlgHom =
      halfSerreScale D q (fun i => φ (Finsupp.single i 1)) := by
  apply halfSerre_algHom_ext
  intro i
  rw [halfSerreScale_generator, GradedAlgHom.coe_toAlgHom,
    GradedAlgebra.rescale_of_mem _ _ (halfSerreGenerator_mem_halfSerreGradedPiece D q i)]

end DirectSum

end TauCeti
