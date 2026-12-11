/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Kernel
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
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

## Main definitions

* `TauCeti.halfSerreGradedPiece D q ν`: the span of the words of multidegree `ν` in `T / I_S`.

## Main results

* `TauCeti.iSup_halfSerreGradedPiece`: the pieces span `T / I_S`.
* `TauCeti.isInternal_halfSerreGradedPiece`: they form an internal direct sum, for every `q`.
* `TauCeti.instFiniteDimensionalHalfSerreGradedPiece`: each piece is finite-dimensional.
* `TauCeti.halfSerreGradedPiece_zero`, `TauCeti.finrank_halfSerreGradedPiece_zero`: the piece of
  degree `0` is `K · 1`, of dimension one.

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

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

/-- The piece of multidegree `ν ∈ Q⁺ = I →₀ ℕ` of `T / I_S`: the span of the words
`θᵢ₁ ⋯ θᵢₙ` with `αᵢ₁ + ⋯ + αᵢₙ = ν`. -/
abbrev halfSerreGradedPiece (ν : I →₀ ℕ) : Submodule K (HalfSerre D q) :=
  GradedAlgebra.wordSpan K (halfSerreGenerator D q) (fun i => Finsupp.single i 1) ν

instance : SetLike.GradedMonoid (halfSerreGradedPiece D q) :=
  GradedAlgebra.wordSpan_gradedMonoid _ _

theorem halfSerreGenerator_mem_halfSerreGradedPiece (i : I) :
    halfSerreGenerator D q i ∈ halfSerreGradedPiece D q (Finsupp.single i 1) :=
  GradedAlgebra.mem_wordSpan_self _ _ i

/-- The graded pieces span `T / I_S`. -/
theorem iSup_halfSerreGradedPiece : ⨆ ν, halfSerreGradedPiece D q ν = ⊤ := by
  unfold halfSerreGradedPiece
  rw [GradedAlgebra.iSup_wordSpan, adjoin_range_halfSerreGenerator, Algebra.top_toSubmodule]

instance instFiniteDimensionalHalfSerreGradedPiece (ν : I →₀ ℕ) :
    FiniteDimensional K (halfSerreGradedPiece D q ν) :=
  GradedAlgebra.finite_wordSpan_single K _ ν

/-- The piece of degree `0` of `T / I_S` is the line `K · 1`. -/
theorem halfSerreGradedPiece_zero : halfSerreGradedPiece D q 0 = K ∙ 1 :=
  GradedAlgebra.wordSpan_single_zero K _

/-- The piece of degree `0` of `T / I_S` is one-dimensional. -/
theorem finrank_halfSerreGradedPiece_zero : Module.finrank K (halfSerreGradedPiece D q 0) = 1 := by
  rw [halfSerreGradedPiece_zero, finrank_span_singleton one_ne_zero]

/-- The augmentation kills every homogeneous element of nonzero multidegree. -/
theorem halfSerreAugmentation_eq_zero_of_mem {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q ν) : halfSerreAugmentation D q x = 0 := by
  have hker : halfSerreGradedPiece D q ν ≤ LinearMap.ker (halfSerreAugmentation D q).toLinearMap :=
    (GradedAlgebra.wordSpan_le_iff ν _).2 fun l hl => by
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      cases l with
      | nil => exact (hν (by simpa using hl.symm)).elim
      | cons i l => simp
  exact hker hx

/-! ### The pieces form a direct sum -/

section DirectSum

open _root_.DirectSum

variable [DecidableEq I]

/-- The decomposition of `T / I_S` into its graded pieces: the algebra map to
`⨁ ν, halfSerreGradedPiece D q ν` sending `θᵢ` to its own summand. The quantum Serre relations
hold there because each Serre element is homogeneous. -/
private def halfSerreDecompose : HalfSerre D q →ₐ[K] ⨁ ν, halfSerreGradedPiece D q ν :=
  halfSerreLift D q
    (fun i => of (fun ν => halfSerreGradedPiece D q ν) (Finsupp.single i 1)
      ⟨halfSerreGenerator D q i, halfSerreGenerator_mem_halfSerreGradedPiece D q i⟩)
    fun i j hij => by
      rw [QuantizedEnvelopingAlgebra.serreSum_of]
      exact DirectSum.of_mk_eq_zero _ _ (serreSum_halfSerreGenerator D q hij)

/-- **The grading of `T / I_S`.** For every `q`, the pieces `halfSerreGradedPiece D q ν`,
`ν ∈ Q⁺`, form an internal direct sum decomposition of `T / I_S`: the quantum Serre relations are
homogeneous, so the multidegree grading of the free algebra descends. -/
theorem isInternal_halfSerreGradedPiece : IsInternal (halfSerreGradedPiece D q) :=
  GradedAlgebra.isInternal_wordSpan_of_algHom _ _ (halfSerreDecompose D q)
    (by ext i; simp [halfSerreDecompose])
    fun i => by
      simp only [halfSerreDecompose, halfSerreLift_generator]
      exact of_mem_summand (R := K) _ _

/-- `T / I_S` is graded by `Q⁺ = I →₀ ℕ`. -/
instance : GradedAlgebra (halfSerreGradedPiece D q) :=
  (isInternal_halfSerreGradedPiece D q).gradedAlgebra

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
