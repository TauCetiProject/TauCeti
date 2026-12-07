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

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.BigOperators.ZPow

/-!
# The root-lattice grading of the Serre presentation

Let `D` be a symmetrizable Cartan datum and `q` an element of a field `K`. The algebra
`T / I_S = TauCeti.HalfSerre D q` presented by the simple generators `θᵢ` and the quantum Serre
relations is graded by `Q⁺ = ι →₀ ℕ`, with `θᵢ` of degree `αᵢ`: the piece of degree `ν` is spanned
by the words in the `θᵢ` of multidegree `ν` (`TauCeti.halfSerreGradedPiece`).

Each piece is finite-dimensional, since only finitely many words have a given multidegree, and the
piece of degree `0` is the line `K · 1`, nonzero because `T / I_S` is nontrivial.
The piece of degree `αᵢ` is `K · θᵢ`. Diagonal scaling by `c : ι → K` acts on the piece of degree
`ν` by the scalar `∏ⱼ cⱼ ^ νⱼ`. For the simple-root scaling at `i` with `qᵢ ≠ 0`, this scalar is
`qᵢ ^ ⟨hᵢ, ν⟩`, where `qᵢ = q ^ D.symmetrizer i`.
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
* `TauCeti.halfSerreGradedPiece_single`: the piece of degree `αᵢ` is `K · θᵢ`.
* `TauCeti.halfSerreScale_of_mem_gradedPiece`: diagonal scaling acts on each piece by the monomial
  of its multidegree.
* `TauCeti.proj_halfSerreScale`: diagonal scaling multiplies each homogeneous component by the
  monomial of its multidegree.
* `TauCeti.halfSerreScale_cartanBraiding_of_mem_gradedPiece`: for `qᵢ ≠ 0`, simple-root scaling
  acts by the power of `qᵢ` given by the simple coroot pairing.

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

/-- The piece of simple-root degree `i` is the line spanned by the Serre generator at `i`. -/
theorem halfSerreGradedPiece_single (i : I) :
    halfSerreGradedPiece D q (Finsupp.single i 1) = K ∙ halfSerreGenerator D q i :=
  GradedAlgebra.wordSpan_single_one K _ i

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

end DirectSum

/-! ### Diagonal scaling -/

private theorem exists_rescale_eq_halfSerreScale [DecidableEq I] (c : I → K) :
    ∃ χ : AddChar (I →₀ ℕ) K, (∀ ν, χ ν = ν.prod fun j n => c j ^ n) ∧
      (GradedAlgebra.rescale (halfSerreGradedPiece D q) χ).toAlgHom = halfSerreScale D q c := by
  let χ : AddChar (I →₀ ℕ) K :=
    { toFun := fun ν => ν.prod fun j n => c j ^ n
      map_zero_eq_one' := Finsupp.prod_zero_index
      map_add_eq_mul' _ _ :=
        Finsupp.prod_add_index' (fun j => pow_zero (c j)) (fun j => pow_add (c j)) }
  refine ⟨χ, fun _ => rfl, ?_⟩
  apply halfSerre_algHom_ext
  intro i
  simpa [χ] using
    GradedAlgebra.rescale_of_mem (halfSerreGradedPiece D q) χ
      (halfSerreGenerator_mem_halfSerreGradedPiece D q i)

/-- Diagonal scaling acts on the piece of degree `ν` by the monomial with exponents `ν`. -/
theorem halfSerreScale_of_mem_gradedPiece (c : I → K) {ν : I →₀ ℕ} {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q ν) :
    halfSerreScale D q c x = (ν.prod fun j n => c j ^ n) • x := by
  classical
  obtain ⟨χ, hχ, hscale⟩ := exists_rescale_eq_halfSerreScale D q c
  rw [← hscale, GradedAlgHom.coe_toAlgHom, GradedAlgebra.rescale_of_mem _ _ hx, hχ]

/-- The degree-`ν` component of a diagonally scaled element is multiplied by the monomial
with exponents `ν`. -/
theorem proj_halfSerreScale [DecidableEq I] (c : I → K) (ν : I →₀ ℕ) (x : HalfSerre D q) :
    GradedAlgebra.proj (halfSerreGradedPiece D q) ν (halfSerreScale D q c x) =
      (ν.prod fun j n => c j ^ n) • GradedAlgebra.proj (halfSerreGradedPiece D q) ν x := by
  obtain ⟨χ, hχ, hscale⟩ := exists_rescale_eq_halfSerreScale D q c
  rw [← hscale, GradedAlgHom.coe_toAlgHom, _root_.GradedAlgebra.proj_apply,
    _root_.GradedAlgebra.proj_apply, GradedAlgebra.decompose_rescale, Submodule.coe_smul, hχ]

/-- The simple-root scaling on degree `ν` is the power of `qᵢ` given by the pairing of `ν`
with the simple coroot `hᵢ`. -/
theorem halfSerreScale_cartanBraiding_of_mem_gradedPiece (i : I)
    (ht : q ^ D.symmetrizer i ≠ 0) {ν : I →₀ ℕ} {x : HalfSerre D q}
    (hx : x ∈ halfSerreGradedPiece D q ν) :
    halfSerreScale D q (cartanBraiding D q i) x =
      (q ^ D.symmetrizer i) ^ (Finsupp.weight (D.cartan i) ν) • x := by
  rw [halfSerreScale_of_mem_gradedPiece D q _ hx]
  congr 1
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, cartanBraiding_apply, nsmul_eq_mul]
  rw [← Finset.prod_zpow_eq_zpow_sum_of_isUnit ν.support ht.isUnit]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast ((q ^ D.symmetrizer i) ^ D.cartan i j) (ν j), ← zpow_mul, mul_comm]

end TauCeti
