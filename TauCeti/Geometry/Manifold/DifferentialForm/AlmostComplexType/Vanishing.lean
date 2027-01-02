/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Bigrading
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType.Vanishing

/-!
# Smooth forms of type `(p,q)` vanish beyond the complex dimension

On a manifold of real dimension `2n` with a smooth almost complex structure, a smooth form of type
`(p,q)` vanishes as soon as `n < p` or `n < q`. This is the fibrewise statement of
`TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType.Vanishing` at every point.

## Main results

* `TauCeti.SmoothForm.IsOfType.eq_zero_of_finrank_lt_two_mul_left`: a smooth form of type `(p,q)`
  vanishes if `finrank ℝ E < 2 * p`, for the model space `E` of the manifold.
* `TauCeti.SmoothForm.IsOfType.eq_zero_of_finrank_lt_two_mul_right`: a smooth form of type `(p,q)`
  vanishes if `finrank ℝ E < 2 * q`.
* `TauCeti.SmoothAlmostComplexStructure.typePiece_eq_bot_of_finrank_lt_two_mul`: in these cases the
  piece of type `(p,q)` of the bigrading of the smooth forms is zero.
* `TauCeti.SmoothAlmostComplexStructure.typePiece_eq_bot_of_subsingleton`: the forms on a
  manifold of dimension zero have type `(0, 0)`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
-/

public section

open Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {J : SmoothAlmostComplexStructure I M} {k p q : ℕ} {φ : SmoothForm I M F k}

/-- A smooth form of type `(p,q)` vanishes if the manifold has dimension less than `2 * p`. -/
theorem IsOfType.eq_zero_of_finrank_lt_two_mul_left (h : φ.IsOfType J p q)
    (hp : finrank ℝ E < 2 * p) : φ = 0 := by
  refine Subtype.ext <| funext fun x ↦ ?_
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (h.apply x).eq_zero_of_finrank_lt_two_mul_left (J.apply_apply x)
    ((finrank_tangentSpace (I := I) x).trans_lt hp)

/-- A smooth form of type `(p,q)` vanishes if the manifold has dimension less than `2 * q`. -/
theorem IsOfType.eq_zero_of_finrank_lt_two_mul_right (h : φ.IsOfType J p q)
    (hq : finrank ℝ E < 2 * q) : φ = 0 := by
  refine Subtype.ext <| funext fun x ↦ ?_
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (h.apply x).eq_zero_of_finrank_lt_two_mul_right (J.apply_apply x)
    ((finrank_tangentSpace (I := I) x).trans_lt hq)

end TauCeti.SmoothForm

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The piece of type `(p,q)` of the smooth forms vanishes if the manifold has dimension less than
`2 * p` or less than `2 * q`, for instance if it has dimension less than `p + q`. -/
theorem typePiece_eq_bot_of_finrank_lt_two_mul (J : SmoothAlmostComplexStructure I M) {i : ℤ × ℤ}
    (hi : (finrank ℝ E : ℤ) < 2 * i.1 ∨ (finrank ℝ E : ℤ) < 2 * i.2) : J.typePiece i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩ := J.mem_typePiece_iff.1 hx
  · rfl
  · simp only at hi
    norm_cast at hi
    rw [hi.elim hφ.eq_zero_of_finrank_lt_two_mul_left hφ.eq_zero_of_finrank_lt_two_mul_right,
      map_zero]

omit [FiniteDimensional ℝ E] in
/-- On a manifold of dimension zero there are no nonzero forms of type other than `(0, 0)`. -/
theorem typePiece_eq_bot_of_subsingleton [Subsingleton E] (J : SmoothAlmostComplexStructure I M)
    {i : ℤ × ℤ} (hi : i ≠ 0) : J.typePiece i = ⊥ := by
  by_cases hneg : i.1 < 0 ∨ i.2 < 0
  · exact J.typePiece_eq_bot_of_neg hneg
  · refine J.typePiece_eq_bot_of_finrank_lt_two_mul ?_
    rw [finrank_zero_of_subsingleton]
    simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hi
    omega

end TauCeti.SmoothAlmostComplexStructure
