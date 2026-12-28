/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Integral

/-!
# Faithfulness of reflection representations with a nonempty chamber

Let `cs : CoxeterSystem M W` be a Coxeter system and `A` a matrix over a subring `R` of `ℝ` whose
entries map to the doubled Gram matrix of the canonical form, as for the reflection representation
`CoxeterSystem.reflectionRepresentation` on `I →₀ R`. Let `ρ` be a representation of `W` on an
`R`-module `L` with a bilinear form `B` and vectors `αᵢ`, such that `B(αᵢ, αⱼ) = A i j` and the
simple reflection `sᵢ` acts by `x ↦ x - B(αᵢ, x) αᵢ`. The vectors `αᵢ` need not be linearly
independent, so this is not an instance of Tits' theorem for the geometric representation.

The map `I →₀ R → L` sending `eᵢ` to `αᵢ` intertwines the reflection representation with `ρ`
(`CoxeterSystem.linearCombination_reflectionRepresentation`). If some vector `v` of `L` has
`B(αᵢ, v) > 0` for every `i`, so that the chamber of `ρ` is nonempty, then `ρ` is faithful
(`CoxeterSystem.injective_of_forall_algebraMap_apply_pos`). Indeed, if `w ≠ 1` acts trivially on
`L`, a right descent `i` of `w⁻¹` makes `w⁻¹ eᵢ` a negative root by the sign criterion
(`CoxeterSystem.geometricRepresentation_single_neg_iff`), while it maps to `αᵢ`, so that
`B(αᵢ, v)` would be a combination of the `B(αⱼ, v) > 0` with nonpositive coefficients, not all
zero.

## Main results

* `CoxeterSystem.linearCombination_reflectionRepresentation`: the map `eᵢ ↦ αᵢ` is equivariant.
* `CoxeterSystem.injective_of_forall_algebraMap_apply_pos`: a reflection representation with a
  nonempty chamber is faithful.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 5.13 (the chamber
  meets its translates only for the identity).
-/

public section

namespace CoxeterSystem

variable {I W R L : Type*} [Group W] [CommRing R] [Algebra R ℝ] [AddCommGroup L] [Module R L]
  {M : CoxeterMatrix I} (cs : CoxeterSystem M W) {A : Matrix I I R}
  (hR : Function.Injective (algebraMap R ℝ))
  (hA : ∀ i j, algebraMap R ℝ (A i j) =
    2 * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1))
  {B : LinearMap.BilinForm R L} {α : I → L} {ρ : Representation R W L}

omit [Algebra R ℝ] in
/-- If `B(αᵢ, αⱼ) = A i j`, the functional `x ↦ ∑ⱼ xⱼ A i j` is the pullback of `B(αᵢ, ·)` along
the map `eᵢ ↦ αᵢ`. -/
private theorem linearCombination_row_eq (hα : ∀ i j, B (α i) (α j) = A i j) (i : I) :
    Finsupp.linearCombination R (A i) = (B (α i)).comp (Finsupp.linearCombination R α) :=
  Finsupp.lhom_ext fun j a ↦ by simp [hα]

/-- **The map `eᵢ ↦ αᵢ` is equivariant**: if `B(αᵢ, αⱼ) = A i j` and `sᵢ` acts on `L` by
`x ↦ x - B(αᵢ, x) αᵢ`, then the linear combination map `I →₀ R → L` of the `αᵢ` intertwines the
reflection representation of `A` with `ρ`. -/
theorem linearCombination_reflectionRepresentation (hα : ∀ i j, B (α i) (α j) = A i j)
    (hρ : ∀ i x, ρ (cs.simple i) x = x - B (α i) x • α i) (w : W) (x : I →₀ R) :
    Finsupp.linearCombination R α (cs.reflectionRepresentation hR hA w x) =
      ρ w (Finsupp.linearCombination R α x) := by
  induction w using cs.simple_induction generalizing x with
  | simple i =>
    rw [reflectionRepresentation_simple_apply, hρ, map_sub, map_smul,
      Finsupp.linearCombination_single, one_smul, linearCombination_row_eq hα,
      LinearMap.comp_apply]
  | one => simp
  | mul v w hv hw => simp only [map_mul, mul_apply_eq_comp, hw, hv]

include hR hA in
/-- **A reflection representation with a nonempty chamber is faithful.** If `B(αᵢ, αⱼ) = A i j`,
the simple reflection `sᵢ` acts on `L` by `x ↦ x - B(αᵢ, x) αᵢ`, and some vector `v` of `L` has
`B(αᵢ, v) > 0` for every `i`, then `ρ` is injective. The `αᵢ` need not be linearly independent. -/
theorem injective_of_forall_algebraMap_apply_pos (hα : ∀ i j, B (α i) (α j) = A i j)
    (hρ : ∀ i x, ρ (cs.simple i) x = x - B (α i) x • α i) {v : L}
    (hpos : ∀ i, 0 < algebraMap R ℝ (B (α i) v)) : Function.Injective ρ := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦ by_contra fun hne ↦ ?_
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one (inv_ne_one.mpr hne)
  set x := cs.reflectionRepresentation hR hA w⁻¹ (Finsupp.single i 1)
  -- `x` is a negative root
  have hneg : x.mapRange (algebraMap R ℝ) (map_zero _) < 0 := by
    rw [cs.mapRange_reflectionRepresentation hR hA, Finsupp.mapRange_single, map_one]
    exact (cs.geometricRepresentation_single_neg_iff w⁻¹ i).2 hi
  -- but `x` maps to `αᵢ`, since `w⁻¹` acts trivially on `L`
  have hx : Finsupp.linearCombination R α x = α i := by
    have h1 : ρ w⁻¹ = 1 := by
      have h := map_mul ρ w⁻¹ w
      rwa [inv_mul_cancel, map_one, hw, mul_one, eq_comm] at h
    rw [cs.linearCombination_reflectionRepresentation hR hA hα hρ, h1, one_apply_eq_self,
      Finsupp.linearCombination_single, one_smul]
  have hsum : algebraMap R ℝ (B (α i) v) =
      ∑ j ∈ x.support, algebraMap R ℝ (x j) * algebraMap R ℝ (B (α j) v) := by
    rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply, map_sum]
    simp
  have hle (j : I) : algebraMap R ℝ (x j) ≤ 0 := by simpa using hneg.le j
  obtain ⟨j, hj⟩ : ∃ j, algebraMap R ℝ (x j) ≠ 0 := by
    by_contra! h
    exact hneg.ne (Finsupp.ext fun j ↦ by simpa using h j)
  have hpos' : 0 < ∑ j ∈ x.support, -algebraMap R ℝ (x j) * algebraMap R ℝ (B (α j) v) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (neg_nonneg.2 (hle j)) (hpos j).le)
      ⟨j, Finsupp.mem_support_iff.2 fun h ↦ hj (by simp [h]),
        mul_pos (neg_pos.2 ((hle j).lt_of_ne hj)) (hpos j)⟩
  simp only [neg_mul, Finset.sum_neg_distrib, ← hsum] at hpos'
  linarith [hpos i]

end CoxeterSystem
