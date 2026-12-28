/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Integral
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Faithfulness of reflection representations with a nonempty chamber

Let `cs : CoxeterSystem M W` be a Coxeter system, `R` a commutative ring with an algebra map to
`ℝ`, and `ρ` a representation of `W` on an `R`-module `L` with vectors `αᵢ` and linear functionals
`φᵢ` on `L`, such that the simple reflection `sᵢ` acts by `x ↦ x - φᵢ(x) αᵢ` and the `φᵢ(αⱼ)` map to
the doubled Gram matrix `2 B_M(eᵢ, eⱼ)` of the canonical form of `M`. The vectors `αᵢ` need not be
linearly independent, so this is not an instance of Tits' theorem for the geometric representation.
A typical instance has `φᵢ = B(αᵢ, ·)` for a bilinear form `B` on `L`, but no form is needed.

If `R → ℝ` is injective, the matrix `A i j = φᵢ(αⱼ)` defines the reflection representation
`CoxeterSystem.reflectionRepresentation` on `I →₀ R`, and the map `I →₀ R → L` sending `eᵢ` to `αᵢ`
intertwines it with `ρ` (`CoxeterSystem.linearCombination_reflectionRepresentation`).

If some linear functional `l` on `L` has `l(αᵢ) > 0` for every `i`, so that the chamber of the
contragredient representation is nonempty, then `ρ` is faithful
(`CoxeterSystem.injective_of_forall_algebraMap_apply_pos`); here `R → ℝ` need not be injective.
Indeed, after extending scalars we may take `R = ℝ`. If `w ≠ 1` acts trivially on `L`, a right
descent `i` of `w⁻¹` makes `w⁻¹ eᵢ` a negative root by the sign criterion
(`CoxeterSystem.reflectionRepresentation_single_neg_iff`), while it maps to `αᵢ`, so that `l(αᵢ)`
would be a combination of the `l(αⱼ) > 0` with nonpositive coefficients.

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
  {φ : I → Module.Dual R L} {α : I → L} {ρ : Representation R W L}

omit [Algebra R ℝ] in
/-- If `φᵢ(αⱼ) = A i j`, the functional `x ↦ ∑ⱼ xⱼ A i j` is the pullback of `φᵢ` along the map
`eᵢ ↦ αᵢ`. -/
private theorem linearCombination_row_eq (hα : ∀ i j, φ i (α j) = A i j) (i : I) :
    Finsupp.linearCombination R (A i) = (φ i).comp (Finsupp.linearCombination R α) :=
  Finsupp.lhom_ext fun j a ↦ by simp [hα]

/-- **The map `eᵢ ↦ αᵢ` is equivariant**: let `A` be a matrix over `R ⊆ ℝ` whose entries map to the
doubled Gram matrix `2 B_M(eᵢ, eⱼ)` of the canonical form of `M`. If `φᵢ(αⱼ) = A i j` and `sᵢ` acts
on `L` by `x ↦ x - φᵢ(x) αᵢ`, then the linear combination map `I →₀ R → L` of the `αᵢ` intertwines
the reflection representation of `A` with `ρ`. -/
theorem linearCombination_reflectionRepresentation (hα : ∀ i j, φ i (α j) = A i j)
    (hρ : ∀ i x, ρ (cs.simple i) x = x - φ i x • α i) (w : W) (x : I →₀ R) :
    Finsupp.linearCombination R α (cs.reflectionRepresentation hR hA w x) =
      ρ w (Finsupp.linearCombination R α x) := by
  induction w using cs.simple_induction generalizing x with
  | simple i =>
    rw [reflectionRepresentation_simple_apply, hρ, map_sub, map_smul,
      Finsupp.linearCombination_single, one_smul, linearCombination_row_eq hα,
      LinearMap.comp_apply]
  | one => simp
  | mul v w hv hw => simp only [map_mul, mul_apply_eq_comp, hw, hv]

/-- The case `R = ℝ` of `CoxeterSystem.injective_of_forall_algebraMap_apply_pos`. -/
private theorem injective_of_forall_apply_pos_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    {φ : I → Module.Dual ℝ V} {α : I → V} {ρ : Representation ℝ W V}
    (hφ : ∀ i j, φ i (α j) = 2 * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1))
    (hρ : ∀ i x, ρ (cs.simple i) x = x - φ i x • α i) {l : Module.Dual ℝ V}
    (hpos : ∀ i, 0 < l (α i)) : Function.Injective ρ := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦ by_contra fun hne ↦ ?_
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one (inv_ne_one.mpr hne)
  have hR : Function.Injective (algebraMap ℝ ℝ) := Function.injective_id
  have hA (i j : I) : algebraMap ℝ ℝ (Matrix.of (fun i j ↦ φ i (α j)) i j) =
      2 * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by simp [hφ]
  set x := cs.reflectionRepresentation hR hA w⁻¹ (Finsupp.single i 1)
  -- `x` is a negative root
  have hneg : x < 0 :=
    (cs.reflectionRepresentation_single_neg_iff hR hA strictMono_id w⁻¹ i).2 hi
  -- but `x` maps to `αᵢ`, since `w⁻¹` acts trivially on `V`
  have hx : Finsupp.linearCombination ℝ α x = α i := by
    have h1 : ρ w⁻¹ = 1 := by
      have h := map_mul ρ w⁻¹ w
      rwa [inv_mul_cancel, map_one, hw, mul_one, eq_comm] at h
    rw [cs.linearCombination_reflectionRepresentation hR hA (fun _ _ ↦ rfl) hρ, h1,
      one_apply_eq_self, Finsupp.linearCombination_single, one_smul]
  have hsum : l (α i) = ∑ j ∈ x.support, x j * l (α j) := by
    rw [← hx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp
  have hle : ∑ j ∈ x.support, x j * l (α j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hneg.le j) (hpos j).le
  exact (hpos i).not_ge (hsum.trans_le hle)

/-- **A reflection representation with a nonempty chamber is faithful.** Let `R` be a commutative
ring with an algebra map to `ℝ`, and `ρ` a representation of `W` on an `R`-module `L` in which the
simple reflection `sᵢ` acts by `x ↦ x - φᵢ(x) αᵢ`. If the `φᵢ(αⱼ)` map to the doubled Gram matrix
`2 B_M(eᵢ, eⱼ)` of the canonical form of `M`, and some linear functional `l` on `L` has
`l(αᵢ) > 0` in `ℝ` for every `i`, then `ρ` is injective. The `αᵢ` need not be linearly independent,
and `R → ℝ` need not be injective. -/
theorem injective_of_forall_algebraMap_apply_pos
    (hφ : ∀ i j, algebraMap R ℝ (φ i (α j)) =
      2 * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1))
    (hρ : ∀ i x, ρ (cs.simple i) x = x - φ i x • α i) {l : Module.Dual R L}
    (hpos : ∀ i, 0 < algebraMap R ℝ (l (α i))) : Function.Injective ρ := by
  -- extend scalars to `ℝ`: an equality `ρ w = ρ w'` persists after base change
  have hinj : Function.Injective (Representation.baseChange ℝ ρ) := by
    refine cs.injective_of_forall_apply_pos_real (φ := fun i ↦ Module.Dual.baseChange ℝ (φ i))
      (α := fun i ↦ 1 ⊗ₜ α i) (l := Module.Dual.baseChange ℝ l)
      (fun i j ↦ ?_) (fun i x ↦ ?_) fun i ↦ ?_
    · simpa [Algebra.algebraMap_eq_smul_one] using hφ i j
    · induction x with
      | add x y hx hy => simp only [map_add, hx, hy, add_smul]; abel
      | tmul a x =>
        rw [Representation.baseChange_apply, LinearMap.baseChange_tmul, hρ, TensorProduct.tmul_sub,
          Module.Dual.baseChange_apply_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          TensorProduct.smul_tmul]
    · simpa [Algebra.algebraMap_eq_smul_one] using hpos i
  exact fun w w' h ↦ hinj (by ext; simp [Representation.baseChange_apply, h])

end CoxeterSystem
