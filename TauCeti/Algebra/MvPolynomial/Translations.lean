/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import Mathlib.RingTheory.Finiteness.Basic

/-!
# A finite-dimensional translation space for a polynomial

The right translates of a polynomial in matrix coordinates lie in a fixed
finite-dimensional space. Restrict the translations to a subgroup on which
the polynomial vanishes. Their span is stable under right translation by
the subgroup, and each function in the span vanishes on the subgroup.
-/

public section

open MvPolynomial Set TauCeti

namespace MvPolynomial

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}

/-- The translates of a polynomial in matrix coordinates lie in a
finite-dimensional space, even when the group is infinite. -/
theorem exists_finite_right_translation_space
    (ρ : G →* Matrix.GeneralLinearGroup ι ℝ) (p : MvPolynomial (ι × ι) ℝ) :
    ∃ V : Submodule ℝ (G → ℝ), Module.Finite ℝ V ∧
      ∀ y, (fun x ↦ eval (matrixCoordinates ρ (x * y)) p) ∈ V := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨_, Module.Finite.span_of_finite ℝ (finite_singleton (fun _ : G ↦ r)), fun _ ↦ ?_⟩
    apply Submodule.subset_span
    simp
  | add p q hp hq =>
    obtain ⟨V, hv, hp⟩ := hp
    obtain ⟨W, hw, hq⟩ := hq
    refine ⟨V ⊔ W, inferInstance, fun y ↦ ?_⟩
    exact Submodule.mem_sup.mpr ⟨_, hp y, _, hq y, funext fun _ ↦ (map_add _ _ _).symm⟩
  | mul_X p ij hp =>
    obtain ⟨i, j⟩ := ij
    obtain ⟨V, hv, hp⟩ := hp
    let A (k : ι) := LinearMap.mulRight ℝ (fun x : G ↦ (ρ x).val i k)
    let W (k : ι) := V.map (A k)
    refine ⟨Finset.univ.sup W, Submodule.finite_finset_sup _ _, fun y ↦ ?_⟩
    let f : G → ℝ := fun x ↦ eval (matrixCoordinates ρ (x * y)) p
    have he : (fun x ↦ eval (matrixCoordinates ρ (x * y)) (p * X (i, j))) =
        ∑ k, (ρ y).val k j • A k f := by
      ext x
      simp only [map_mul, eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        A, LinearMap.mulRight_apply, Pi.mul_apply, f]
      rw [show matrixCoordinates ρ (x * y) (i, j) =
        ∑ k, (ρ x).val i k * (ρ y).val k j by
          simp [Matrix.mul_apply], Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, mul_comm _ ((ρ y).val k j)]
    rw [he]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    exact (Finset.le_sup (f := W) (Finset.mem_univ k)) ⟨_, hp y, rfl⟩

/-- Both left and right translates of the polynomial are polynomial in
the same matrix coordinates. -/
theorem exists_polynomial_translate (ρ : G →* Matrix.GeneralLinearGroup ι ℝ)
    (p : MvPolynomial (ι × ι) ℝ) (a b : G) :
    ∃ q : MvPolynomial (ι × ι) ℝ, ∀ x : G,
      eval (matrixCoordinates ρ x) q = eval (matrixCoordinates ρ (a * x * b)) p := by
  let r : ι × ι → MvPolynomial (ι × ι) ℝ := fun ij ↦
    ∑ k, (∑ l, C ((ρ a).val ij.1 l) * X (l, k)) * C ((ρ b).val k ij.2)
  refine ⟨aeval r p, fun x ↦ ?_⟩
  have he : (aeval (matrixCoordinates ρ x)).comp (aeval r) =
      aeval (matrixCoordinates ρ (a * x * b)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    rw [AlgHom.comp_apply, aeval_X, aeval_X, aeval_eq_eval]
    simp [r, matrixCoordinates_def, Function.uncurry, Matrix.mul_apply]
  rw [← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, he]

/-- A polynomial vanishing on a subgroup generates a finite-dimensional
space of functions that vanish on the subgroup. This space is stable
under its right translations. -/
theorem exists_vanishing_translation_space {U : Subgroup G} {y : G}
    {p : MvPolynomial (ι × ι) ℝ}
    (hp : ∀ u ∈ U, eval (matrixCoordinates ρ u) p = 0)
    (hy : eval (matrixCoordinates ρ y) p ≠ 0) :
    ∃ V : Submodule ℝ (G → ℝ), Module.Finite ℝ V ∧
      (∃ f : V, f.val y ≠ 0) ∧
      (∀ f : V, ∀ u ∈ U, f.val u = 0) ∧
      (∀ f : V, ∀ u ∈ U, (fun x ↦ f.val (x * u)) ∈ V) ∧
      ∀ (f : V) (a : G), ∃ q : MvPolynomial (ι × ι) ℝ, ∀ x,
        eval (matrixCoordinates ρ x) q = f.val (a * x) := by
  let R (u : U) := fun x ↦ eval (matrixCoordinates ρ (x * u.val)) p
  let V := Submodule.span ℝ (range R)
  have hR (u : U) : R u ∈ V := Submodule.subset_span (mem_range_self u)
  refine ⟨V, ?_, ⟨⟨_, hR 1⟩, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨W, hw, hs⟩ := exists_finite_right_translation_space ρ p
    have hle : V ≤ W := Submodule.span_le.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ hs u.val
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · simpa only [R, OneMemClass.coe_one, mul_one] using hy
  · rintro ⟨f, hf⟩ u hu
    change f u = 0
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      exact hp _ (U.mul_mem hu v.property)
    | zero => rfl
    | add _ _ _ _ h k => simp only [Pi.add_apply, h, k, add_zero]
    | smul _ _ _ h => simp only [Pi.smul_apply, h, smul_zero]
  · rintro ⟨f, hf⟩ u hu
    change (fun x ↦ f (x * u)) ∈ V
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      simpa only [R, Subgroup.coe_mul, mul_assoc] using hR (⟨u, hu⟩ * v)
    | zero => exact V.zero_mem
    | add _ _ _ _ h k => exact V.add_mem h k
    | smul r _ _ h => exact V.smul_mem r h
  · rintro ⟨f, hf⟩ a
    change ∃ q, ∀ x, eval (matrixCoordinates ρ x) q = f (a * x)
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v, rfl⟩ := h
      exact exists_polynomial_translate ρ p a v.val
    | zero => exact ⟨0, fun _ ↦ map_zero _⟩
    | add _ _ _ _ h k =>
      obtain ⟨q, hq⟩ := h
      obtain ⟨r, hr⟩ := k
      exact ⟨q + r, fun _ ↦ by rw [map_add, hq, hr, Pi.add_apply]⟩
    | smul c _ _ h =>
      obtain ⟨q, hq⟩ := h
      exact ⟨C c * q, fun _ ↦ by rw [map_mul, eval_C, hq, Pi.smul_apply, smul_eq_mul]⟩

end MvPolynomial
