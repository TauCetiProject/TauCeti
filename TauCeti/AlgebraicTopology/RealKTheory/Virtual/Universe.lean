/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A real universe for orthogonal sums

We use square-summable real sequences. Pairing natural numbers gives orthogonal
copies of this Hilbert space, and initial segments of the coordinate basis give
projections of every finite rank.
-/

@[expose] public section

noncomputable section

namespace TauCeti.RealKTheory.Virtual

/-- A fixed real Hilbert space with countably infinite orthonormal basis. -/
abbrev U : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The algebra of bounded real operators on the universe. -/
abbrev Op := U →L[ℝ] U

/-- The coordinate basis of the universe. -/
def basis : HilbertBasis ℕ ℝ U := default

instance : TopologicalSpace.SeparableSpace U := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  have h := ((Set.countable_range basis).isSeparable.span (R := ℝ)).closure
  rwa [← Submodule.topologicalClosure_coe, basis.dense_span, Submodule.top_coe] at h

theorem not_finiteDimensional : ¬FiniteDimensional ℝ U := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite basis basis.orthonormal.linearIndependent

theorem block_orthonormal (i : ℕ) :
    Orthonormal ℝ (basis ∘ Nat.pair i) :=
  basis.orthonormal.comp _ fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2

/-- Embed the universe into its block of coordinates numbered by pairs with
first entry `i`. The construction need not exhaust all coordinates. -/
def shift (n : ℕ) (i : Fin n) : Op :=
  (block_orthonormal i.val).orthogonalFamily.linearIsometry.toContinuousLinearMap

@[simp]
theorem shift_star_mul {n : ℕ} (i : Fin n) :
    star (shift n i) * shift n i = 1 :=
  (block_orthonormal i.val).orthogonalFamily.linearIsometry.adjoint_comp_self

private theorem inner_shift_zero {n : ℕ} (i : Fin n) (x y : U)
    (h : ∀ k, inner ℝ x (basis (Nat.pair i.val k)) = 0) :
    inner ℝ x (shift n i y) = 0 := by
  have hs := (block_orthonormal i.val).orthogonalFamily.summable_of_lp y
  have ht := hs.hasSum.mapL (innerSL ℝ x)
  simp only [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply,
    Function.comp_apply, real_inner_smul_right, h, mul_zero] at ht
  unfold shift
  rw [LinearIsometry.coe_toContinuousLinearMap, OrthogonalFamily.linearIsometry_apply]
  exact ht.unique hasSum_zero

theorem shift_star_mul_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    star (shift n i) * shift n j = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  change inner ℝ y ((shift n i).adjoint (shift n j x)) = inner ℝ y 0
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  apply inner_shift_zero
  intro k
  rw [real_inner_comm]
  apply inner_shift_zero
  intro l
  exact basis.orthonormal.2 fun he ↦ h (Fin.ext (Nat.pair_eq_pair.mp he).1.symm)

/-- There is a finite-dimensional orthogonal summand of each prescribed dimension. -/
theorem exists_projection (n : ℕ) :
    ∃ p : Op, IsStarProjection p ∧ FiniteDimensional ℝ p.toLinearMap.range ∧
      Module.finrank ℝ p.toLinearMap.range = n := by
  let v : Fin n → U := basis ∘ Fin.val
  let W := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  refine ⟨W.starProjection, isStarProjection_starProjection, ?_⟩
  rw [Submodule.range_starProjection]
  exact ⟨inferInstance, (finrank_span_eq_card
    (basis.orthonormal.comp Fin.val (Fin.val_injective (n := n))).linearIndependent).trans
      (Fintype.card_fin n)⟩

end TauCeti.RealKTheory.Virtual

end

end
