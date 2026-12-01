/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# A unit vector orthogonal to a hyperbolic family

Let `B` be a nondegenerate symmetric bilinear form on a space of dimension greater than `2n`,
over a field in which `2` is invertible and every element is a square. A hyperbolic family `e, f`
of size `n` has a vector of length `1` orthogonal to it
(`LinearMap.BilinForm.IsSymm.exists_orthogonal_apply_self_eq_one`): the orthogonal complement of
its span is a nonzero subspace on which `B` does not vanish, and a square root rescales it.
Together with isotropic dual partners (`LinearMap.BilinForm.IsSymm.exists_dual_isotropic_family`),
this completes a basis of a maximal isotropic subspace to a hyperbolic basis in odd dimension.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {B : BilinForm K V}

/-- In dimension greater than `2n`, a hyperbolic family `e, f` of size `n` for a nondegenerate
symmetric form has a vector of length `1` orthogonal to it, provided `2` is invertible and every
element is a square. -/
theorem IsSymm.exists_orthogonal_apply_self_eq_one [Invertible (2 : K)] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hsq : ∀ a : K, IsSquare a) (e f : ι → V)
    (he : ∀ i j, B (e i) (e j) = 0) (hfe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0)
    (hff : ∀ i j, B (f i) (f j) = 0) (hdim : 2 * Fintype.card ι < finrank K V) :
    ∃ u : V, (∀ i, B (e i) u = 0) ∧ (∀ i, B (f i) u = 0) ∧ B u u = 1 := by
  set W := span K (Set.range (Sum.elim e f)) with hW
  have heW (i : ι) : e i ∈ W := subset_span ⟨Sum.inl i, rfl⟩
  have hfW (i : ι) : f i ∈ W := subset_span ⟨Sum.inr i, rfl⟩
  -- `W` meets its orthogonal complement only in zero.
  have hWW : W ⊓ B.orthogonal W = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hxW, hxO⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).mp hxW
    have hc (s : ι ⊕ ι) : c s = 0 := by
      rcases s with i | i
      · have h : B (f i) (∑ s, c s • Sum.elim e f s) = 0 := hxO _ (hfW i)
        simpa [Fintype.sum_sum_type, hfe, hff, Finset.sum_ite_eq] using h
      · have h : B (e i) (∑ s, c s • Sum.elim e f s) = 0 := hxO _ (heW i)
        simpa [Fintype.sum_sum_type, he, hB.eq (e i) (f _), hfe, eq_comm,
          Finset.sum_ite_eq] using h
    simp [hc]
  have hrank : finrank K W ≤ 2 * Fintype.card ι := by
    have := finrank_range_le_card (R := K) (Sum.elim e f)
    rw [Set.finrank, ← hW, Fintype.card_sum] at this
    omega
  have hO : finrank K (B.orthogonal W) = finrank K V - finrank K W := finrank_orthogonal hnd W
  -- The form does not vanish on `Wᗮ`, a nonzero subspace meeting `W` trivially.
  have hne : B.restrict (B.orthogonal W) ≠ 0 := by
    intro h0
    have hle : B.orthogonal W ≤ W := by
      intro x hx
      rw [← orthogonal_orthogonal hnd hB.isRefl W]
      intro y hy
      exact congrArg (fun F : BilinForm K (B.orthogonal W) ↦ F ⟨y, hy⟩ ⟨x, hx⟩) h0
    have hbot : B.orthogonal W = ⊥ := by
      rw [← hWW]
      exact (inf_eq_right.mpr hle).symm
    rw [hbot, finrank_bot] at hO
    omega
  obtain ⟨⟨x, hx⟩, hxx⟩ := exists_bilinForm_self_ne_zero hne (isSymm_iff.mp (hB.restrict _))
  replace hxx : B x x ≠ 0 := by simpa using hxx
  obtain ⟨r, hr⟩ := hsq (B x x)
  have hr0 : r ≠ 0 := by rintro rfl; exact hxx (by rw [hr, mul_zero])
  refine ⟨r⁻¹ • x, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [map_smul, hx _ (heW i), smul_zero]
  · rw [map_smul, hx _ (hfW i), smul_zero]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hr]
    field_simp

end LinearMap.BilinForm
