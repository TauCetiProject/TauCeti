/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Gram–Schmidt invariance under unitriangular changes

The unnormalized Gram–Schmidt residuals of an ordered family are unchanged when each vector
is changed by a linear combination of strictly earlier vectors. Conversely, equality of the
residuals forces exactly such changes, even for dependent families. For ordered frames this
allows the residuals to be used without choosing a representative of the unitriangular orbit.

The residual at an index is characterized by two conditions, the congruence with the input modulo
the span of the strictly earlier inputs and the orthogonality to that span
(`InnerProductSpace.eq_gramSchmidt_iff`); it is the shortest vector of its coset modulo that span
(`InnerProductSpace.norm_gramSchmidt_le_norm_sub`). A family is linearly independent exactly when no
residual vanishes (`InnerProductSpace.linearIndependent_iff_gramSchmidt_ne_zero`), so linear
independence depends only on the residuals
(`InnerProductSpace.linearIndependent_iff_of_gramSchmidt_eq`).

The application to Bessel frames is `New.orthoFrame_besselS_mul` in
`grh/src/New/Spanning/Bessel/Basic.lean` of lsernau/grh-lean
(revision `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open Finset Submodule

namespace InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The vector subtracted by Gram–Schmidt lies in the span of the strictly earlier inputs. -/
theorem sub_gramSchmidt_mem_span_Iio (f : ι → E) (i : ι) :
    f i - gramSchmidt 𝕜 f i ∈ span 𝕜 (f '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio, gramSchmidt_def 𝕜 f i, sub_sub_cancel]
  simp only [starProjection_singleton]
  exact Submodule.sum_mem _ fun j hj ↦
    smul_mem _ _ (subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.mp hj)))

/-- The Gram–Schmidt residual is orthogonal to the span of the strictly earlier inputs. -/
theorem gramSchmidt_mem_orthogonal_span_Iio (f : ι → E) (i : ι) :
    gramSchmidt 𝕜 f i ∈ (span 𝕜 (f '' Set.Iio i))ᗮ := by
  have h : (𝕜 ∙ gramSchmidt 𝕜 f i) ⟂ span 𝕜 (f '' Set.Iio i) := by
    rw [isOrtho_span]
    rintro _ rfl _ ⟨j, hj, rfl⟩
    exact gramSchmidt_inv_triangular 𝕜 f (Set.mem_Iio.mp hj)
  exact (isOrtho_iff_le.mp h) (mem_span_singleton_self _)

/-- At one index, the Gram–Schmidt residual depends only on the earlier span and the current
vector modulo that span. -/
theorem gramSchmidt_apply_eq_of_span_Iio_eq_of_sub_mem {f g : ι → E} {i : ι}
    (hspan : span 𝕜 (g '' Set.Iio i) = span 𝕜 (f '' Set.Iio i))
    (hsub : g i - f i ∈ span 𝕜 (f '' Set.Iio i)) :
    gramSchmidt 𝕜 g i = gramSchmidt 𝕜 f i := by
  have hg := sub_gramSchmidt_mem_span_Iio (𝕜 := 𝕜) g i
  rw [hspan] at hg
  have hmem := (span 𝕜 (f '' Set.Iio i)).sub_mem hsub
    ((span 𝕜 (f '' Set.Iio i)).sub_mem hg (sub_gramSchmidt_mem_span_Iio f i))
  rw [sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel] at hmem
  have ho := gramSchmidt_mem_orthogonal_span_Iio (𝕜 := 𝕜) g i
  rw [hspan] at ho
  have horth := (span 𝕜 (f '' Set.Iio i))ᗮ.sub_mem ho (gramSchmidt_mem_orthogonal_span_Iio f i)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth _ hmem))

/-- The Gram–Schmidt residual at `i` is the shortest vector in the coset of `f i` modulo the span of
the strictly earlier inputs. -/
theorem norm_gramSchmidt_le_norm_sub {f : ι → E} {i : ι} {y : E}
    (hy : y ∈ span 𝕜 (f '' Set.Iio i)) : ‖gramSchmidt 𝕜 f i‖ ≤ ‖f i - y‖ := by
  -- Replacing `f i` by `f i - y` does not change the residual at `i`.
  have h : gramSchmidt 𝕜 (Function.update f i (f i - y)) i = gramSchmidt 𝕜 f i :=
    gramSchmidt_apply_eq_of_span_Iio_eq_of_sub_mem
      (congrArg _ (Set.image_congr fun j hj ↦ Function.update_of_ne (ne_of_lt hj) _ _))
      (by simpa using hy)
  simpa [h] using TauCeti.norm_gramSchmidt_le_norm (𝕜 := 𝕜)
    (f := Function.update f i (f i - y)) (i := i)

/-- **Characterization of the Gram–Schmidt residual**: `gramSchmidt 𝕜 f i` is the only vector that
differs from `f i` by an element of the span of the strictly earlier inputs and is orthogonal to
that span. -/
theorem eq_gramSchmidt_iff {f : ι → E} {i : ι} {x : E} :
    x = gramSchmidt 𝕜 f i ↔
      f i - x ∈ span 𝕜 (f '' Set.Iio i) ∧ x ∈ (span 𝕜 (f '' Set.Iio i))ᗮ := by
  refine ⟨?_, fun ⟨hsub, horth⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨sub_gramSchmidt_mem_span_Iio f i, gramSchmidt_mem_orthogonal_span_Iio f i⟩
  · have hmem := sub_mem (sub_gramSchmidt_mem_span_Iio (𝕜 := 𝕜) f i) hsub
    rw [sub_sub_sub_cancel_left] at hmem
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (sub_mem horth (gramSchmidt_mem_orthogonal_span_Iio f i)) _ hmem))

/-- Two ordered families have the same unnormalized Gram–Schmidt residuals exactly when
at every index their difference belongs to the span of the strictly earlier vectors. -/
theorem gramSchmidt_eq_iff_sub_mem_span_Iio {f g : ι → E} :
    gramSchmidt 𝕜 g = gramSchmidt 𝕜 f ↔ ∀ i, g i - f i ∈ span 𝕜 (f '' Set.Iio i) := by
  constructor
  · intro heq i
    have hs : span 𝕜 (g '' Set.Iio i) = span 𝕜 (f '' Set.Iio i) := by
      rw [← span_gramSchmidt_Iio 𝕜 g, ← span_gramSchmidt_Iio 𝕜 f, heq]
    have hg := sub_gramSchmidt_mem_span_Iio (𝕜 := 𝕜) g i
    rw [hs, heq] at hg
    simpa only [sub_sub_sub_cancel_right] using
      (span 𝕜 (f '' Set.Iio i)).sub_mem hg (sub_gramSchmidt_mem_span_Iio f i)
  · intro h
    funext i
    refine wellFounded_lt.induction (C := fun j ↦ gramSchmidt 𝕜 g j = gramSchmidt 𝕜 f j) i ?_
    intro j ih
    apply gramSchmidt_apply_eq_of_span_Iio_eq_of_sub_mem _ (h j)
    rw [← span_gramSchmidt_Iio 𝕜 g, ← span_gramSchmidt_Iio 𝕜 f]
    exact congrArg (span 𝕜) (Set.image_congr fun k hk ↦ ih k (Set.mem_Iio.mp hk))

/-- A family is linearly independent exactly when all its Gram–Schmidt residuals are nonzero. -/
theorem linearIndependent_iff_gramSchmidt_ne_zero {f : ι → E} :
    LinearIndependent 𝕜 f ↔ ∀ i, gramSchmidt 𝕜 f i ≠ 0 := by
  refine ⟨fun hf i ↦ gramSchmidt_ne_zero i hf, fun h ↦ linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  by_contra hne
  -- The residual at the largest index of the support pairs to a nonzero value with the sum.
  set k := c.support.max' (Finsupp.support_nonempty_iff.mpr hne)
  have hck : c k ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have hinner := congrArg (inner 𝕜 (gramSchmidt 𝕜 f k)) hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, Finset.sum_eq_single k,
    inner_smul_right, inner_gramSchmidt_eq_norm_sq, inner_zero_right] at hinner
  · exact mul_ne_zero hck (pow_ne_zero 2 (by simpa using h k)) hinner
  · intro i hi hik
    rw [inner_smul_right, gramSchmidt_inv_triangular 𝕜 f
      (lt_of_le_of_ne (Finset.le_max' _ i hi) hik), mul_zero]
  · exact fun h ↦ absurd (Finset.max'_mem _ _) h

/-- Two families with the same Gram–Schmidt residuals are both linearly independent or both
dependent. -/
theorem linearIndependent_iff_of_gramSchmidt_eq {f g : ι → E}
    (h : gramSchmidt 𝕜 g = gramSchmidt 𝕜 f) :
    LinearIndependent 𝕜 g ↔ LinearIndependent 𝕜 f := by
  simp only [linearIndependent_iff_gramSchmidt_ne_zero, h]

/-- Gram–Schmidt is unchanged under an upper unitriangular change of columns. -/
theorem gramSchmidt_eq_of_isUpperUnitriangular [Fintype ι] (f : ι → E) {A : Matrix ι ι 𝕜}
    (hA : A.IsUpperUnitriangular) :
    gramSchmidt 𝕜 (fun i ↦ ∑ j, A j i • f j) = gramSchmidt 𝕜 f := by
  apply gramSchmidt_eq_iff_sub_mem_span_Iio.mpr
  intro i
  rw [← Finset.sum_erase_add _ _ (mem_univ i), hA.apply_diag, one_smul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
  · exact smul_mem _ _ (subset_span (Set.mem_image_of_mem _ h))
  · simp [hA.isUpperTriangular h]

end InnerProductSpace
