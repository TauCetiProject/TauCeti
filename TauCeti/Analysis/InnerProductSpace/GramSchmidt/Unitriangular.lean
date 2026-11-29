/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Gram–Schmidt invariance under unitriangular changes

The unnormalized Gram–Schmidt residuals of an ordered family are unchanged when each vector
is changed by a linear combination of strictly earlier vectors. Conversely, equality of the
residuals forces exactly such changes, even for dependent families. For ordered frames this
allows the residuals to be used without choosing a representative of the unitriangular orbit.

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

/-- A Gram–Schmidt residual vanishes exactly when its input lies in the span of the earlier
inputs. -/
theorem _root_.TauCeti.InnerProductSpace.gramSchmidt_eq_zero_iff_mem_span {b : ι → E} {j : ι} :
    gramSchmidt 𝕜 b j = 0 ↔ b j ∈ span 𝕜 (b '' Set.Iio j) := by
  constructor
  · intro hj
    simpa only [hj, sub_zero] using sub_gramSchmidt_mem_span_Iio (𝕜 := 𝕜) b j
  · intro hj
    have hg := (span 𝕜 (b '' Set.Iio j)).sub_mem hj (sub_gramSchmidt_mem_span_Iio (𝕜 := 𝕜) b j)
    rw [sub_sub_cancel] at hg
    exact inner_self_eq_zero.mp
      (inner_right_of_mem_orthogonal hg (gramSchmidt_mem_orthogonal_span_Iio b j))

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
