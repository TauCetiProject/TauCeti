/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Analysis.Calculus.TangentCone.Orthant
import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace

/-!
# Finite-order extension from an orthant

Let `S` be a set of indices of a finite type `ι`. A function of class `C^k`, `k` finite, on the
orthant `{z | ∀ i ∈ S, 0 ≤ z i}` of `ℝ^ι` extends to a `C^k` function on `ℝ^ι`. This is the
coordinate form of the statement that a `C^k` function near a corner of a manifold with corners
extends across the faces through the corner.

The extension reflects in one coordinate of `S` after the other, by Hestenes' higher-order
reflection `TauCeti.HalfSpaceExtension.halfSpaceReflection`. A reflection in the coordinate `i` only
moves `z i`, and does not move it if `z i = 0`. So the value of the extension at `x` is a linear
combination of values of the function at points of the orthant at which all the coordinates vanish
that vanish at `x`. In particular a vector field which is tangent to the faces of the orthant
extends to a vector field tangent to the coordinate hyperplanes that carry them.

## Main results

* `TauCeti.exists_contDiff_eqOn_orthant`: the extension, with the statement on its values.

## References

* M. R. Hestenes, *Extension of the range of a differentiable function*,
  Duke Math. J. **8** (1941), 183–192.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti

open HalfSpaceExtension

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One step of the extension: reflection in the coordinate `i`. -/
private theorem exists_contDiffOn_eqOn_orthant_insert {k : ℕ} {S : Set ι} {i : ι}
    {f : EuclideanSpace ℝ ι → F}
    (hf : ContDiffOn ℝ k f {z | ∀ j ∈ insert i S, 0 ≤ z j}) :
    ∃ g : EuclideanSpace ℝ ι → F, ContDiffOn ℝ k g {z | ∀ j ∈ S, 0 ≤ z j} ∧
      EqOn g f {z | ∀ j ∈ insert i S, 0 ≤ z j} ∧
      ∀ x ∈ {z : EuclideanSpace ℝ ι | ∀ j ∈ S, 0 ≤ z j}, g x ∈ Submodule.span ℝ
        (f '' {y | (∀ j ∈ insert i S, 0 ≤ y j) ∧ ∀ j, x j = 0 → y j = 0}) := by
  classical
  -- `L (t, x)` is `x` with its `i`-th coordinate replaced by `t`.
  let L : ℝ × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    .snd ℝ ℝ _ + (ContinuousLinearMap.fst ℝ ℝ _ -
      (EuclideanSpace.proj i).comp (.snd ℝ ℝ _)).smulRight (EuclideanSpace.single i 1)
  have hL (t : ℝ) (x : EuclideanSpace ℝ ι) (j : ι) : L (t, x) j = if j = i then t else x j := by
    by_cases h : j = i
    · subst h
      simp [L]
    · simp [L, h]
  have hLi (x : EuclideanSpace ℝ ι) : L (x i, x) = x := by
    ext j
    rw [hL]
    split_ifs with h
    · rw [h]
    · rfl
  have hmem {t : ℝ} (ht : 0 ≤ t) {x : EuclideanSpace ℝ ι} (hx : ∀ j ∈ S, 0 ≤ x j) :
      ∀ j ∈ insert i S, 0 ≤ L (t, x) j := by
    intro j hj
    rw [hL]
    split_ifs with h
    · exact ht
    · exact hx j (hj.resolve_left h)
  have hR := contDiffOn_halfSpaceReflection_univ_prod k.lt_succ_self (isClosed_orthant S)
    (uniqueDiffOn_orthant S) (f ∘ L)
    (hf.comp L.contDiff.contDiffOn fun p hp ↦ hmem hp.1 hp.2)
  refine ⟨fun x ↦ halfSpaceReflection (k + 1) (f ∘ L) (x i, x),
    hR.comp (((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).prod
      (.id ℝ _)).contDiff.contDiffOn) fun x hx ↦ ⟨mem_univ _, hx⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h : 0 ≤ (x i, x).1 := hx i (mem_insert i S)
    simp only [halfSpaceReflection_of_nonneg _ _ h, Function.comp_apply, hLi]
  · beta_reduce
    rcases le_or_gt 0 (x i) with h | h
    · rw [halfSpaceReflection_of_nonneg _ _ (x := (x i, x)) h, Function.comp_apply]
      exact Submodule.subset_span ⟨_, ⟨hmem h hx, fun j hj ↦ by rwa [hLi]⟩, rfl⟩
    · rw [halfSpaceReflection_of_neg _ _ (x := (x i, x)) h]
      refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, ⟨?_, fun j hj ↦ ?_⟩, rfl⟩)
      · rw [timeScale_apply]
        exact hmem (mul_nonneg_of_nonpos_of_nonpos (higherReflectionNode_neg l).le h.le) hx
      · rw [timeScale_apply, hL]
        split_ifs with hji
        · rw [← hji, hj, mul_zero]
        · exact hj

/-- **Extension from an orthant.** A `C^k` function `f` on the orthant `{z | ∀ i ∈ S, 0 ≤ z i}`,
`k` finite, extends to a `C^k` function `g` on the whole space. The value `g x` is a linear
combination of values of `f` at points of the orthant whose coordinates vanish wherever those of `x`
do. -/
theorem exists_contDiff_eqOn_orthant {k : ℕ} {S : Set ι} {f : EuclideanSpace ℝ ι → F}
    (hf : ContDiffOn ℝ k f {z | ∀ i ∈ S, 0 ≤ z i}) :
    ∃ g : EuclideanSpace ℝ ι → F, ContDiff ℝ k g ∧ EqOn g f {z | ∀ i ∈ S, 0 ≤ z i} ∧
      ∀ x, g x ∈ Submodule.span ℝ
        (f '' {y | (∀ i ∈ S, 0 ≤ y i) ∧ ∀ i, x i = 0 → y i = 0}) := by
  induction S, S.toFinite using Set.Finite.induction_on generalizing f with
  | empty =>
    refine ⟨f, contDiffOn_univ.1 (by simpa using hf), fun _ _ ↦ rfl,
      fun x ↦ Submodule.subset_span ⟨x, by simp, rfl⟩⟩
  | @insert i S _ _ ih =>
    obtain ⟨g₁, hg₁, hg₁f, hg₁s⟩ := exists_contDiffOn_eqOn_orthant_insert hf
    obtain ⟨g, hg, hgg₁, hgs⟩ := ih hg₁
    refine ⟨g, hg, fun x hx ↦ (hgg₁ fun j hj ↦ hx j (mem_insert_of_mem i hj)).trans (hg₁f hx),
      fun x ↦ Submodule.span_le.2 ?_ (hgs x)⟩
    rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩
    refine Submodule.span_mono (image_mono ?_) (hg₁s y hy)
    exact fun z hz ↦ ⟨hz.1, fun j hj ↦ hz.2 j (hyx j hj)⟩

end TauCeti
