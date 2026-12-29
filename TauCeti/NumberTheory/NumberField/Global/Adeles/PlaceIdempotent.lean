/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place.HasSum

/-!
# The idempotents of the adele ring at the places

Let `K` be a number field. For a place `v` of `K`, infinite or finite, the adele with component `1`
at `v` and `0` at every other place is an idempotent `placeIdempotent K v` of `𝔸_K`. These
idempotents are pairwise orthogonal and sum to `1`, and multiplication by the idempotent at `v`
kills exactly the adeles whose component at `v` vanishes. The places are indexed by the sum type
`InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)`.

## Main definitions and results

* `NumberField.AdeleRing.placeIdempotent`: the idempotent of the adele ring at a place.
* `NumberField.AdeleRing.orthogonalIdempotents_placeIdempotent`: they are orthogonal idempotents.
* `NumberField.AdeleRing.hasSum_placeIdempotent`: they sum to `1`.
* `NumberField.AdeleRing.placeIdempotent_inl_mul_eq_zero_iff` and
  `NumberField.AdeleRing.placeIdempotent_inr_mul_eq_zero_iff`: the adeles they kill.
-/

public section

noncomputable section

open IsDedekindDomain
open scoped NumberField.AdeleRing

namespace NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

/-- **The idempotent of the adele ring at a place**: the adele with component `1` at the given
place and `0` at every other place. -/
def placeIdempotent : InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K) → 𝔸[K] :=
  letI := Classical.decEq (InfinitePlace K)
  Sum.elim (fun w ↦ (Pi.single w 1, 0)) fun v ↦ (0, FiniteAdeleRing.single K v 1)

variable {K}

/-- The infinite part of the idempotent at an infinite place is the coordinate idempotent. -/
theorem placeIdempotent_inl [DecidableEq (InfinitePlace K)] (w : InfinitePlace K) :
    placeIdempotent K (.inl w) = (Pi.single w 1, 0) := by
  simp only [placeIdempotent, Sum.elim_inl]
  congr!

/-- The idempotent at a finite place is the finite adele `1` supported at that place. -/
theorem placeIdempotent_inr (v : HeightOneSpectrum (𝓞 K)) :
    placeIdempotent K (.inr v) = (0, FiniteAdeleRing.single K v 1) := (rfl)

/-- The idempotent at the infinite place `w` kills exactly the adeles vanishing at `w`. -/
theorem placeIdempotent_inl_mul_eq_zero_iff {w : InfinitePlace K} {a : 𝔸[K]} :
    placeIdempotent K (.inl w) * a = 0 ↔ infiniteProj K w a = 0 := by
  classical
  have hmul (w' : InfinitePlace K) : (placeIdempotent K (.inl w) * a).1 w' =
      (Pi.single w 1 : InfiniteAdeleRing K) w' * a.1 w' := by
    rw [placeIdempotent_inl]
    rfl
  rw [infiniteProj_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ Prod.ext (funext fun w' ↦ (hmul w').trans ?_) ?_⟩
  · have := hmul w
    rw [h, Pi.single_eq_same, one_mul] at this
    exact this.symm
  · rcases eq_or_ne w' w with rfl | hw
    · rw [h, mul_zero]
      rfl
    · rw [Pi.single_eq_of_ne hw, zero_mul]
      rfl
  · rw [placeIdempotent_inl]
    exact zero_mul a.2

/-- The idempotent at the finite place `v` kills exactly the adeles vanishing at `v`. -/
theorem placeIdempotent_inr_mul_eq_zero_iff {v : HeightOneSpectrum (𝓞 K)} {a : 𝔸[K]} :
    placeIdempotent K (.inr v) * a = 0 ↔ proj K v a = 0 := by
  have h : placeIdempotent K (.inr v) * a = (0, FiniteAdeleRing.single K v (a.2 v)) := by
    rw [placeIdempotent_inr, ← one_mul (a.2 v), FiniteAdeleRing.single_mul]
    exact Prod.ext (zero_mul _) rfl
  rw [h, proj_apply, Prod.mk_eq_zero, eq_self_iff_true, true_and]
  exact map_eq_zero_iff _ (FiniteAdeleRing.leftInverse_proj_single v).injective

variable (K)

/-- The idempotents of the adele ring at the places are pairwise orthogonal. -/
theorem orthogonalIdempotents_placeIdempotent : OrthogonalIdempotents (placeIdempotent K) := by
  classical
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [IsIdempotentElem, ← sub_eq_zero, ← mul_sub_one]
    rcases i with w | v
    · rw [placeIdempotent_inl_mul_eq_zero_iff, map_sub, map_one, infiniteProj_apply,
        placeIdempotent_inl]
      simp
    · rw [placeIdempotent_inr_mul_eq_zero_iff, map_sub, map_one, proj_apply, placeIdempotent_inr]
      simp
  · rcases i with w | v
    · rw [placeIdempotent_inl_mul_eq_zero_iff, infiniteProj_apply]
      rcases j with w' | v'
      · rw [placeIdempotent_inl]
        exact Pi.single_eq_of_ne (fun h ↦ hij (congrArg Sum.inl h)) _
      · rw [placeIdempotent_inr]
        rfl
    · rw [placeIdempotent_inr_mul_eq_zero_iff, proj_apply]
      rcases j with w' | v'
      · rw [placeIdempotent_inl]
        rfl
      · rw [placeIdempotent_inr]
        exact FiniteAdeleRing.single_apply_of_ne (fun h ↦ hij (congrArg Sum.inr h)) _

/-- **The idempotents of the adele ring at the places sum to `1`.** -/
theorem hasSum_placeIdempotent : HasSum (placeIdempotent K) 1 := by
  classical
  have hinf : HasSum (fun w ↦ placeIdempotent K (.inl w)) ((1, 0) : 𝔸[K]) := by
    simp only [placeIdempotent_inl]
    refine HasSum.prodMk ?_ hasSum_zero
    have := hasSum_fintype (fun w : InfinitePlace K ↦ (Pi.single w 1 : InfiniteAdeleRing K))
    rwa [show ∑ w, (Pi.single w 1 : InfiniteAdeleRing K) = 1 from Finset.univ_sum_single 1] at this
  have hfin : HasSum (fun v ↦ placeIdempotent K (.inr v)) ((0, 1) : 𝔸[K]) :=
    HasSum.prodMk hasSum_zero (FiniteAdeleRing.hasSum_single (1 : FiniteAdeleRing (𝓞 K) K))
  have h1 : ((1, 0) : 𝔸[K]) + (0, 1) = 1 :=
    Prod.ext (add_zero (1 : InfiniteAdeleRing K)) (zero_add (1 : FiniteAdeleRing (𝓞 K) K))
  exact h1 ▸ hinf.sum hfin

end NumberField.AdeleRing
