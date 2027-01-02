/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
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
* `NumberField.AdeleRing.placeIdempotent_fst_apply` and
  `NumberField.AdeleRing.placeIdempotent_snd_apply`: its components.
* `NumberField.AdeleRing.infiniteSingle_one` and `NumberField.AdeleRing.single_one`: they are the
  adeles supported at one place with component `1`.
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
  -- An adele is by definition a pair of an infinite and a finite adele, and an infinite adele is a
  -- family of elements of the completions.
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

/-- The adele supported at the infinite place `w` with component `1` is the idempotent at `w`. -/
theorem infiniteSingle_one (w : InfinitePlace K) :
    infiniteSingle K w 1 = placeIdempotent K (.inl w) := by
  classical rw [infiniteSingle_apply, placeIdempotent_inl]

/-- The adele supported at the finite place `v` with component `1` is the idempotent at `v`. -/
theorem single_one (v : HeightOneSpectrum (𝓞 K)) :
    single K v 1 = placeIdempotent K (.inr v) := by
  rw [single_apply, placeIdempotent_inr]

open scoped Classical in
/-- The component of `placeIdempotent K i` at an infinite place `w` is `1` if `i` is `w` and `0`
otherwise. -/
@[simp]
theorem placeIdempotent_fst_apply (i : InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K))
    (w : InfinitePlace K) : (placeIdempotent K i).1 w = if i = .inl w then 1 else 0 := by
  -- The infinite adele ring is by definition the product of the completions, so the `Pi` lemmas
  -- compute its components.
  rcases i with w' | v
  · rw [placeIdempotent_inl]
    split_ifs with h
    · obtain rfl := Sum.inl_injective h
      exact Pi.single_eq_same _ _
    · exact Pi.single_eq_of_ne (fun hw ↦ h (congrArg Sum.inl hw.symm)) _
  · rw [placeIdempotent_inr, ite_eq_right Sum.inr_ne_inl]
    exact InfiniteAdeleRing.zero_apply K w

open scoped Classical in
/-- The component of `placeIdempotent K i` at a finite place `v` is `1` if `i` is `v` and `0`
otherwise. -/
@[simp]
theorem placeIdempotent_snd_apply (i : InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K))
    (v : HeightOneSpectrum (𝓞 K)) :
    (placeIdempotent K i).2 v = if i = .inr v then 1 else 0 := by
  rcases i with w | v'
  · rw [placeIdempotent_inl]
    simp
  · rw [placeIdempotent_inr]
    split_ifs with h
    · obtain rfl := Sum.inr_injective h
      exact FiniteAdeleRing.single_apply_self _ _
    · exact FiniteAdeleRing.single_apply_of_ne (fun hv ↦ h (congrArg Sum.inr hv.symm)) _

/-- The idempotent at the infinite place `w` kills exactly the adeles vanishing at `w`. -/
theorem placeIdempotent_inl_mul_eq_zero_iff {w : InfinitePlace K} {a : 𝔸[K]} :
    placeIdempotent K (.inl w) * a = 0 ↔ infiniteProj K w a = 0 := by
  refine ⟨fun h ↦ by simpa using congrArg (infiniteProj K w) h,
    fun h ↦ ext (fun w' ↦ ?_) fun v ↦ ?_⟩
  · by_cases hw : w = w'
    · subst hw
      simpa using h
    · simp [hw]
  · simp

/-- The idempotent at the finite place `v` kills exactly the adeles vanishing at `v`. -/
theorem placeIdempotent_inr_mul_eq_zero_iff {v : HeightOneSpectrum (𝓞 K)} {a : 𝔸[K]} :
    placeIdempotent K (.inr v) * a = 0 ↔ proj K v a = 0 := by
  refine ⟨fun h ↦ by simpa using congrArg (proj K v) h, fun h ↦ ext (fun w ↦ ?_) fun v' ↦ ?_⟩
  · simp
  · by_cases hv : v = v'
    · subst hv
      simpa using h
    · simp [hv]

variable (K)

/-- The idempotents of the adele ring at the places are pairwise orthogonal. -/
theorem orthogonalIdempotents_placeIdempotent : OrthogonalIdempotents (placeIdempotent K) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [IsIdempotentElem, ← sub_eq_zero, ← mul_sub_one]
    rcases i with w | v
    · rw [placeIdempotent_inl_mul_eq_zero_iff, map_sub, map_one, infiniteProj_apply,
        placeIdempotent_fst_apply, ite_eq_left rfl, sub_self]
    · rw [placeIdempotent_inr_mul_eq_zero_iff, map_sub, map_one, proj_apply,
        placeIdempotent_snd_apply, ite_eq_left rfl, sub_self]
  · rcases i with w | v
    · rw [placeIdempotent_inl_mul_eq_zero_iff, infiniteProj_apply, placeIdempotent_fst_apply,
        ite_eq_right hij.symm]
    · rw [placeIdempotent_inr_mul_eq_zero_iff, proj_apply, placeIdempotent_snd_apply,
        ite_eq_right hij.symm]

/-- **The idempotents of the adele ring at the places sum to `1`.** -/
theorem hasSum_placeIdempotent : HasSum (placeIdempotent K) 1 := by
  classical
  -- The adele ring is by definition the product of its infinite and finite parts, and the infinite
  -- part the product of the completions, so sums are computed with the `Prod` and `Pi` lemmas.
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
