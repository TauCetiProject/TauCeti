/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Analysis.Convex.Combination
import TauCeti.Geometry.Convex.LinearProgramming.ConvexCombination
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Lower faces of lifted point sets

Lift the points of a set `A` in a vector space `E` to heights `ω : E → 𝕜`. A finite set `s ⊆ A` is
a *lower face* of the lifted set when an affine function agrees with `ω` on `s` and is strictly
below `ω` at every other point of `A`. The lower faces of a finite set are the cells of the
regular subdivision induced by `ω`.

## Main definitions

* `Set.IsLowerFace A ω s`: the finite set `s` is a lower face of `A` for the heights `ω`.

## Main statements

* `Set.IsLowerFace.convexHull_inter_convexHull`: the convex hulls of two lower faces meet in the
  convex hull of their intersection.
* `Set.IsLowerFace.of_subset`: a subset of an affinely independent lower face of a finite set is a
  lower face.
* `Set.Finite.exists_isLowerFace_mem_convexHull`: the lower faces of a finite set cover its
  convex hull, for any heights.
* `Set.Finite.exists_forall_isLowerFace_singleton_and_forall_affineIndependent`: some heights on a
  finite set make every point a lower face and every lower face affinely independent.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 for
  regular subdivisions.
* J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer (2010), Chapter 2.
-/

public section

open Finset

namespace Set

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {A B : Set E} {ω ω' : E → 𝕜} {s : Finset E}

/-- A finite set `s ⊆ A` is a lower face of `A` for the heights `ω` when some affine function
equals `ω` on `s` and is strictly below `ω` at the other points of `A`. -/
def IsLowerFace (A : Set E) (ω : E → 𝕜) (s : Finset E) : Prop :=
  ↑s ⊆ A ∧ ∃ g : E →ᵃ[𝕜] 𝕜, (∀ x ∈ s, g x = ω x) ∧ ∀ x ∈ A, x ∉ s → g x < ω x

/-- The characterization of lower faces by a supporting affine function. -/
theorem isLowerFace_iff : A.IsLowerFace ω s ↔
    ↑s ⊆ A ∧ ∃ g : E →ᵃ[𝕜] 𝕜, (∀ x ∈ s, g x = ω x) ∧ ∀ x ∈ A, x ∉ s → g x < ω x :=
  Iff.rfl

/-- A lower face of `A` is a subset of `A`. -/
theorem IsLowerFace.subset (h : A.IsLowerFace ω s) : ↑s ⊆ A := h.1

/-- A lower face of `A` contained in a smaller set `B` is a lower face of `B`. -/
theorem IsLowerFace.mono (h : A.IsLowerFace ω s) (hBA : B ⊆ A) (hs : ↑s ⊆ B) :
    B.IsLowerFace ω s := by
  obtain ⟨-, g, hg, hlt⟩ := h
  exact ⟨hs, g, hg, fun x hx => hlt x (hBA hx)⟩

/-- The lower faces of `A` depend only on the heights of the points of `A`. -/
theorem EqOn.isLowerFace_iff (h : EqOn ω ω' A) : A.IsLowerFace ω s ↔ A.IsLowerFace ω' s := by
  have key {ω ω' : E → 𝕜} (h : EqOn ω ω' A) (hs : A.IsLowerFace ω s) : A.IsLowerFace ω' s := by
    obtain ⟨hsA, g, hg, hlt⟩ := hs
    exact ⟨hsA, g, fun x hx => (hg x hx).trans (h (hsA hx)), fun x hx hxs => h hx ▸ hlt x hx hxs⟩
  exact ⟨key h, key h.symm⟩

end Ring

section Field

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A : Set E} {ω : E → 𝕜} {s t : Finset E}

/-- A subset of an affinely independent lower face of a finite set is a lower face. -/
theorem IsLowerFace.of_subset (h : A.IsLowerFace ω s) (hA : A.Finite)
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (hts : t ⊆ s) : A.IsLowerFace ω t := by
  classical
  obtain ⟨hsA, g, hg, hlt⟩ := h
  -- Tilt `g` by a small multiple of an affine function that is `0` on `t` and `1` on `s \ t`.
  obtain ⟨f, hf⟩ := hs.exists_affineMap_apply_eq fun x => if (x : E) ∈ t then (0 : 𝕜) else 1
  have := hA.to_subtype
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun x : {x : A // (x : E) ∉ s} => -f (x : E)) (d := fun x => ω x - g x)
    fun x => sub_pos.2 (hlt x x.val.property x.property)
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨(Finset.coe_subset.2 hts).trans hsA, g - ε • f, fun x hx => ?_, fun x hx hxt => ?_⟩
  · simp [hg x (hts hx), hf ⟨x, hts hx⟩, hx]
  · by_cases hxs : x ∈ s
    · simp [hg x hxs, hf ⟨x, hxs⟩, hxt, hε]
    · have := hsmall ε hε hεδ ⟨⟨x, hx⟩, hxs⟩
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith

/-- The convex hulls of two lower faces meet in the convex hull of their intersection. -/
theorem IsLowerFace.convexHull_inter_convexHull (hs : A.IsLowerFace ω s)
    (ht : A.IsLowerFace ω t) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) = convexHull 𝕜 (s ∩ t : Set E) := by
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  obtain ⟨hsA, g, hg, hglt⟩ := hs
  obtain ⟨htA, f, hf, hflt⟩ := ht
  rintro x ⟨hxs, hxt⟩
  obtain ⟨w, hw₀, hw, rfl⟩ := Finset.mem_convexHull'.1 hxs
  obtain ⟨v, hv₀, hv, hvx⟩ := Finset.mem_convexHull'.1 hxt
  have hmean {r : Finset E} {u : E → 𝕜} (hu : ∑ y ∈ r, u y = 1) (h : E →ᵃ[𝕜] 𝕜) :
      h (∑ y ∈ r, u y • y) = ∑ y ∈ r, u y * h y := by
    simpa using h.apply_sum_smul r id hu
  -- Each supporting function lies below `ω` on `A`, so `g ≤ f` at the common point.
  have hfle (y : E) (hy : y ∈ A) : f y ≤ ω y := by
    by_cases hyt : y ∈ t
    exacts [(hf y hyt).le, (hflt y hy hyt).le]
  have hgap : ∑ y ∈ s, w y * ω y ≤ f (∑ y ∈ s, w y • y) := by
    rw [sum_congr rfl fun y hy => by rw [← hg y hy], ← hmean hw, ← hvx, hmean hv, hmean hv]
    refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hv₀ y hy)
    rw [hf y hy]
    by_cases hys : y ∈ s
    exacts [(hg y hys).le, (hglt y (htA hy) hys).le]
  -- Hence the points of `s` of nonzero weight are points where `f` equals `ω`, that is, in `t`.
  refine convexHull_mono ?_ (TauCeti.sum_smul_mem_convexHull_of_sum_mul_le hw₀ hw
    (fun y hy => hfle y (hsA hy)) hgap)
  rintro y ⟨hy, hfy⟩
  exact ⟨hy, by_contra fun hyt => (hflt y (hsA hy) hyt).ne hfy⟩

/-- The height functions that agree on `s` with an affine function. -/
private def affineHeights (𝕜 : Type*) [Field 𝕜] [Module 𝕜 E] (s : Finset E) :
    Submodule 𝕜 (E → 𝕜) where
  carrier := {ω | ∃ g : E →ᵃ[𝕜] 𝕜, ∀ x ∈ s, g x = ω x}
  add_mem' := by
    rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, fun x hx => by simp [hf x hx, hg x hx]⟩
  zero_mem' := ⟨0, fun x _ => by simp⟩
  smul_mem' := by
    rintro c _ ⟨f, hf⟩
    exact ⟨c • f, fun x hx => by simp [hf x hx]⟩

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem mem_affineHeights :
    ω ∈ affineHeights 𝕜 s ↔ ∃ g : E →ᵃ[𝕜] 𝕜, ∀ x ∈ s, g x = ω x := Iff.rfl

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- If all heights agree on `s` with an affine function, then `s` is affinely independent. -/
private theorem affineIndependent_of_affineHeights_eq_top (h : affineHeights 𝕜 s = ⊤) :
    AffineIndependent 𝕜 ((↑) : s → E) := by
  classical
  refine TauCeti.affineIndependent_iff_forall_exists_affineMap.2 fun f => ?_
  obtain ⟨g, hg⟩ := mem_affineHeights.1
    (h ▸ Submodule.mem_top : (fun x => if hx : x ∈ s then f ⟨x, hx⟩ else 0) ∈ affineHeights 𝕜 s)
  exact ⟨g, fun x => by rw [hg x x.property, dite_eq_left x.property]⟩

/-- **Generic heights.** Some heights on a finite set `A` make every point of `A` a lower face, and
make every lower face of `A` affinely independent. -/
theorem Finite.exists_forall_isLowerFace_singleton_and_forall_affineIndependent (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Module 𝕜 E] (hA : A.Finite) :
    ∃ ω : E → 𝕜, (∀ a ∈ A, A.IsLowerFace ω {a}) ∧
      ∀ s, A.IsLowerFace ω s → AffineIndependent 𝕜 ((↑) : s → E) := by
  classical
  have := hA.to_subtype
  -- For a functional `φ` injective on `A`, the tangents of `φ ^ 2` isolate every point of `A`.
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := 𝕜)
    (fun p : {p : A × A // p.1 ≠ p.2} => (p.val.2 - p.val.1 : E))
    fun p => sub_ne_zero.2 fun h => p.property (Subtype.ext h.symm)
  -- Choose `τ` affine on no affinely dependent subset of `A`.
  let D := {s : Finset E // s ∈ hA.toFinset.powerset ∧ ¬ AffineIndependent 𝕜 ((↑) : s → E)}
  have hD : Finite D := (hA.toFinset.powerset.finite_toSet.sep fun s =>
    ¬ AffineIndependent 𝕜 ((↑) : s → E)).to_subtype
  obtain ⟨τ, hτ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun s : D => affineHeights 𝕜 s.val) fun s hs =>
      s.property.2 (affineIndependent_of_affineHeights_eq_top hs)
  -- For each dependent subset, at most one perturbation `φ ^ 2 + ε τ` is affine on it.
  have hbad : {ε : 𝕜 | ∃ s : D, (fun x => φ x ^ 2 + ε * τ x) ∈ affineHeights 𝕜 s.val}.Finite := by
    rw [Set.ofPred_exists]
    refine Set.finite_iUnion fun s => Set.Subsingleton.finite fun ε hε η hη => ?_
    by_contra hne
    refine hτ s (((affineHeights 𝕜 s.val).smul_mem_iff (sub_ne_zero.2 hne)).1 ?_)
    convert (affineHeights 𝕜 s.val).sub_mem hε hη using 1
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  -- For all small `ε`, every point of `A` is still a lower face.
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun p : {p : A × A // p.1 ≠ p.2} => τ p.val.1 - τ p.val.2)
    (d := fun p => φ (p.val.2 - p.val.1 : E) ^ 2) fun p => by have := hφ p; positivity
  obtain ⟨ε, ⟨hε, hεδ⟩, hεbad⟩ := (Set.Ioo_infinite hδ).exists_notMem_finite hbad
  refine ⟨fun x => φ x ^ 2 + ε * τ x, fun a ha => ⟨by simpa using ha,
    (2 * φ a) • φ.toAffineMap + AffineMap.const 𝕜 E (ε * τ a - φ a ^ 2), ?_, ?_⟩, fun s hs => ?_⟩
  · simp only [Finset.mem_singleton, forall_eq, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, smul_eq_mul]
    ring
  · intro x hx hxa
    have := hsmall ε hε hεδ ⟨(⟨a, ha⟩, ⟨x, hx⟩), fun h =>
      hxa (Finset.mem_singleton.2 (congrArg Subtype.val h).symm)⟩
    simp only [map_sub] at this
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      LinearMap.coe_toAffineMap, AffineMap.const_apply, smul_eq_mul]
    nlinarith
  · by_contra hind
    obtain ⟨hsA, g, hg, -⟩ := hs
    exact hεbad ⟨⟨s, Finset.mem_powerset.2 fun x hx => hA.mem_toFinset.2 (hsA hx), hind⟩, g, hg⟩

/-- The lower faces of a finite set cover its convex hull, for any heights. A point of the convex
hull is a combination of least mean height (`TauCeti.exists_forall_sum_mul_le`, by the support
reduction `TauCeti.exists_affineIndependent_sum_mul_le`), and Tucker's theorem
(`TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos`, through
`TauCeti.exists_dual_nonneg_of_forall_le`) gives an affine function below the heights that agrees
with them on its support (`TauCeti.exists_affineMap_le_mem_convexHull`). The points where it
agrees with the heights form the lower face. -/
theorem Finite.exists_isLowerFace_mem_convexHull (hA : A.Finite) (ω : E → 𝕜) {x : E}
    (hx : x ∈ convexHull 𝕜 A) :
    ∃ s : Finset E, A.IsLowerFace ω s ∧ x ∈ convexHull 𝕜 (s : Set E) := by
  classical
  obtain ⟨A, rfl⟩ := hA.exists_finset_coe
  obtain ⟨g, hle, hg⟩ := TauCeti.exists_affineMap_le_mem_convexHull A ω hx
  refine ⟨A.filter fun y => g y = ω y, ⟨by exact_mod_cast A.filter_subset _, g,
    fun y hy => (mem_filter.1 hy).2,
    fun y hy hyg => (hle y hy).lt_of_ne fun h => hyg (mem_filter.2 ⟨hy, h⟩)⟩, ?_⟩
  simpa using hg

end Field

end Set
