/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Convex.Cone.Relations
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Lower faces of lifted point sets and regular simplicial complexes

Lift the points of a set `A` in a vector space `E` to heights `ω : E → 𝕜`. A finite set `s ⊆ A` is
a *lower face* of the lifted set when an affine function agrees with `ω` on `s` and is strictly
below `ω` at every other point of `A`. A geometric simplicial complex is *regular* (or coherent)
when for some heights all its faces are lower faces of its lifted vertex set.

When `A` is finite and every lower face is affinely independent, the nonempty lower faces are the
faces of a regular simplicial complex, whose underlying space is the convex hull of `A`. A generic
small perturbation of the square of a linear functional injective on `A` has this property and
makes every point of `A` a vertex. So every finite set in a vector space over an ordered field is
the vertex set of a regular triangulation of its convex hull.

## Main definitions

* `Set.IsLowerFace A ω s`: the finite set `s` is a lower face of `A` for the heights `ω`.
* `Geometry.SimplicialComplex.IsRegular K`: the faces of `K` are lower faces of the vertex set of
  `K` for some heights.
* `Geometry.SimplicialComplex.ofHeights`: the complex of the nonempty lower faces of a finite set,
  for heights whose lower faces are affinely independent.

## Main statements

* `Set.IsLowerFace.convexHull_inter_convexHull_subset`: the convex hulls of two lower faces meet
  in the convex hull of their intersection.
* `Set.Finite.exists_isLowerFace_mem_convexHull`: the lower faces of a finite set cover its
  convex hull.
* `Set.Finite.exists_isLowerFace_singleton_and_affineIndependent`: some heights on a
  finite set have only affinely independent lower faces and make every point a lower face.
* `Geometry.SimplicialComplex.exists_isRegular_vertices_eq`: every finite set is the vertex set
  of a regular triangulation of its convex hull.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 for
  regular subdivisions and Lemma 2.1 for full regular triangulations, there obtained by pulling.
* J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer (2010), Chapter 2.
-/

public section

open Finset

namespace Set

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {A B : Set E} {ω : E → 𝕜} {s : Finset E}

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

end Ring

section Field

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A : Set E} {ω : E → 𝕜} {s t : Finset E}

/-- Finitely many strict inequalities `ε * c i < d i` with `0 < d i` hold for all small positive
`ε`. -/
private theorem exists_pos_forall_mul_lt {ι : Type*} [Finite ι] (c : ι → 𝕜) {d : ι → 𝕜}
    (hd : ∀ i, 0 < d i) : ∃ δ : 𝕜, 0 < δ ∧ ∀ ε, 0 < ε → ε < δ → ∀ i, ε * c i < d i := by
  have hc (i : ι) : 0 < |c i| + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => 0)
    (y := fun i => d i / (|c i| + 1)) fun i => div_pos (hd i) (hc i)
  refine ⟨δ, hδ, fun ε hε hεδ i => ?_⟩
  have h1 : ε * (|c i| + 1) < d i := (lt_div_iff₀ (hc i)).1 (hεδ.trans (by simpa using h i))
  nlinarith [le_abs_self (c i)]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The weighted mean of the gaps `ω x - g x` for an affine function `g`. -/
private theorem sum_mul_sub_affineMap {w : E → 𝕜} (hw : ∑ x ∈ s, w x = 1) (ω : E → 𝕜)
    (g : E →ᵃ[𝕜] 𝕜) :
    ∑ x ∈ s, w x * (ω x - g x) = ∑ x ∈ s, w x * ω x - g (∑ x ∈ s, w x • x) := by
  have hg := s.map_affineCombination id w hw g
  rw [affineCombination_eq_linear_combination _ _ _ hw,
    affineCombination_eq_linear_combination _ _ _ hw] at hg
  simp only [id_eq, Function.comp_apply, smul_eq_mul] at hg
  rw [hg, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => mul_sub _ _ _

/-- A convex combination of points lies in the convex hull of any set that contains the points of
nonzero weight. -/
private theorem sum_smul_mem_convexHull {w : E → 𝕜} (hw₀ : ∀ x ∈ s, 0 ≤ w x)
    (hw : ∑ x ∈ s, w x = 1) {B : Set E} (hB : ∀ x ∈ s, w x ≠ 0 → x ∈ B) :
    ∑ x ∈ s, w x • x ∈ convexHull 𝕜 B := by
  rw [← sum_filter_of_ne (p := fun x => w x ≠ 0) fun x _ h hx => h (by rw [hx, zero_smul])]
  refine (convex_convexHull 𝕜 B).sum_mem (fun x hx => hw₀ x (mem_filter.1 hx).1) ?_ fun x hx =>
    subset_convexHull 𝕜 B (hB x (mem_filter.1 hx).1 (mem_filter.1 hx).2)
  rw [← hw]
  exact sum_filter_of_ne fun _ _ h => h

/-- A subset of an affinely independent lower face of a finite set is a lower face. -/
theorem IsLowerFace.of_subset (h : A.IsLowerFace ω s) (hA : A.Finite)
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (hts : t ⊆ s) : A.IsLowerFace ω t := by
  classical
  obtain ⟨hsA, g, hg, hlt⟩ := h
  -- Tilt `g` by a small multiple of an affine function that is `0` on `t` and `1` on `s \ t`.
  obtain ⟨f, hf⟩ := hs.exists_affineMap_apply_eq fun x => if (x : E) ∈ t then (0 : 𝕜) else 1
  have := hA.to_subtype
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_forall_mul_lt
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
theorem IsLowerFace.convexHull_inter_convexHull_subset (hs : A.IsLowerFace ω s)
    (ht : A.IsLowerFace ω t) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆ convexHull 𝕜 (s ∩ t : Set E) := by
  obtain ⟨hsA, g, hg, hglt⟩ := hs
  obtain ⟨htA, f, hf, hflt⟩ := ht
  rintro x ⟨hxs, hxt⟩
  obtain ⟨w, hw₀, hw, rfl⟩ := Finset.mem_convexHull'.1 hxs
  obtain ⟨v, hv₀, hv, hvx⟩ := Finset.mem_convexHull'.1 hxt
  -- The supporting functions lie below `ω`, so each is at most the other at the common point.
  have hfs (y : E) (hy : y ∈ s) : 0 ≤ w y * (ω y - f y) := by
    refine mul_nonneg (hw₀ y hy) (sub_nonneg.2 ?_)
    by_cases hyt : y ∈ t
    exacts [(hf y hyt).le, (hflt y (hsA hy) hyt).le]
  have hgt (y : E) (hy : y ∈ t) : 0 ≤ v y * (ω y - g y) := by
    refine mul_nonneg (hv₀ y hy) (sub_nonneg.2 ?_)
    by_cases hys : y ∈ s
    exacts [(hg y hys).le, (hglt y (htA hy) hys).le]
  have hgs : ∑ y ∈ s, w y * (ω y - g y) = 0 :=
    sum_eq_zero fun y hy => by rw [hg y hy, sub_self, mul_zero]
  have hft : ∑ y ∈ t, v y * (ω y - f y) = 0 :=
    sum_eq_zero fun y hy => by rw [hf y hy, sub_self, mul_zero]
  have h₁ := sum_nonneg hfs
  have h₂ := sum_nonneg hgt
  rw [sum_mul_sub_affineMap hw] at hgs h₁
  rw [sum_mul_sub_affineMap hv, hvx] at hft h₂
  have h0 : ∑ y ∈ s, w y * (ω y - f y) = 0 := by
    rw [sum_mul_sub_affineMap hw]
    linarith
  -- Hence `f` agrees with `ω` at every point of `s` of nonzero weight, so these points are in `t`.
  refine sum_smul_mem_convexHull hw₀ hw fun y hy hwy => ⟨hy, ?_⟩
  by_contra hyt
  have := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hfs).1 h0 y hy)).resolve_left hwy
  exact (hflt y (hsA hy) hyt).ne (sub_eq_zero.1 this).symm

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

/-- Some heights on a finite set `A` have only affinely independent lower faces and make every
point of `A` a lower face. -/
theorem Finite.exists_isLowerFace_singleton_and_affineIndependent (𝕜 : Type*) [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Module 𝕜 E] (hA : A.Finite) :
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
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_forall_mul_lt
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

/-- An affinely dependent subset of `s` has an affine dependence supported on it whose weighted
sum of heights is nonnegative. -/
private theorem exists_affine_dependence_sum_mul_nonneg (ω : E → 𝕜) (hts : t ⊆ s)
    (ht : ¬ AffineIndependent 𝕜 ((↑) : t → E)) : ∃ c : E → 𝕜, (∀ y ∉ t, c y = 0) ∧
      ∑ y ∈ s, c y • y = 0 ∧ ∑ y ∈ s, c y = 0 ∧ (∃ y ∈ s, c y ≠ 0) ∧
      0 ≤ ∑ y ∈ s, c y * ω y := by
  classical
  obtain ⟨c, hc, hc₀, ⟨y, hy, hcy⟩, hcω⟩ : ∃ c : E → 𝕜, ∑ y ∈ t, c y • y = 0 ∧ ∑ y ∈ t, c y = 0 ∧
      (∃ y ∈ t, c y ≠ 0) ∧ 0 ≤ ∑ y ∈ t, c y * ω y := by
    obtain ⟨c, hc, hc₀, hcne⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind ht
    rcases le_total 0 (∑ y ∈ t, c y * ω y) with h | h
    · exact ⟨c, hc, hc₀, hcne, h⟩
    · exact ⟨-c, by simp [hc], by simp [hc₀], by simpa using hcne, by simpa using h⟩
  have hst : s ∩ t = t := Finset.inter_eq_right.2 hts
  refine ⟨fun y => if y ∈ t then c y else 0, fun y hy => by simp [hy], ?_, ?_, ?_, ?_⟩
  · simpa [ite_smul, sum_ite_mem, hst] using hc
  · simpa [sum_ite_mem, hst] using hc₀
  · exact ⟨y, hts hy, by simpa [hy] using hcy⟩
  · simpa [ite_mul, sum_ite_mem, hst] using hcω

/-- Nonnegative weights on a finite set can be replaced by weights with affinely independent
support that have the same total and the same weighted sum of points, and at most the same
weighted sum of heights. -/
private theorem exists_affineIndependent_sum_mul_le (ω : E → 𝕜) (s : Finset E) {w : E → 𝕜}
    (hw₀ : 0 ≤ w) (hws : ∀ y ∉ s, w y = 0) :
    ∃ t ⊆ s, AffineIndependent 𝕜 ((↑) : t → E) ∧ ∃ v : E → 𝕜, 0 ≤ v ∧ (∀ y ∉ t, v y = 0) ∧
      ∑ y ∈ s, v y = ∑ y ∈ s, w y ∧ ∑ y ∈ s, v y • y = ∑ y ∈ s, w y • y ∧
      ∑ y ∈ s, v y * ω y ≤ ∑ y ∈ s, w y * ω y := by
  classical
  have hsupp {u : E → 𝕜} (hu : ∀ y ∉ s, u y = 0) :
      (s.filter (u · ≠ 0) : Set E) = Function.support u := by
    ext y
    simpa using fun h => by_contra fun hy => h (hu y hy)
  induction ht : s.filter (w · ≠ 0) using Finset.strongInduction generalizing w with
  | H t ih =>
  have hwt (y : E) : y ∈ t ↔ w y ≠ 0 := by
    rw [← ht, ← Finset.mem_coe, hsupp hws, Function.mem_support]
  have hts : t ⊆ s := ht ▸ filter_subset _ s
  by_cases hind : AffineIndependent 𝕜 ((↑) : t → E)
  · exact ⟨t, hts, hind, w, hw₀, fun y hy => by simpa [hwt] using hy, rfl, rfl, le_rfl⟩
  -- Moving along `-c` does not raise the height.
  obtain ⟨c, hct, hc, hc₀, hcne, hcω⟩ := exists_affine_dependence_sum_mul_nonneg ω hts hind
  have hcw (y : E) (hy : w y = 0) : c y = 0 := hct y (by simpa [hwt] using hy)
  have hcs (y : E) (hy : 0 < c y) : y ∈ s := by_contra fun h => hy.ne' (hcw y (hws y h))
  -- Move until a weight vanishes.
  obtain ⟨r, hr, hv₀, hlt⟩ := TauCeti.exists_pos_sub_smul_nonneg_support_ssubset hw₀
    (s.finite_toSet.subset hcs) hcw <| by
      obtain ⟨y, -, hy⟩ := exists_pos_of_sum_zero_of_exists_nonzero c hc₀ hcne
      exact ⟨y, hy⟩
  have hvs (y : E) (hy : y ∉ s) : (w - r • c) y = 0 := by simp [hws y hy, hcw y (hws y hy)]
  obtain ⟨t, hts, ht, v, hv, hvt, hv₁, hvx, hvω⟩ := ih (s.filter ((w - r • c) · ≠ 0))
    (by rwa [← ht, ← Finset.coe_ssubset, hsupp hws, hsupp hvs]) hv₀ hvs rfl
  refine ⟨t, hts, ht, v, hv, hvt, hv₁.trans ?_, hvx.trans ?_, hvω.trans ?_⟩
  · simp [← mul_sum, hc₀]
  · simp [sub_smul, mul_smul, ← smul_sum, hc]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc, sum_sub_distrib,
      ← mul_sum]
    linarith [mul_nonneg hr.le hcω]

/-- Among the convex combinations of the points of a finite set that represent a given point,
some combination has the least mean height. -/
private theorem exists_forall_sum_mul_le {s : Finset E} {x : E}
    (hx : x ∈ convexHull 𝕜 (s : Set E)) (ω : E → 𝕜) :
    ∃ w : E → 𝕜, (0 ≤ w ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x) ∧
      ∀ v : E → 𝕜, 0 ≤ v → (∀ y ∉ s, v y = 0) → ∑ y ∈ s, v y = 1 → ∑ y ∈ s, v y • y = x →
        ∑ y ∈ s, w y * ω y ≤ ∑ y ∈ s, v y * ω y := by
  classical
  -- An affinely independent support determines the weights, so it determines the mean height.
  let Z (t : Finset E) : Set 𝕜 := {z | AffineIndependent 𝕜 ((↑) : t → E) ∧ ∃ v : E → 𝕜,
    (∀ y ∉ t, v y = 0) ∧ (0 ≤ v ∧ ∑ y ∈ s, v y = 1 ∧ ∑ y ∈ s, v y • y = x) ∧
      ∑ y ∈ s, v y * ω y = z}
  have hZ : (⋃ t ∈ s.powerset, Z t).Finite := by
    refine s.powerset.finite_toSet.biUnion fun t ht => Set.Subsingleton.finite ?_
    have hts : t ⊆ s := Finset.mem_powerset.1 (Finset.mem_coe.1 ht)
    rintro _ ⟨ht, v, hvt, ⟨-, hv, hvx⟩, rfl⟩ _ ⟨-, u, hut, ⟨-, hu, hux⟩, rfl⟩
    have h1 {f : E → 𝕜} (hf : ∀ y ∉ t, f y = 0) : ∑ y ∈ t, f y = ∑ y ∈ s, f y :=
      sum_subset hts fun y _ hy => hf y hy
    have h2 {f : E → 𝕜} (hf : ∀ y ∉ t, f y = 0) : ∑ y ∈ t, f y • y = ∑ y ∈ s, f y • y :=
      sum_subset hts fun y _ hy => by rw [hf y hy, zero_smul]
    have h := ht.eq_of_sum_eq_sum_subtype (w₁ := v) (w₂ := u)
      (by rw [h1 hvt, h1 hut, hv, hu]) (by rw [h2 hvt, h2 hut, hvx, hux])
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ t
    exacts [by rw [h y hy], by rw [hvt y hy, hut y hy]]
  have hred (v : E → 𝕜) (hv₀ : 0 ≤ v) (hvs : ∀ y ∉ s, v y = 0) (hv : ∑ y ∈ s, v y = 1)
      (hvx : ∑ y ∈ s, v y • y = x) : ∃ z ∈ ⋃ t ∈ s.powerset, Z t, z ≤ ∑ y ∈ s, v y * ω y := by
    obtain ⟨t, hts, ht, u, hu₀, hut, hu, hux, huω⟩ :=
      exists_affineIndependent_sum_mul_le ω s hv₀ hvs
    exact ⟨_, Set.mem_biUnion (Finset.mem_powerset.2 hts)
      ⟨ht, u, hut, ⟨hu₀, hu.trans hv, hux.trans hvx⟩, rfl⟩, huω⟩
  obtain ⟨v, hv₀, hv, hvx⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨z₀, hz₀, -⟩ := hred (fun y => if y ∈ s then v y else 0)
    (fun y => by by_cases hy : y ∈ s <;> simp [hy, hv₀]) (fun y hy => by simp [hy])
    (by simpa [sum_ite_mem] using hv) (by simpa [ite_smul, sum_ite_mem] using hvx)
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image _ id hZ ⟨z₀, hz₀⟩
  simp only [Set.mem_iUnion, exists_prop] at hz
  obtain ⟨t, -, -, w, -, hw, rfl⟩ := hz
  refine ⟨w, hw, fun v hv₀ hvs hv hvx => ?_⟩
  obtain ⟨z, hz, hzv⟩ := hred v hv₀ hvs hv hvx
  exact (hmin z hz).trans hzv

/-- If `z` is the least mean height over `x`, then some linear functional is positive on the
upward direction and nonnegative on the lifted points relative to `(x, z)`. -/
private theorem exists_dual_nonneg_of_forall_le {s : Finset E} {ω : E → 𝕜} {x : E} {z : 𝕜}
    (hmin : ∀ v : E → 𝕜, 0 ≤ v → (∀ y ∉ s, v y = 0) → ∑ y ∈ s, v y = 1 →
      ∑ y ∈ s, v y • y = x → z ≤ ∑ y ∈ s, v y * ω y) :
    ∃ f : Module.Dual 𝕜 (E × 𝕜), 0 < f (0, 1) ∧ ∀ y ∈ s, 0 ≤ f (y - x, ω y - z) := by
  classical
  obtain ⟨μ, f, hμ₀, hμ, hf, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := 𝕜)
      (fun i : Option s => i.elim ((0, 1) : E × 𝕜) fun y => ((y : E) - x, ω y - z))
  refine ⟨f, ?_, fun y hy => hf (some ⟨y, hy⟩)⟩
  -- It suffices that the upward direction does not occur in the relation `μ`.
  suffices hnone : μ none = 0 by simpa [hnone] using hpos none
  by_contra hne
  have hμpos : 0 < μ none := (hμ₀ none).lt_of_ne' hne
  obtain ⟨v, hv, hvs⟩ : ∃ v : E → 𝕜, (∀ y : s, μ (some y) = v y) ∧ ∀ y ∉ s, v y = 0 :=
    ⟨fun y => if hy : y ∈ s then μ (some ⟨y, hy⟩) else 0, fun y => by simp,
      fun y hy => by simp [hy]⟩
  have hv₀ (y : E) : 0 ≤ v y := by
    by_cases hy : y ∈ s
    exacts [(hμ₀ (some ⟨y, hy⟩)).trans_eq (hv ⟨y, hy⟩), (hvs y hy).ge]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, hv,
    s.sum_coe_sort fun y => v y • ((y - x, ω y - z) : E × 𝕜)] at hμ
  have hμE : ∑ y ∈ s, v y • (y - x) = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hμ
  have hμω : μ none + ∑ y ∈ s, v y * (ω y - z) = 0 := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hμ
  -- Otherwise the other weights have positive total and give a combination of height below `z`.
  have hm : 0 < ∑ y ∈ s, v y := by
    refine (sum_nonneg fun y _ => hv₀ y).lt_of_ne' fun h => hne ?_
    have h0 := (sum_eq_zero_iff_of_nonneg fun y _ => hv₀ y).1 h
    rwa [sum_eq_zero fun y hy => by rw [h0 y hy, zero_mul], add_zero] at hμω
  set m := ∑ y ∈ s, v y
  have := hmin (fun y => m⁻¹ * v y) (fun y => mul_nonneg (inv_nonneg.2 hm.le) (hv₀ y))
    (fun y hy => by rw [hvs y hy, mul_zero]) (by rw [← mul_sum, inv_mul_cancel₀ hm.ne']) <| by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, sub_eq_zero] at hμE
      simp only [mul_smul, ← smul_sum]
      rw [hμE, inv_smul_smul₀ hm.ne']
  simp only [mul_assoc, ← mul_sum] at this
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hμω
  rw [← div_eq_inv_mul, le_div_iff₀ hm] at this
  linarith

/-- For a point `x` of the convex hull of a finite set, some affine function lies below the
heights on the set and agrees with them at points whose convex hull contains `x`. -/
private theorem exists_affineMap_le_mem_convexHull (s : Finset E) (ω : E → 𝕜) {x : E}
    (hx : x ∈ convexHull 𝕜 (s : Set E)) : ∃ g : E →ᵃ[𝕜] 𝕜, (∀ y ∈ s, g y ≤ ω y) ∧
      x ∈ convexHull 𝕜 {y | y ∈ s ∧ g y = ω y} := by
  obtain ⟨w, ⟨hw₀, hw, hwx⟩, hmin⟩ := exists_forall_sum_mul_le hx ω
  obtain ⟨f, hr, hf⟩ := exists_dual_nonneg_of_forall_le hmin
  set z := ∑ y ∈ s, w y * ω y with hz
  have hsplit (u : E) (c : 𝕜) : f (u, c) = f (u, 0) + c * f (0, 1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  -- Solve `f (y - x, g y - z) = 0` for an affine function `g`.
  let g : E →ᵃ[𝕜] 𝕜 := AffineMap.const 𝕜 E z - (f (0, 1))⁻¹ •
    (f ∘ₗ LinearMap.inl 𝕜 E 𝕜).toAffineMap.comp (AffineEquiv.vaddConst 𝕜 x).symm.toAffineMap
  have hg (y : E) : g y = z - (f (0, 1))⁻¹ * f (y - x, 0) := by simp [g]
  have hle (y : E) (hy : y ∈ s) : g y ≤ ω y := by
    have := mul_nonneg (inv_nonneg.2 hr.le) (hsplit _ _ ▸ hf y hy)
    rw [mul_add, mul_comm (ω y - z), inv_mul_cancel_left₀ hr.ne'] at this
    rw [hg]
    linarith
  -- The heights and `g` have the same mean for the optimal weights, so they agree on the support.
  refine ⟨g, hle, hwx ▸ sum_smul_mem_convexHull (fun y _ => hw₀ y) hw fun y hy hwy => ⟨hy, ?_⟩⟩
  have h0 : ∑ y ∈ s, w y * (ω y - g y) = 0 := by
    rw [sum_mul_sub_affineMap hw, hwx, hg, ← hz, sub_self, ← Prod.zero_eq_mk, map_zero]
    ring
  have := (sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (hw₀ y) (sub_nonneg.2 (hle y hy))).1 h0 y hy
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hwy)).symm

/-- The lower faces of a finite set cover its convex hull, for any heights. -/
theorem Finite.exists_isLowerFace_mem_convexHull (hA : A.Finite) (ω : E → 𝕜) {x : E}
    (hx : x ∈ convexHull 𝕜 A) :
    ∃ s : Finset E, A.IsLowerFace ω s ∧ x ∈ convexHull 𝕜 (s : Set E) := by
  classical
  obtain ⟨A, rfl⟩ := hA.exists_finset_coe
  obtain ⟨g, hle, hg⟩ := exists_affineMap_le_mem_convexHull A ω hx
  refine ⟨A.filter fun y => g y = ω y, ⟨by exact_mod_cast A.filter_subset _, g,
    fun y hy => (mem_filter.1 hy).2,
    fun y hy hyg => (hle y hy).lt_of_ne fun h => hyg (mem_filter.2 ⟨hy, h⟩)⟩, ?_⟩
  simpa using hg

end Field

end Set

namespace Geometry.SimplicialComplex

/-- A geometric simplicial complex is regular, or coherent, when for some heights every face is a
lower face of the vertex set: an affine function equals the heights on the face and is strictly
below them at the other vertices. -/
def IsRegular {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : SimplicialComplex 𝕜 E) : Prop :=
  ∃ ω : E → 𝕜, ∀ s ∈ K.faces, K.vertices.IsLowerFace ω s

/-- The characterization of regular complexes by heights. -/
theorem isRegular_iff {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {K : SimplicialComplex 𝕜 E} :
    K.IsRegular ↔ ∃ ω : E → 𝕜, ∀ s ∈ K.faces, K.vertices.IsLowerFace ω s := Iff.rfl

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A : Set E} {ω : E → 𝕜}

/-- The nonempty lower faces of a finite set `A`, for heights whose lower faces are affinely
independent, form a geometric simplicial complex. -/
def ofHeights (hA : A.Finite) (ω : E → 𝕜)
    (hω : ∀ s, A.IsLowerFace ω s → AffineIndependent 𝕜 ((↑) : s → E)) :
    SimplicialComplex 𝕜 E where
  faces := {s | s.Nonempty ∧ A.IsLowerFace ω s}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.of_subset hA (hω _ hs.2) hts⟩⟩
  indep hs := hω _ hs.2
  inter_subset_convexHull hs ht := hs.2.convexHull_inter_convexHull_subset ht.2

variable {hA : A.Finite} {hω : ∀ s, A.IsLowerFace ω s → AffineIndependent 𝕜 ((↑) : s → E)}

/-- The faces of `ofHeights` are the nonempty lower faces. -/
@[simp]
theorem mem_faces_ofHeights {s : Finset E} :
    s ∈ (ofHeights hA ω hω).faces ↔ s.Nonempty ∧ A.IsLowerFace ω s := Iff.rfl

/-- The vertices of `ofHeights` are the points that are lower faces. -/
@[simp]
theorem mem_vertices_ofHeights {x : E} :
    x ∈ (ofHeights hA ω hω).vertices ↔ A.IsLowerFace ω {x} := by
  simp [mem_vertices]

/-- The vertices of `ofHeights` are points of the given set. -/
theorem vertices_ofHeights_subset : (ofHeights hA ω hω).vertices ⊆ A := fun _ hx =>
  (mem_vertices_ofHeights.1 hx).subset (by simp)

/-- The complex `ofHeights` has finitely many faces. -/
theorem finite_faces_ofHeights : (ofHeights hA ω hω).faces.Finite :=
  hA.toFinset.powerset.finite_toSet.subset fun _ hs =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 fun _ hx => hA.mem_toFinset.2 (hs.2.subset hx))

/-- The underlying space of `ofHeights` is the convex hull of the given set. -/
@[simp]
theorem space_ofHeights : (ofHeights hA ω hω).space = convexHull 𝕜 A := by
  refine (Set.iUnion₂_subset fun s hs => convexHull_mono hs.2.subset).antisymm fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := hA.exists_isLowerFace_mem_convexHull ω hx
  exact mem_space_iff.2 ⟨s, ⟨by simpa using convexHull_nonempty_iff.1 ⟨x, hxs⟩, hs⟩, hxs⟩

/-- The complex `ofHeights` is regular. -/
theorem isRegular_ofHeights : (ofHeights hA ω hω).IsRegular :=
  ⟨ω, fun _ hs => hs.2.mono vertices_ofHeights_subset fun _ hx => mem_vertices_of_mem_faces hs hx⟩

/-- Every finite set is the vertex set of a regular triangulation of its convex hull with finitely
many faces. -/
theorem exists_isRegular_vertices_eq (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Module 𝕜 E] (hA : A.Finite) : ∃ K : SimplicialComplex 𝕜 E,
      K.faces.Finite ∧ K.vertices = A ∧ K.space = convexHull 𝕜 A ∧ K.IsRegular := by
  obtain ⟨ω, hsingle, hω⟩ := hA.exists_isLowerFace_singleton_and_affineIndependent 𝕜
  exact ⟨ofHeights hA ω hω, finite_faces_ofHeights, vertices_ofHeights_subset.antisymm
    fun a ha => mem_vertices_ofHeights.2 (hsingle a ha), space_ofHeights, isRegular_ofHeights⟩

end Geometry.SimplicialComplex
