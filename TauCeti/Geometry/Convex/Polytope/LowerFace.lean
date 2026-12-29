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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Geometry.Convex.LinearProgramming.ConvexCombination
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Lower faces of lifted point sets

Lift the points of a set `A` in a vector space `E` to heights `ω : E → 𝕜`. A finite set `s ⊆ A` is
a *lower face* of the lifted set when an affine function agrees with `ω` on `s` and is strictly
below `ω` at every other point of `A`. The geometric cells of the regular subdivision of
`convexHull 𝕜 A` induced by `ω` are the convex hulls of the lower faces of a finite set `A`.

## Main definitions

* `Set.IsLowerFace A ω s`: the finite set `s` is a lower face of `A` for the heights `ω`.

## Main statements

* `Set.isLowerFace_iff_le`: a lower face consists of the points where an affine function below the
  heights on `A` equals them.
* `Set.IsLowerFace.convexHull_inter_convexHull`: the convex hulls of two lower faces meet in the
  convex hull of their intersection.
* `Set.IsLowerFace.of_subset`: a subset of an affinely independent lower face of a finite set is a
  lower face.
* `Set.isLowerFace_sum_mul_sq`: if no point of `A` lies strictly between the hyperplanes
  `f a = l a` and `f a = u a`, the points of `A` in all the slabs `l a ≤ f a ≤ u a` form a lower
  face for the heights `∑ a, w a * f a ^ 2` with positive weights `w a`.
* `Set.IsLowerFace.image`: lower faces are preserved by maps with an affine left inverse.
* `Set.Finite.exists_isLowerFace_mem_convexHull`: the convex hulls of the lower faces of a finite
  set cover its convex hull, for any heights.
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

/-- A finite set `s ⊆ A` is a lower face of `A` exactly when some affine function is at most `ω` on
`A` and equals `ω` at a point of `A` exactly when the point lies in `s`. -/
theorem isLowerFace_iff_le : A.IsLowerFace ω s ↔
    ↑s ⊆ A ∧ ∃ g : E →ᵃ[𝕜] 𝕜, ∀ x ∈ A, g x ≤ ω x ∧ (g x = ω x ↔ x ∈ s) := by
  refine and_congr_right fun hsA => exists_congr fun g => ⟨fun ⟨hg, hlt⟩ x hx => ?_, fun h =>
    ⟨fun x hx => (h x (hsA hx)).2.2 hx, fun x hx hxs => (h x hx).1.lt_of_ne (mt (h x hx).2.1 hxs)⟩⟩
  by_cases hxs : x ∈ s
  · simp [hg x hxs, hxs]
  · simp [(hlt x hx hxs).le, (hlt x hx hxs).ne, hxs]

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

/-- The image of a lower face under a map `f` with an affine left inverse `r` on `A` is a lower
face of the image of `A`, for the heights carried over by `r`. -/
theorem IsLowerFace.image {F : Type*} [AddCommGroup F] [Module 𝕜 F] [DecidableEq F]
    (h : A.IsLowerFace ω s) {f : E → F} {r : F →ᵃ[𝕜] E} (hr : LeftInvOn r f A) :
    (f '' A).IsLowerFace (ω ∘ r) (s.image f) := by
  obtain ⟨hsA, g, hg, hlt⟩ := h
  refine ⟨by simpa using image_mono hsA, g.comp r, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    intro x hx
    simp [hr (hsA hx), hg x hx]
  · rintro _ ⟨x, hx, rfl⟩ hxs
    simpa [hr hx] using hlt x hx fun h => hxs (Finset.mem_image_of_mem f h)

end Ring

/-- **Slabs cut out lower faces.** Let `f a` be finitely many affine functions such that no point of
`A` lies strictly between the hyperplanes `f a = l a` and `f a = u a`, where `l a ≤ u a`. Then the
points of `A` in all the slabs `l a ≤ f a ≤ u a` form a lower face of `A` for the heights
`∑ a, w a * f a ^ 2` with positive weights `w a`, which do not depend on `l` and `u`. -/
theorem isLowerFace_sum_mul_sq {𝕜 E ι : Type*} [CommRing 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι] {A : Set E} {s : Finset E}
    {f : ι → E →ᵃ[𝕜] 𝕜} {w l u : ι → 𝕜} (hw : ∀ a, 0 < w a) (hlu : ∀ a, l a ≤ u a) (hsA : ↑s ⊆ A)
    (hA : ∀ x ∈ A, ∀ a, f a x ≤ l a ∨ u a ≤ f a x)
    (hs : ∀ x ∈ A, x ∈ s ↔ ∀ a, f a x ∈ Icc (l a) (u a)) :
    A.IsLowerFace (fun x => ∑ a, w a * f a x ^ 2) s := by
  -- The parabola `t ^ 2` is at least its secant `(l a + u a) * t - l a * u a` at the values `t` of
  -- `f a` on `A`, with equality on the slab.
  have hmul (x : E) (hx : x ∈ A) (a : ι) : 0 ≤ w a * ((f a x - l a) * (f a x - u a)) := by
    refine mul_nonneg (hw a).le ?_
    obtain h | h := hA x hx a
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hlu a])
    · exact mul_nonneg (by linarith [hlu a]) (by linarith)
  refine isLowerFace_iff_le.2 ⟨hsA,
    ∑ a, w a • ((l a + u a) • f a - AffineMap.const 𝕜 E (l a * u a)), fun x hx => ?_⟩
  have hg : ∑ a, w a * f a x ^ 2 - (∑ a, w a • ((l a + u a) • f a -
      AffineMap.const 𝕜 E (l a * u a))) x = ∑ a, w a * ((f a x - l a) * (f a x - u a)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, AffineMap.const_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨sub_nonneg.1 (hg ▸ Finset.sum_nonneg fun a _ => hmul x hx a), ?_⟩
  rw [eq_comm, ← sub_eq_zero, hg, Finset.sum_eq_zero_iff_of_nonneg fun a _ => hmul x hx a, hs x hx]
  refine ⟨fun h a => ?_, fun h a _ => ?_⟩
  · obtain h | h := mul_eq_zero.1 ((mul_eq_zero_iff_left (hw a).ne').1 (h a (Finset.mem_univ a)))
    · exact ⟨by linarith, by linarith [hlu a]⟩
    · exact ⟨by linarith [hlu a], by linarith⟩
  · obtain h' | h' := hA x hx a
    · rw [h'.antisymm (h a).1, sub_self, zero_mul, mul_zero]
    · rw [(h a).2.antisymm h', sub_self, mul_zero, mul_zero]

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
  -- The supporting functions `g` of `s` and `f` of `t` lie below `ω` on `A`.
  obtain ⟨hsA, g, hg⟩ := isLowerFace_iff_le.1 hs
  obtain ⟨htA, f, hf⟩ := isLowerFace_iff_le.1 ht
  rintro x ⟨hxs, hxt⟩
  obtain ⟨w, hw₀, hw, rfl⟩ := Finset.mem_convexHull'.1 hxs
  obtain ⟨v, hv₀, hv, hvx⟩ := Finset.mem_convexHull'.1 hxt
  have hmean {r : Finset E} {u : E → 𝕜} (hu : ∑ y ∈ r, u y = 1) (h : E →ᵃ[𝕜] 𝕜) :
      h (∑ y ∈ r, u y • y) = ∑ y ∈ r, u y * h y := by
    simpa using h.map_sum_smul_of_sum_eq_one r id hu
  -- Since `f` equals `ω` on `t`, the weights on `t` show `g ≤ f` at the common point.
  have hgap : ∑ y ∈ s, w y * ω y ≤ f (∑ y ∈ s, w y • y) :=
    calc ∑ y ∈ s, w y * ω y = ∑ y ∈ s, w y * g y :=
        sum_congr rfl fun y hy => by rw [(hg y (hsA hy)).2.2 hy]
      _ = g (∑ y ∈ s, w y • y) := (hmean hw g).symm
      _ = ∑ y ∈ t, v y * g y := by rw [← hvx, hmean hv]
      _ ≤ ∑ y ∈ t, v y * f y := sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left
          ((hg y (htA hy)).1.trans_eq ((hf y (htA hy)).2.2 hy).symm) (hv₀ y hy)
      _ = f (∑ y ∈ s, w y • y) := by rw [← hvx, hmean hv]
  -- Hence the points of `s` of nonzero weight are points where `f` equals `ω`, that is, in `t`.
  refine convexHull_mono ?_ (TauCeti.sum_smul_mem_convexHull_of_sum_mul_le hw₀ hw
    (fun y hy => (hf y (hsA hy)).1) hgap)
  exact fun y ⟨hy, hfy⟩ => ⟨hy, (hf y (hsA hy)).2.1 hfy⟩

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
    (fun s : D => TauCeti.affineInterpolationSubmodule 𝕜 𝕜 (s.val : Set E)) fun s hs =>
      s.property.2 (TauCeti.affineInterpolationSubmodule_eq_top_iff.1 hs)
  -- For each dependent subset, at most one perturbation `φ ^ 2 + ε τ` is affine on it.
  have hbad : {ε : 𝕜 | ∃ s : D, (fun x => φ x ^ 2 + ε * τ x) ∈
      TauCeti.affineInterpolationSubmodule 𝕜 𝕜 (s.val : Set E)}.Finite := by
    rw [Set.ofPred_exists]
    refine Set.finite_iUnion fun s => Set.Subsingleton.finite fun ε hε η hη => ?_
    by_contra hne
    refine hτ s ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 ?_)
    convert Submodule.sub_mem _ hε hη using 1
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
    exact hεbad ⟨⟨s, Finset.mem_powerset.2 fun x hx => hA.mem_toFinset.2 (hsA hx), hind⟩,
      TauCeti.mem_affineInterpolationSubmodule.2 ⟨g, hg⟩⟩

/-- For any heights on a finite set `A` and any point of the convex hull of `A`, some lower face
of `A` contains the point in its convex hull. -/
theorem Finite.exists_isLowerFace_mem_convexHull (hA : A.Finite) (ω : E → 𝕜) {x : E}
    (hx : x ∈ convexHull 𝕜 A) :
    ∃ s : Finset E, A.IsLowerFace ω s ∧ x ∈ convexHull 𝕜 (s : Set E) := by
  classical
  obtain ⟨A, rfl⟩ := hA.exists_finset_coe
  -- Linear programming duality gives an affine function below the heights that agrees with them at
  -- points whose convex hull contains `x`. All the points where it agrees form the lower face.
  obtain ⟨g, hle, hg⟩ := A.exists_affineMap_le_mem_convexHull ω hx
  refine ⟨A.filter fun y => g y = ω y, isLowerFace_iff_le.2 ⟨by exact_mod_cast A.filter_subset _,
    g, fun y hy => ⟨hle y hy, by simp [Finset.mem_coe.1 hy]⟩⟩, by simpa using hg⟩

end Field

end Set
