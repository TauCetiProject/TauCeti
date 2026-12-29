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
* `Set.IsLowerFace.image`: lower faces are preserved by maps with an affine left inverse.
* `Set.Finite.exists_isLowerFace_mem_convexHull`: the convex hulls of the lower faces of a finite
  set cover its convex hull, for any heights.
* `Set.Finite.exists_pos_forall_isLowerFace_subset`: if some lower faces cover the convex hull of
  a finite set, every lower face for heights close enough to the given ones lies in one of them.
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

/-- Let `g` be an affine function that equals the heights `ω` on `t ⊆ A`, and let the convex hull
of `t` contain the barycenter of a lower face `s` for heights `ω'` that differ from `ω` by less than
`ε`. Then the mean of `ω - g` over `s` is at most `2 * ε`. -/
private theorem IsLowerFace.sum_sub_le {ω' : E → 𝕜} (hs : A.IsLowerFace ω' s) (hne : s.Nonempty)
    (htA : (t : Set E) ⊆ A) {g : E →ᵃ[𝕜] 𝕜} (hg : ∀ y ∈ t, g y = ω y) {ε : 𝕜}
    (hω' : ∀ a ∈ A, |ω' a - ω a| < ε)
    (hb : ∑ x ∈ s, (#s : 𝕜)⁻¹ • x ∈ convexHull 𝕜 (t : Set E)) :
    ∑ x ∈ s, (ω x - g x) ≤ #s * (2 * ε) := by
  obtain ⟨hsA, f, hf⟩ := isLowerFace_iff_le.1 hs
  have hcard : (0 : 𝕜) < #s := by exact_mod_cast hne.card_pos
  have hw : ∑ _x ∈ s, (#s : 𝕜)⁻¹ = 1 := by simp [hcard.ne']
  obtain ⟨v, hv₀, hv, hvb⟩ := Finset.mem_convexHull'.1 hb
  have hclose (x : E) (hx : x ∈ A) := abs_lt.1 (hω' x hx)
  have key : ∑ x ∈ s, (#s : 𝕜)⁻¹ * ω' x ≤ ∑ x ∈ s, (#s : 𝕜)⁻¹ * g x + ε :=
    calc ∑ x ∈ s, (#s : 𝕜)⁻¹ * ω' x = f (∑ x ∈ s, (#s : 𝕜)⁻¹ • x) := by
          rw [f.map_sum_smul_of_sum_eq_one s _ hw]
          exact sum_congr rfl fun x hx => by rw [(hf x (hsA hx)).2.2 hx, smul_eq_mul]
      _ = ∑ y ∈ t, v y * f y := by
          rw [← hvb, f.map_sum_smul_of_sum_eq_one t _ hv]
          rfl
      _ ≤ ∑ y ∈ t, v y * (g y + ε) := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
          (by linarith [(hf y (htA hy)).1, (hclose y (htA hy)).2, hg y hy]) (hv₀ y hy)
      _ = g (∑ y ∈ t, v y • y) + ε := by
          rw [g.map_sum_smul_of_sum_eq_one t _ hv]
          simp [mul_add, sum_add_distrib, ← sum_mul, hv]
      _ = ∑ x ∈ s, (#s : 𝕜)⁻¹ * g x + ε := by
          rw [hvb, g.map_sum_smul_of_sum_eq_one s _ hw]
          rfl
  rw [← mul_sum, ← mul_sum, inv_mul_le_iff₀ hcard, mul_add, mul_inv_cancel_left₀ hcard.ne'] at key
  have : ∑ x ∈ s, ω x ≤ ∑ x ∈ s, (ω' x + ε) :=
    sum_le_sum fun x hx => by linarith [(hclose x (hsA hx)).1]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
  rw [sum_sub_distrib]
  linarith

/-- **Small perturbations of the heights refine the subdivision.** Let `T` be a set of lower faces
of a finite set `A` whose convex hulls cover the convex hull of `A`. For all heights `ω'` close
enough to `ω` on `A`, every nonempty lower face is contained in a member of `T`. For `ω' = ω`, this
says that `T` contains all maximal lower faces. -/
theorem Finite.exists_pos_forall_isLowerFace_subset (hA : A.Finite) {T : Set (Finset E)}
    (hT : ∀ t ∈ T, A.IsLowerFace ω t)
    (hcov : convexHull 𝕜 A ⊆ ⋃ t ∈ T, convexHull 𝕜 (t : Set E)) :
    ∃ δ > 0, ∀ ω' : E → 𝕜, (∀ a ∈ A, |ω' a - ω a| < δ) → ∀ s : Finset E, s.Nonempty →
      A.IsLowerFace ω' s → ∃ t ∈ T, s ⊆ t := by
  classical
  have hTfin : T.Finite := hA.toFinset.powerset.finite_toSet.subset fun t ht =>
    Finset.mem_coe.2 <| Finset.mem_powerset.2 fun _ hx => hA.mem_toFinset.2 ((hT t ht).subset hx)
  have := hTfin.to_subtype
  have := hA.to_subtype
  choose g hg using fun t : T => (isLowerFace_iff_le.1 (hT t t.property)).2
  -- The perturbation must be small compared with the gaps between `ω` and the functions `g t`.
  obtain ⟨δ, hδ, hsmall⟩ := TauCeti.exists_pos_forall_mul_lt
    (fun _ : {p : T × A // (p.2 : E) ∉ p.1.val} => 2 * (#hA.toFinset : 𝕜))
    (d := fun p => ω p.val.2 - g p.val.1 p.val.2) fun ⟨⟨t, a⟩, hat⟩ =>
      sub_pos.2 ((hg t a a.property).1.lt_of_ne (mt (hg t a a.property).2.1 hat))
  obtain ⟨ε, hε, hεδ⟩ := exists_between hδ
  refine ⟨ε, hε, fun ω' hω' s hs hsl => ?_⟩
  have hcard : (0 : 𝕜) < #s := by exact_mod_cast hs.card_pos
  -- Some `t` in `T` has the barycenter of `s` in its convex hull.
  obtain ⟨t, htT, hbt⟩ := mem_iUnion₂.1 <| hcov <| (convex_convexHull 𝕜 A).sum_mem
    (fun _ _ => (inv_pos.2 hcard).le) (by simp [hcard.ne'])
    fun x hx => subset_convexHull 𝕜 A (hsl.subset hx)
  refine ⟨t, htT, fun a ha => by_contra fun hat => ?_⟩
  have hsum := hsl.sum_sub_le hs (hT t htT).subset
    (fun y hy => (hg ⟨t, htT⟩ y ((hT t htT).subset hy)).2.2 hy) hω' hbt
  have hsingle := single_le_sum (f := fun x => ω x - g ⟨t, htT⟩ x)
    (fun x hx => sub_nonneg.2 (hg ⟨t, htT⟩ x (hsl.subset hx)).1) ha
  have hcle : (#s : 𝕜) ≤ #hA.toFinset :=
    Nat.cast_le.2 (Finset.card_le_card fun x hx => hA.mem_toFinset.2 (hsl.subset hx))
  have := hsmall ε hε hεδ ⟨(⟨t, htT⟩, ⟨a, hsl.subset ha⟩), hat⟩
  dsimp only at this hsingle
  nlinarith

end Field

end Set
