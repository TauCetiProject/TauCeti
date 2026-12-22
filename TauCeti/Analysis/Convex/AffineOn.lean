/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.LinearCombination

/-!
# Maps preserving convex combinations

On a convex set `s`, a function is both convex and concave exactly when it preserves the convex
combinations of points of `s`: `f (a • x + b • y) = a • f x + b • f y` for `x, y ∈ s` and
`a, b ≥ 0` with `a + b = 1`. This recognizes the two properties from the affine combination
identity, for instance for a Lagrangian that is affine in each variable separately, whose
convexity and concavity feed Sion's minimax theorem.

A function of one variable that is both convex and concave on a set agrees there with an affine
function `x ↦ a * x + b` (`ConvexOn.exists_forall_eq_mul_add_of_concaveOn`), since its adjacent
slopes agree.

For a function defined only on the points of a convex set `K`, that is on the subtype `K`,
`TauCeti.IsAffineOn` is the corresponding condition: it preserves the convex combinations of two
points of `K`. A linear functional restricted to `K` satisfies it (`LinearMap.isAffineOn`).

A self-map `T : K → K` of a convex set `K` that satisfies `T (a • x + b • y) = a • T x + b • T y`
in `E`, for `x, y ∈ K` and `a, b ≥ 0` with `a + b = 1`, is an *affine self-map* of `K`; it is not
assumed to be the restriction of an affine map of `E`. It preserves every finite convex
combination of points of `K` (`TauCeti.apply_eq_sum_smul_of_affine`), and the common fixed points
of a family of affine self-maps of `K` form a convex subset of `E`
(`TauCeti.convex_image_biInter_fixedPoints`); in particular so do the points fixed by a monoid
acting on `K` by affine self-maps (`TauCeti.convex_image_fixedPoints`).
-/

public section

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
  [AddCommMonoid β] [PartialOrder β] [SMul 𝕜 β] {s : Set E} {f : E → β}

/-- On a convex set, a function is both convex and concave if and only if it preserves the
convex combinations of points of the set. The identity is only required for the combinations
used by `ConvexOn` and `ConcaveOn`, so it may fail off `s` and for coefficients outside
`[0, 1]`. -/
theorem Convex.convexOn_and_concaveOn_iff (hs : Convex 𝕜 s) :
    ConvexOn 𝕜 s f ∧ ConcaveOn 𝕜 s f ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ a b : 𝕜, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) = a • f x + b • f y :=
  ⟨fun h _ hx _ hy _ _ ha hb hab ↦ (h.1.2 hx hy ha hb hab).antisymm (h.2.2 hx hy ha hb hab),
    fun h ↦ ⟨⟨hs, fun x hx y hy a b ha hb hab ↦ (h x hx y hy a b ha hb hab).le⟩,
      ⟨hs, fun x hx y hy a b ha hb hab ↦ (h x hx y hy a b ha hb hab).ge⟩⟩⟩

/-- A function of one variable that is both convex and concave on a set `s` agrees on `s` with an
affine function `x ↦ a * x + b`. -/
theorem ConvexOn.exists_forall_eq_mul_add_of_concaveOn {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {s : Set 𝕜} {f : 𝕜 → 𝕜} (hf : ConvexOn 𝕜 s f)
    (hf' : ConcaveOn 𝕜 s f) : ∃ a b : 𝕜, ∀ x ∈ s, f x = a * x + b := by
  -- On three points `x < y < z` of `s` the two adjacent slopes agree.
  have hslope {x y z : 𝕜} (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
      (f y - f x) / (y - x) = (f z - f y) / (z - y) :=
    (hf.slope_mono_adjacent hx hz hxy hyz).antisymm (hf'.slope_anti_adjacent hx hz hxy hyz)
  rcases s.subsingleton_or_nontrivial with hs | ⟨p, hp, q, hq, hpq⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, f p, fun x hx ↦ by rw [hs hx hp, zero_mul, zero_add]⟩
  wlog hlt : p < q generalizing p q
  · exact this q hq p hp hpq.symm (hpq.lt_or_gt.resolve_left hlt)
  refine ⟨(f q - f p) / (q - p), f p - (f q - f p) / (q - p) * p, fun z hz ↦ ?_⟩
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hlt.ne'
  -- With cleared denominators: `(z, f z)` lies on the line through `(p, f p)` and `(q, f q)`.
  have hline : (f z - f p) * (q - p) = (f q - f p) * (z - p) := by
    rcases lt_trichotomy z p with hzp | rfl | hpz
    · have h := hslope hz hq hzp hlt
      rw [div_eq_div_iff (sub_ne_zero.2 hzp.ne') hqp] at h
      linear_combination -h
    · ring
    rcases lt_trichotomy z q with hzq | rfl | hqz
    · have h := hslope hp hq hpz hzq
      rw [div_eq_div_iff (sub_ne_zero.2 hpz.ne') (sub_ne_zero.2 hzq.ne')] at h
      linear_combination h
    · ring
    · have h := hslope hp hz hlt hqz
      rw [div_eq_div_iff hqp (sub_ne_zero.2 hqz.ne')] at h
      linear_combination -h
  have hz' : f z - f p = (f q - f p) * (z - p) / (q - p) := by
    rw [eq_div_iff hqp]
    exact hline
  linear_combination hz'

namespace TauCeti

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] {K : Set E}

/-- A function `a` on a convex set `K` is *affine* if it preserves convex combinations of two
points: `a (s • y + t • z) = s * a y + t * a z` for all `y, z ∈ K` and `s, t ≥ 0` with
`s + t = 1`. -/
def IsAffineOn (hKc : Convex 𝕜 K) (a : K → 𝕜) : Prop :=
  ∀ (y z : K) (s t : 𝕜) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1),
    a ⟨s • (y : E) + t • (z : E), hKc y.property z.property hs ht hst⟩ = s * a y + t * a z

/-- Unfolds `TauCeti.IsAffineOn`, for proving or using it outside this module. -/
theorem isAffineOn_iff {hKc : Convex 𝕜 K} {a : K → 𝕜} :
    IsAffineOn hKc a ↔ ∀ (y z : K) (s t : 𝕜) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1),
      a ⟨s • (y : E) + t • (z : E), hKc y.property z.property hs ht hst⟩ = s * a y + t * a z :=
  Iff.rfl

end TauCeti

/-- A linear functional restricted to a convex set is affine there. -/
theorem LinearMap.isAffineOn {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] {K : Set E} (φ : E →ₗ[𝕜] 𝕜) (hKc : Convex 𝕜 K) :
    TauCeti.IsAffineOn hKc fun y : K => φ y :=
  TauCeti.isAffineOn_iff.2 fun y z s t _ _ _ => by simp

open Function Set

namespace TauCeti

section FixedPoints

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] {K : Set E}
  {hKc : Convex 𝕜 K}

/-- The common fixed points of a family of affine self-maps of a convex set `K`, indexed by any
`u : Set ι`, form a convex subset of `E`. -/
theorem convex_image_biInter_fixedPoints {ι : Type*} {T : ι → K → K}
    (haff : ∀ i (x y : K) (a b : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T i ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T i x : E) + b • (T i y : E))
    (u : Set ι) : Convex 𝕜 (Subtype.val '' ⋂ i ∈ u, fixedPoints (T i)) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩, ?_, Subtype.coe_mk _ _⟩
  simp only [mem_iInter₂, mem_fixedPoints] at hx hy ⊢
  exact fun i hi ↦ Subtype.ext <| by
    simp only [haff i x y a b ha hb hab, (hx i hi).eq, (hy i hi).eq]

/-- If a monoid `M` acts on a convex set `K` by affine self-maps, the points of `K` fixed by every
element of `M` form a convex subset of `E`. Applied to the action of a subgroup, this gives the
convexity of the fixed points of a normal subgroup on which the solvable form of the
Markov–Kakutani theorem rests. -/
theorem convex_image_fixedPoints {M : Type*} [Monoid M] [MulAction M K]
    (haff : ∀ (g : M) (x y : K) (a b : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      ((g • (⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : K) : K) : E) =
        a • ((g • x : K) : E) + b • ((g • y : K) : E)) :
    Convex 𝕜 (Subtype.val '' MulAction.fixedPoints M K) := by
  have h : MulAction.fixedPoints M K = ⋂ g ∈ (univ : Set M), fixedPoints (g • · : K → K) := by
    ext x
    simp [MulAction.mem_fixedPoints, IsFixedPt]
  rw [h]
  exact convex_image_biInter_fixedPoints haff univ

end FixedPoints

section LinearOrderedField

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K : Set E} {hKc : Convex 𝕜 K}

/-- An affine self-map of a convex set `K` preserves every finite convex combination of points
of `K`: if `x = ∑ i ∈ s, w i • p i` with nonnegative weights of sum `1`, then
`T x = ∑ i ∈ s, w i • T (p i)`. -/
theorem apply_eq_sum_smul_of_affine {T : K → K}
    (haff : ∀ (x y : K) (a b : 𝕜) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      (T ⟨a • (x : E) + b • (y : E), hKc x.property y.property ha hb hab⟩ : E) =
        a • (T x : E) + b • (T y : E))
    {ι : Type*} (s : Finset ι) {w : ι → 𝕜} {p : ι → K} (hw₀ : ∀ i ∈ s, 0 ≤ w i)
    (hw₁ : ∑ i ∈ s, w i = 1) {x : K} (hx : (x : E) = ∑ i ∈ s, w i • (p i : E)) :
    (T x : E) = ∑ i ∈ s, w i • (T (p i) : E) := by
  -- The graph of `T` is convex in `E × E`, so it contains the combination of the points
  -- `(p i, T (p i))`; its first coordinate pins that point of the graph to `(x, T x)`.
  have hgraph : Convex 𝕜 (range fun y : K ↦ ((y : E), (T y : E))) := by
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ a b ha hb hab
    refine ⟨⟨a • (y : E) + b • (z : E), hKc y.property z.property ha hb hab⟩, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, ← haff y z a b ha hb hab]
  obtain ⟨y, hy⟩ := hgraph.sum_mem hw₀ hw₁ fun i _ ↦ mem_range_self (p i)
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] at hy
  obtain rfl : y = x := Subtype.ext (hy.1.trans hx.symm)
  exact hy.2

end LinearOrderedField

end TauCeti
