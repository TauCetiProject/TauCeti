/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Strict.Extreme
public import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Extreme subsets and convex combinations

Over an ordered semiring and additive commutative monoid, injective linear maps preserve and
reflect extreme subsets (`LinearMap.isExtreme_image_iff`, and
`LinearMap.isExtreme_image_iff_of_injOn` when injectivity holds only on the convex hull of the
ambient set) and commute with taking extreme points (`LinearMap.image_extremePoints`). If an extreme
subset meets a closed segment between two points of the ambient set, it contains at least one
endpoint (`IsExtreme.mem_or_mem_of_mem_segment`), so an extreme point on a segment is one of its
ends (`TauCeti.eq_or_eq_of_mem_extremePoints_of_mem_segment`). A point of a set is not extreme
exactly when it lies in the open segment between two distinct points of the set
(`TauCeti.notMem_extremePoints_iff`). A point of an extreme subset `B` in
the convex hull of `s` lies in the convex hull of `s ∩ B` whenever `convexHull 𝕜 s ⊆ A`
(`IsExtreme.convexHull_inter_subset`); this is how a triangulation of a convex set restricts to
each of its faces. These results require no ring or group structure, so they apply in particular
to measures with scalars in `ℝ≥0∞`.

Over a strictly ordered semiring, the maximizers of a linear functional on a set form an extreme
subset (`LinearMap.isExtreme_setOf_eq_of_le`), the maximizers on `convexHull 𝕜 A` are the convex
hull of the maximizers on `A` (`LinearMap.setOf_mem_convexHull_eq_of_le`), a point of `A` that
strictly maximizes a linear functional on `A` is an extreme point of `convexHull 𝕜 A`
(`TauCeti.mem_extremePoints_convexHull_of_strict_max`), and nonnegative finitely supported weight
families supported in `s` form an extreme subset of all nonnegative finitely supported weight
families (`TauCeti.isExtreme_Ici_zero_inter_supported`). Likewise the members of any set of
nonnegative weight families with support in `I` form an extreme subset of that set, with no
finiteness of the supports (`TauCeti.isExtreme_setOf_support_subset`). The highest point of a set
`C ⊆ E × F` over an extreme point of a set containing the projection of `C` to `E` is an extreme
point of `C` (`TauCeti.mk_mem_extremePoints_of_forall_le`). Over a strictly ordered ring, every
subfamily of an affinely independent family spans an extreme subset of its convex hull
(`AffineIndependent.isExtreme_convexHull`), with vertex-intersection form
`AffineIndependent.isExtreme_convexHull_inter`; thus every face of a simplex is extreme without
topological, field, linear-order, or finite-dimensional assumptions.

Over a linearly ordered field, of three extreme points of a collinear set two coincide
(`Collinear.eq_or_eq_or_eq_of_mem_extremePoints`), so the extreme points of a collinear set, at
most its two ends, are affinely independent (`Collinear.affineIndependent_extremePoints`).

Over a linearly ordered field, an extreme subset `B` of `A` absorbs every point with strictly
positive weight in a nonnegative convex combination that lands in `B`, as long as the convex hull
of the combined points lies in `A` (`IsExtreme.mem_of_centerMass_mem`); its finite-set form with
strictly positive weights is `IsExtreme.subset_of_centerMass_mem`. The convex hull of a nonempty
finite set has an extreme point (`Set.Finite.extremePoints_convexHull_nonempty`), with no topology
or finite dimension.

Over a linearly ordered field with the order topology, an extreme subset meeting the intrinsic
interior of its ambient set is the whole set (`IsExtreme.eq_of_mem_intrinsicInterior`); hence
proper extreme subsets lie in the intrinsic frontier, without convexity or finite dimension.

In a cancellative additive commutative monoid, an extreme point `p + q` of a Minkowski sum `P + Q`,
with `p ∈ P` and `q ∈ Q`, has extreme
summands (`TauCeti.mem_extremePoints_of_add_mem_extremePoints_add_left` and `_right`), and over a
linearly ordered semifield this decomposition is unique
(`TauCeti.eq_and_eq_of_add_eq_of_mem_extremePoints_add`). Thus over a linearly ordered field an
extreme point of `convexHull 𝕜 A + convexHull 𝕜 B` is `a + b` for exactly one pair `a ∈ A`, `b ∈ B`
(`TauCeti.existsUnique_add_of_mem_extremePoints`).

The extreme rays `A.extremeRays 𝕜` of a set `A` are the closed half-lines that are extreme subsets
of `A`. In a torsion-free module over a linearly ordered ring, each of them starts at an extreme
point of `A`
(`Set.exists_mem_extremePoints_of_mem_extremeRays`).

Over a linearly ordered field, a point `x` outside the convex hull of `T` is an extreme point of
the convex hull of `insert x T` (`TauCeti.mem_extremePoints_convexHull_insert`), and the convex hull
of a finite set is the convex hull of its extreme points
(`Set.Finite.convexHull_extremePoints_convexHull`).

A `0`-`1` point of a set of real functions contained in the unit cube is an extreme point of that
set (`TauCeti.indicator_one_mem_extremePoints`). No finiteness of the index type is needed.
-/

public section

open Set

section OrderedSemiring

section MulActionWithZero

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [MulActionWithZero 𝕜 E]

/-- If an extreme subset `B` of `A` meets the segment between two points of `A`, then at least one
of the two endpoints lies in `B`. -/
theorem IsExtreme.mem_or_mem_of_mem_segment {A B : Set E} (hAB : IsExtreme 𝕜 A B) {a b x : E}
    (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ B) (h : x ∈ segment 𝕜 a b) : a ∈ B ∨ b ∈ B := by
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := h
  rcases hd.eq_or_lt with rfl | hd'
  · rw [add_zero] at hcd
    exact Or.inl (by simpa [hcd] using hx)
  rcases hc.eq_or_lt with rfl | hc'
  · rw [zero_add] at hcd
    exact Or.inr (by simpa [hcd] using hx)
  exact Or.inl (hAB.left_mem_of_mem_openSegment ha hb hx ⟨c, d, hc', hd', hcd, rfl⟩)

/-- An extreme point of `A` on the segment between two points of `A` is one of the two ends. -/
theorem TauCeti.eq_or_eq_of_mem_extremePoints_of_mem_segment {A : Set E} {a b x : E}
    (hx : x ∈ A.extremePoints 𝕜) (ha : a ∈ A) (hb : b ∈ A) (h : x ∈ segment 𝕜 a b) :
    x = a ∨ x = b :=
  ((isExtreme_singleton.2 hx).mem_or_mem_of_mem_segment ha hb rfl h).imp Eq.symm Eq.symm

end MulActionWithZero

section Module

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- A point of an extreme subset `B` of `A` which is a convex combination of points of `s` is a
convex combination of the points of `s` lying in `B`, provided the convex hull of `s` lies in
`A`. -/
theorem IsExtreme.convexHull_inter_subset {A B : Set E} (hAB : IsExtreme 𝕜 A B) {s : Set E}
    (hsA : convexHull 𝕜 s ⊆ A) : convexHull 𝕜 s ∩ B ⊆ convexHull 𝕜 (s ∩ B) := by
  have hconv : Convex 𝕜 ((convexHull 𝕜 s \ B) ∪ convexHull 𝕜 (s ∩ B)) := by
    have hsub : (convexHull 𝕜 s \ B) ∪ convexHull 𝕜 (s ∩ B) ⊆ convexHull 𝕜 s :=
      union_subset sdiff_subset (convexHull_mono inter_subset_left)
    intro x hx y hy a b ha hb hab
    have hxA : x ∈ A := hsA (hsub hx)
    have hyA : y ∈ A := hsA (hsub hy)
    have hz : a • x + b • y ∈ convexHull 𝕜 s :=
      convex_convexHull 𝕜 s (hsub hx) (hsub hy) ha hb hab
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using hy
    rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab
      simpa [hab] using hx
    have hseg : a • x + b • y ∈ openSegment 𝕜 x y := ⟨a, b, ha', hb', hab, rfl⟩
    rcases hx with ⟨-, hxB⟩ | hx
    · exact Or.inl ⟨hz, fun hzB ↦ hxB (hAB.left_mem_of_mem_openSegment hxA hyA hzB hseg)⟩
    rcases hy with ⟨-, hyB⟩ | hy
    · exact Or.inl ⟨hz, fun hzB ↦ hyB (hAB.right_mem_of_mem_openSegment hxA hyA hzB hseg)⟩
    exact Or.inr (convex_convexHull 𝕜 (s ∩ B) hx hy ha hb hab)
  have hHull : convexHull 𝕜 s ⊆ (convexHull 𝕜 s \ B) ∪ convexHull 𝕜 (s ∩ B) :=
    convexHull_min (fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inr (subset_convexHull 𝕜 _ ⟨hx, hxB⟩)
      · exact Or.inl ⟨subset_convexHull 𝕜 _ hx, hxB⟩) hconv
  rintro x ⟨hx, hxB⟩
  exact (hHull hx).resolve_left fun h ↦ h.2 hxB

/-- A point of `A` fails to be an extreme point of `A` if and only if it lies in the open segment
between two distinct points of `A`. -/
theorem TauCeti.notMem_extremePoints_iff {A : Set E} {x : E} (hx : x ∈ A) :
    x ∉ A.extremePoints 𝕜 ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ x ∈ openSegment 𝕜 a b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [mem_extremePoints_iff_left, hx, true_and, not_forall] at h
    obtain ⟨a, ha, b, hb, hxab, hax⟩ := h
    refine ⟨a, ha, b, hb, ?_, hxab⟩
    rintro rfl
    obtain ⟨s, t, -, -, hst, rfl⟩ := hxab
    rw [← add_smul, hst, one_smul] at hax
    exact hax rfl
  · rintro ⟨a, ha, b, hb, hab, hxab⟩ h
    obtain ⟨rfl, h'⟩ := (mem_extremePoints.1 h).2 a ha b hb hxab
    exact hab h'.symm

section LinearMap

variable {F : Type*} [AddCommMonoid F] [Module 𝕜 F]

/-- A linear map that is injective on `convexHull 𝕜 A` preserves and reflects extremality of
subsets of `A`. -/
theorem LinearMap.isExtreme_image_iff_of_injOn (f : E →ₗ[𝕜] F) {A B : Set E}
    (hBA : B ⊆ A) (hf : InjOn f (convexHull 𝕜 A)) :
    IsExtreme 𝕜 (f '' A) (f '' B) ↔ IsExtreme 𝕜 A B := by
  have hseg {x y z : E} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
      f z ∈ openSegment 𝕜 (f x) (f y) ↔ z ∈ openSegment 𝕜 x y :=
    ⟨fun ⟨a, b, ha, hb, hab, h⟩ ↦
        ⟨a, b, ha, hb, hab,
          hf (convex_convexHull 𝕜 A (subset_convexHull 𝕜 A hx) (subset_convexHull 𝕜 A hy)
            ha.le hb.le hab) (subset_convexHull 𝕜 A hz)
            (by simpa only [map_add, map_smul] using h)⟩,
      fun ⟨a, b, ha, hb, hab, h⟩ ↦
        ⟨a, b, ha, hb, hab, by simpa only [map_add, map_smul] using congrArg f h⟩⟩
  have hfA : InjOn f A := hf.mono (subset_convexHull 𝕜 A)
  simp only [isExtreme_iff, hBA, image_mono hBA, true_and, forall_mem_image]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ forall₂_congr fun z hz ↦ ?_
  rw [hseg hx hy (hBA hz), hfA.mem_image_iff hBA hx]

/-- An injective linear map preserves and reflects extreme subsets. -/
theorem LinearMap.isExtreme_image_iff (f : E →ₗ[𝕜] F) (hf : Function.Injective f) {A B : Set E} :
    IsExtreme 𝕜 (f '' A) (f '' B) ↔ IsExtreme 𝕜 A B := by
  by_cases hBA : B ⊆ A
  · exact f.isExtreme_image_iff_of_injOn hBA hf.injOn
  · exact iff_of_false (fun h ↦ hBA ((image_subset_image_iff hf).1 h.subset))
      (fun h ↦ hBA h.subset)

/-- An injective linear map commutes with taking extreme points. -/
theorem LinearMap.image_extremePoints (f : E →ₗ[𝕜] F) (hf : Function.Injective f) (A : Set E) :
    f '' A.extremePoints 𝕜 = (f '' A).extremePoints 𝕜 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [← isExtreme_singleton, ← image_singleton, f.isExtreme_image_iff hf] using hx
  · intro hy
    obtain ⟨x, -, rfl⟩ := extremePoints_subset hy
    exact ⟨x,
      by simpa only [← isExtreme_singleton, ← image_singleton, f.isExtreme_image_iff hf] using hy,
      rfl⟩

end LinearMap

end Module

end OrderedSemiring

section MinkowskiSum

open scoped Pointwise

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCancelCommMonoid E] [Module 𝕜 E]
  {P Q : Set E} {p q : E}

/-- If `p + q` is an extreme point of the Minkowski sum `P + Q`, with `p ∈ P` and `q ∈ Q`, then
`p` is an extreme point of `P`. -/
theorem TauCeti.mem_extremePoints_of_add_mem_extremePoints_add_left (hp : p ∈ P) (hq : q ∈ Q)
    (h : p + q ∈ (P + Q).extremePoints 𝕜) : p ∈ P.extremePoints 𝕜 := by
  refine mem_extremePoints.2 ⟨hp, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have hseg' : a • x₁ + b • x₂ + q ∈ openSegment 𝕜 (x₁ + q) (x₂ + q) :=
    ⟨a, b, ha, hb, hab, by rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]⟩
  obtain ⟨h₁, h₂⟩ :=
    (mem_extremePoints.1 h).2 _ (add_mem_add hx₁ hq) _ (add_mem_add hx₂ hq) hseg'
  exact ⟨add_right_cancel h₁, add_right_cancel h₂⟩

/-- If `p + q` is an extreme point of the Minkowski sum `P + Q`, with `p ∈ P` and `q ∈ Q`, then
`q` is an extreme point of `Q`. -/
theorem TauCeti.mem_extremePoints_of_add_mem_extremePoints_add_right (hp : p ∈ P) (hq : q ∈ Q)
    (h : p + q ∈ (P + Q).extremePoints 𝕜) : q ∈ Q.extremePoints 𝕜 := by
  rw [add_comm P, add_comm p] at h
  exact TauCeti.mem_extremePoints_of_add_mem_extremePoints_add_left hq hp h

end MinkowskiSum

section StrictOrderedSemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E]

/-- The set of points of `A` where a linear functional achieves an upper bound `c` on `A` is an
extreme subset of `A`. -/
theorem LinearMap.isExtreme_setOf_eq_of_le {A : Set E} (f : E →ₗ[𝕜] 𝕜) {c : 𝕜}
    (hf : ∀ x ∈ A, f x ≤ c) : IsExtreme 𝕜 A {x ∈ A | f x = c} := by
  refine ⟨fun _ h ↦ h.1, fun x hx y hy z hz ⟨a, b, ha, hb, hab, hmix⟩ ↦ ⟨hx, ?_⟩⟩
  refine (hf x hx).eq_or_lt.resolve_right fun hlt ↦ ?_
  have hlt' : a * f x + b * f y < c := calc
    a * f x + b * f y < a * c + b * c :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left (hf y hy) hb.le)
    _ = (a + b) * c := (add_mul a b c).symm
    _ = c := by rw [hab, one_mul]
  exact hlt'.ne (by simpa only [map_add, map_smul, smul_eq_mul, hz.2] using congrArg f hmix)

/-- If a linear functional is at most `c` on `A`, then the points of the convex hull of `A` at which
it equals `c` are the convex combinations of the points of `A` at which it equals `c`. -/
theorem LinearMap.setOf_mem_convexHull_eq_of_le {A : Set E} (f : E →ₗ[𝕜] 𝕜) {c : 𝕜}
    (hf : ∀ x ∈ A, f x ≤ c) :
    {x ∈ convexHull 𝕜 A | f x = c} = convexHull 𝕜 {x ∈ A | f x = c} := by
  have hle : ∀ x ∈ convexHull 𝕜 A, f x ≤ c := fun x hx ↦
    convexHull_min (t := f ⁻¹' Iic c) hf ((convex_Iic c).linear_preimage f) hx
  refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min
    (fun x hx ↦ ⟨subset_convexHull 𝕜 A hx.1, hx.2⟩)
    ((convex_convexHull 𝕜 A).inter ((convex_singleton c).linear_preimage f)))
  have hsub : A ∩ {y ∈ convexHull 𝕜 A | f y = c} ⊆ {y ∈ A | f y = c} := fun y hy ↦ ⟨hy.1, hy.2.2⟩
  exact convexHull_mono hsub
    ((f.isExtreme_setOf_eq_of_le hle).convexHull_inter_subset Subset.rfl ⟨hx.1, hx⟩)

/-- A point of `A` at which a linear functional takes a strict maximum on `A` is an extreme point
of `convexHull 𝕜 A`, without any topological or finite-dimensional assumption. -/
theorem TauCeti.mem_extremePoints_convexHull_of_strict_max {A : Set E} {p : E} (hp : p ∈ A)
    (f : E →ₗ[𝕜] 𝕜) (hf : ∀ q ∈ A, q ≠ p → f q < f p) :
    p ∈ (convexHull 𝕜 A).extremePoints 𝕜 := by
  have hle : ∀ q ∈ A, f q ≤ f p := fun q hq ↦
    (eq_or_ne q p).elim (fun h ↦ (congrArg f h).le) fun h ↦ (hf q hq h).le
  have hmax : {q ∈ A | f q = f p} = {p} :=
    Subset.antisymm (fun q hq ↦ by_contra fun hne ↦ (hf q hq.1 hne).ne hq.2)
      (singleton_subset_iff.2 ⟨hp, rfl⟩)
  have hsub : {q ∈ convexHull 𝕜 A | f q = f p} = {p} := by
    rw [f.setOf_mem_convexHull_eq_of_le hle, hmax, convexHull_singleton]
  have hext := f.isExtreme_setOf_eq_of_le (A := convexHull 𝕜 A) (c := f p) fun q hq ↦
    convexHull_min (t := f ⁻¹' Iic (f p)) hle ((convex_Iic (f p)).linear_preimage f) hq
  exact isExtreme_singleton.1 (hsub ▸ hext)

omit [IsStrictOrderedRing 𝕜] in
/-- Let `C ⊆ E × F` be a set lying over `s ⊆ E`, with `F` an ordered module. If `x` is an extreme
point of `s` and `(x, r)` is the highest point of `C` over `x`, then `(x, r)` is an extreme point of
`C`. -/
theorem TauCeti.mk_mem_extremePoints_of_forall_le {F : Type*} [AddCommMonoid F] [PartialOrder F]
    [IsOrderedCancelAddMonoid F] [Module 𝕜 F] [PosSMulStrictMono 𝕜 F] {s : Set E}
    {C : Set (E × F)} {x : E} {r : F} (hx : x ∈ s.extremePoints 𝕜) (hCs : ∀ p ∈ C, p.1 ∈ s)
    (hr : (x, r) ∈ C) (hmax : ∀ t, (x, t) ∈ C → t ≤ r) : (x, r) ∈ C.extremePoints 𝕜 := by
  refine mem_extremePoints_iff_left.2 ⟨hr, ?_⟩
  rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ ⟨a, b, ha, hb, hab, h⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := (mem_extremePoints.1 hx).2 y₁ (hCs _ h₁) y₂ (hCs _ h₂)
    ⟨a, b, ha, hb, hab, h.1⟩
  refine Prod.ext rfl ((hmax r₁ h₁).eq_or_lt.resolve_right fun hlt ↦ ?_)
  have hlt' : a • r₁ + b • r₂ < r := calc
    a • r₁ + b • r₂ < a • r + b • r :=
      add_lt_add_of_lt_of_le (smul_lt_smul_of_pos_left hlt ha)
        (smul_le_smul_of_nonneg_left (hmax r₂ h₂) hb.le)
    _ = r := by rw [← add_smul, hab, one_smul]
  exact hlt'.ne h.2

/-- Nonnegative finitely supported weight families supported in `s` form an extreme subset of all
nonnegative finitely supported weight families. -/
theorem TauCeti.isExtreme_Ici_zero_inter_supported {ι : Type*} (s : Set ι) :
    IsExtreme 𝕜 (Ici (0 : ι →₀ 𝕜))
      (Ici (0 : ι →₀ 𝕜) ∩ (Finsupp.supported 𝕜 𝕜 s : Set (ι →₀ 𝕜))) := by
  refine ⟨inter_subset_left, fun w₁ hw₁ w₂ hw₂ w₃ hw₃ ⟨a, b, ha, hb, _, hmix⟩ ↦ ⟨hw₁, ?_⟩⟩
  refine (Finsupp.mem_supported' 𝕜 _).2 fun i hi ↦ ?_
  have hw₁i : 0 ≤ w₁ i := by simpa using Finsupp.le_def.1 (mem_Ici.1 hw₁) i
  have hw₂i : 0 ≤ w₂ i := by simpa using Finsupp.le_def.1 (mem_Ici.1 hw₂) i
  refine (hw₁i.eq_or_lt.resolve_right fun hlt ↦ ?_).symm
  have hmi : a * w₁ i + b * w₂ i = w₃ i := by simpa using Finsupp.ext_iff.1 hmix i
  have hpos : 0 < w₃ i := hmi ▸ add_pos_of_pos_of_nonneg (mul_pos ha hlt) (mul_nonneg hb.le hw₂i)
  exact hpos.ne' ((Finsupp.mem_supported' 𝕜 _).1 hw₃.2 i hi)

/-- In a set `S` of nonnegative weight families, those with support in `I` form an extreme
subset. -/
theorem TauCeti.isExtreme_setOf_support_subset {ι : Type*} {S : Set (ι → 𝕜)} (hS : S ⊆ Ici 0)
    (I : Set ι) : IsExtreme 𝕜 S {x ∈ S | ∀ i, x i ≠ 0 → i ∈ I} := by
  refine ⟨fun x hx ↦ hx.1, ?_⟩
  rintro x hx y hy _ ⟨-, h⟩ ⟨a, b, ha, hb, -, rfl⟩
  exact ⟨hx, fun i hi ↦ h i (add_pos_of_pos_of_nonneg (mul_pos ha ((hS hx i).lt_of_ne' hi))
    (mul_nonneg hb.le (hS hy i))).ne'⟩

end StrictOrderedSemiring

section LinearOrderedField

open Finset

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A B : Set E}

/-- If a convex combination with nonnegative weights lies in an extreme subset `B` of a set
`A` which contains the convex hull of the points combined, then every point with a strictly
positive weight lies in `B`. -/
theorem IsExtreme.mem_of_centerMass_mem {ι : Type*} (hAB : IsExtreme 𝕜 A B) {t : Finset ι}
    {w : ι → 𝕜} {z : ι → E} (hw : ∀ j ∈ t, 0 ≤ w j) (hzA : convexHull 𝕜 (z '' t) ⊆ A)
    (hB : t.centerMass w z ∈ B) {i : ι} (hi : i ∈ t) (hwi : 0 < w i) : z i ∈ B := by
  classical
  have hw' : ∀ j ∈ t.erase i, 0 ≤ w j := fun j hj ↦ hw j (mem_of_mem_erase hj)
  rcases (sum_nonneg hw').eq_or_lt with hsum | hpos
  · have hzero : ∀ j ∈ t.erase i, w j = 0 := (sum_eq_zero_iff_of_nonneg hw').1 hsum.symm
    have hcm : ({i} : Finset ι).centerMass w z = t.centerMass w z :=
      centerMass_subset _ (singleton_subset_iff.2 hi) fun j hjt hj ↦
        hzero j (mem_erase.2 ⟨by simpa using hj, hjt⟩)
    rwa [← hcm, centerMass_singleton _ _ hwi.ne'] at hB
  have hz : ∀ j ∈ t, z j ∈ convexHull 𝕜 (z '' t) := fun j hj ↦
    subset_convexHull 𝕜 _ (Set.mem_image_of_mem z (mem_coe.2 hj))
  rw [← insert_erase hi, centerMass_insert i (t.erase i) z (notMem_erase i t) hpos.ne'] at hB
  refine hAB.left_mem_of_mem_openSegment (hzA (hz i hi)) (hzA ?_) hB
    ⟨_, _, div_pos hwi (add_pos hwi hpos), div_pos hpos (add_pos hwi hpos), ?_, rfl⟩
  · exact (convex_convexHull 𝕜 _).centerMass_mem hw' hpos
      fun j hj ↦ hz j (mem_of_mem_erase hj)
  · rw [← add_div, div_self (add_pos hwi hpos).ne']

/-- An extreme subset containing the centre of mass of a finite set with strictly positive
weights contains all its points, provided their convex hull lies in the ambient set.
No nonemptiness hypothesis is needed: the conclusion for the empty set is vacuous. -/
theorem IsExtreme.subset_of_centerMass_mem (hAB : IsExtreme 𝕜 A B) {s : Finset E}
    {w : E → 𝕜} (hw : ∀ x ∈ s, 0 < w x) (hsA : convexHull 𝕜 (s : Set E) ⊆ A)
    (hB : s.centerMass w id ∈ B) : (s : Set E) ⊆ B := fun i hi ↦
  hAB.mem_of_centerMass_mem (t := s) (z := id) (fun j hj ↦ (hw j hj).le)
    (by simpa only [Set.image_id] using hsA) hB (mem_coe.1 hi) (hw i (mem_coe.1 hi))

/-- **The convex hull of a nonempty finite set has an extreme point**, over any linearly ordered
field and without a topology. -/
theorem Set.Finite.extremePoints_convexHull_nonempty {s : Set E} (hs : s.Finite)
    (hne : s.Nonempty) : ((convexHull 𝕜 s).extremePoints 𝕜).Nonempty := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert a s _ hs ih =>
    by_cases ha : a ∈ convexHull 𝕜 s
    · rw [(convexHull_mono (subset_insert a s)).antisymm'
        (convexHull_min (insert_subset ha (subset_convexHull 𝕜 s)) (convex_convexHull 𝕜 s))]
      exact ih (convexHull_nonempty_iff.mp ⟨a, ha⟩)
    · -- A linear functional separating `a` from `s` has a strict maximum at `a`.
      rw [hs.mem_convexHull_iff_forall_exists_apply_le] at ha
      push Not at ha
      obtain ⟨f, hf⟩ := ha
      exact ⟨a, TauCeti.mem_extremePoints_convexHull_of_strict_max (mem_insert a s) f
        fun q hq hqa ↦ hf q (hq.resolve_left hqa)⟩

end LinearOrderedField

section MinkowskiSum

open scoped Pointwise

variable {𝕜 E : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCancelCommMonoid E] [Module 𝕜 E]

/-- An extreme point of a Minkowski sum `P + Q` has only one decomposition as `p + q` with
`p ∈ P` and `q ∈ Q`. -/
theorem TauCeti.eq_and_eq_of_add_eq_of_mem_extremePoints_add {P Q : Set E} {p q p' q' : E}
    (hp : p ∈ P) (hq : q ∈ Q) (hp' : p' ∈ P) (hq' : q' ∈ Q)
    (h : p + q ∈ (P + Q).extremePoints 𝕜) (he : p' + q' = p + q) : p' = p ∧ q' = q := by
  -- `p + q` is the midpoint of `p + q'` and `p' + q`.
  have hmid : (2⁻¹ : 𝕜) • (p + q') + (2⁻¹ : 𝕜) • (p' + q) = p + q :=
    calc (2⁻¹ : 𝕜) • (p + q') + (2⁻¹ : 𝕜) • (p' + q)
        = (2⁻¹ : 𝕜) • (p' + q') + (2⁻¹ : 𝕜) • (p + q) := by
          simp only [smul_add]
          abel
      _ = p + q := by rw [he, ← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have hseg : p + q ∈ openSegment 𝕜 (p + q') (p' + q) :=
    ⟨2⁻¹, 2⁻¹, by positivity, by positivity, by norm_num, hmid⟩
  obtain ⟨h₁, h₂⟩ :=
    (mem_extremePoints.1 h).2 _ (Set.add_mem_add hp hq') _ (Set.add_mem_add hp' hq) hseg
  exact ⟨add_right_cancel h₂, add_left_cancel h₁⟩

end MinkowskiSum

section MinkowskiSumConvexHull

open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A B : Set E}

/-- An extreme point of the Minkowski sum `convexHull 𝕜 A + convexHull 𝕜 B` is `a + b` for
exactly one pair `a ∈ A`, `b ∈ B`. -/
theorem TauCeti.existsUnique_add_of_mem_extremePoints {v : E}
    (hv : v ∈ (convexHull 𝕜 A + convexHull 𝕜 B).extremePoints 𝕜) :
    ∃! p : E × E, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = v := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.1 (extremePoints_subset hv)
  refine ⟨(p, q), ⟨extremePoints_convexHull_subset
      (mem_extremePoints_of_add_mem_extremePoints_add_left hp hq hv),
    extremePoints_convexHull_subset
      (mem_extremePoints_of_add_mem_extremePoints_add_right hp hq hv), rfl⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨hp', hq', he⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_add_eq_of_mem_extremePoints_add hp hq
    (subset_convexHull 𝕜 A hp') (subset_convexHull 𝕜 B hq') hv he
  rfl

end MinkowskiSumConvexHull

section FiniteConvexHull

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- A point `x` outside the convex hull of `T` is an extreme point of the convex hull of
`insert x T`. -/
theorem TauCeti.mem_extremePoints_convexHull_insert {T : Set E} {x : E}
    (hx : x ∉ convexHull 𝕜 T) : x ∈ (convexHull 𝕜 (insert x T)).extremePoints 𝕜 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull 𝕜 _ (mem_insert x T), fun u hu v hv huv ↦ ?_⟩
  simp only [convexHull_insert hT, mem_convexJoin, mem_singleton_iff, exists_eq_left] at hu hv
  obtain ⟨y, hy, a, b, -, hb, hab, rfl⟩ := hu
  obtain ⟨z, hz, c, d, -, hd, hcd, rfl⟩ := hv
  obtain ⟨s, t, hs, ht, hst, h⟩ := huv
  -- `x` is the combination of `y` and `z` with weights proportional to `s b` and `t d`, unless
  -- both weights vanish.
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    simp [hab]
  have hpos : 0 < s * b + t * d := by positivity
  have hw : (s * b + t * d) • x = (s * b) • y + (t * d) • z := by
    have h1 : 1 - (s * a + t * c) = s * b + t * d := by linear_combination -hst - s * hab - t * hcd
    rw [← h1, sub_smul, one_smul, sub_eq_iff_eq_add]
    nth_rw 1 [← h]
    module
  refine absurd ?_ hx
  have := convex_iff_div.1 (convex_convexHull 𝕜 T) hy hz (by positivity : 0 ≤ s * b)
    (by positivity : 0 ≤ t * d) hpos
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_smul _ (s * b), mul_smul _ (t * d), ← smul_add, ← hw,
    inv_smul_smul₀ hpos.ne'] at this

/-- The convex hull of a finite set is the convex hull of its extreme points. No topology is
needed. -/
theorem Set.Finite.convexHull_extremePoints_convexHull {S : Set E} (hS : S.Finite) :
    convexHull 𝕜 ((convexHull 𝕜 S).extremePoints 𝕜) = convexHull 𝕜 S := by
  refine (convexHull_min extremePoints_subset (convex_convexHull 𝕜 S)).antisymm ?_
  -- Every point of a minimal subset `T` of `S` with the same convex hull is an extreme point.
  obtain ⟨T, hT⟩ := (hS.finite_subsets.subset (sep_subset _ fun T ↦ convexHull 𝕜 T =
    convexHull 𝕜 S)).exists_minimal ⟨S, Subset.rfl, rfl⟩
  rw [← hT.prop.2]
  refine convexHull_mono fun x hx ↦ ?_
  have hins : insert x (T \ {x}) = T := by rw [insert_sdiff_singleton, insert_eq_of_mem hx]
  nth_rw 1 [← hins]
  refine TauCeti.mem_extremePoints_convexHull_insert fun hmem ↦ ?_
  have hhull : convexHull 𝕜 (T \ {x}) = convexHull 𝕜 T := by
    refine (convexHull_mono sdiff_subset).antisymm ?_
    nth_rw 1 [← hins]
    exact convexHull_min (insert_subset hmem (subset_convexHull 𝕜 _)) (convex_convexHull 𝕜 _)
  exact (hT.le_of_le ⟨sdiff_subset.trans hT.prop.1, hhull.trans hT.prop.2⟩ sdiff_subset hx).2 rfl

end FiniteConvexHull

section Simplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- The convex hull of any subfamily of an affinely independent family is an extreme subset
of the convex hull of the whole family. In particular, every face of a simplex is extreme. -/
theorem AffineIndependent.isExtreme_convexHull {ι : Type*} {p : ι → E}
    (hp : AffineIndependent 𝕜 p) (s : Set ι) :
    IsExtreme 𝕜 (convexHull 𝕜 (Set.range p)) (convexHull 𝕜 (p '' s)) := by
  let wt : (ι →₀ 𝕜) →ₗ[𝕜] 𝕜 := Finsupp.linearCombination 𝕜 fun _ ↦ (1 : 𝕜)
  let ev : (ι →₀ 𝕜) →ₗ[𝕜] E := Finsupp.linearCombination 𝕜 p
  let Δ (t : Set ι) : Set (ι →₀ 𝕜) :=
    Ici 0 ∩ (wt ⁻¹' {1}) ∩ (Finsupp.supported 𝕜 𝕜 t : Set (ι →₀ 𝕜))
  have hΔ_conv (t : Set ι) : Convex 𝕜 (Δ t) :=
    ((convex_Ici 0).inter ((convex_singleton 1).linear_preimage wt)).inter
      (Finsupp.supported 𝕜 𝕜 t).convex
  have hsingle {t : Set ι} {i : ι} (hi : i ∈ t) : Finsupp.single i (1 : 𝕜) ∈ Δ t :=
    ⟨⟨Finsupp.single_nonneg.2 zero_le_one, by simp [wt]⟩, Finsupp.single_mem_supported 𝕜 1 hi⟩
  have hΔ_ext : IsExtreme 𝕜 (Δ univ) (Δ s) :=
    ⟨inter_subset_inter_right _ (Finsupp.supported_mono (subset_univ s)),
      fun _ hw₁ _ hw₂ _ hw₃ hseg ↦ ⟨hw₁.1,
        ((TauCeti.isExtreme_Ici_zero_inter_supported s).left_mem_of_mem_openSegment
          hw₁.1.1 hw₂.1.1 ⟨hw₃.1.1, hw₃.2⟩ hseg).2⟩⟩
  have hinj : InjOn ev (Δ univ) := fun w₁ hw₁ w₂ hw₂ h ↦ by
    simp only [Δ, mem_inter_iff, mem_preimage, mem_singleton_iff] at hw₁ hw₂
    exact hp.eq_of_linearCombination_eq (by
      simpa [wt, Finsupp.linearCombination_apply] using hw₁.1.2.trans hw₂.1.2.symm) h
  have hS_ext : IsExtreme 𝕜 (ev '' Δ univ) (ev '' Δ s) :=
    (ev.isExtreme_image_iff_of_injOn hΔ_ext.subset
      (by rwa [(hΔ_conv univ).convexHull_eq])).2 hΔ_ext
  have hsub_univ : convexHull 𝕜 (Set.range p) ⊆ ev '' Δ univ :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact ⟨_, hsingle (mem_univ i), by simp [ev]⟩)
      ((hΔ_conv univ).linear_image ev)
  have hsub_s : convexHull 𝕜 (p '' s) ⊆ ev '' Δ s :=
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact ⟨_, hsingle hi, by simp [ev]⟩)
      ((hΔ_conv s).linear_image ev)
  refine ⟨convexHull_mono (Set.image_subset_range _ _), fun x hx y hy z hz hseg ↦ ?_⟩
  have hxS : x ∈ ev '' Δ s :=
    hS_ext.left_mem_of_mem_openSegment (hsub_univ hx) (hsub_univ hy) (hsub_s hz) hseg
  have hrange : Set.range p ∩ (ev '' Δ s) ⊆ p '' s := by
    rintro _ ⟨⟨i, rfl⟩, ⟨w, hw, hcomb⟩⟩
    have hww : Finsupp.single i (1 : 𝕜) = w :=
      hinj (hsingle (mem_univ i)) (hΔ_ext.subset hw) (by simpa [ev] using hcomb.symm)
    exact Set.mem_image_of_mem p ((Finsupp.mem_supported 𝕜 _).1 hw.2
      (Finsupp.mem_support_iff.2 (by rw [← hww, Finsupp.single_eq_same]; exact one_ne_zero)))
  exact convexHull_mono hrange (hS_ext.convexHull_inter_subset hsub_univ ⟨hx, hxS⟩)

/-- Intersecting an affinely independent set with any set spans an extreme subset
of its whole convex hull. -/
theorem AffineIndependent.isExtreme_convexHull_inter {s : Set E}
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (B : Set E) :
    IsExtreme 𝕜 (convexHull 𝕜 s) (convexHull 𝕜 (s ∩ B)) := by
  have him : ((↑) : s → E) '' (((↑) : s → E) ⁻¹' B) = s ∩ B := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_comm]
  simpa only [Subtype.range_coe, him] using hs.isExtreme_convexHull (((↑) : s → E) ⁻¹' B)

end Simplex

section Collinear

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {A : Set E}

/-- Of three extreme points of a collinear set, two coincide: one of them lies between the other
two. -/
theorem Collinear.eq_or_eq_or_eq_of_mem_extremePoints (hA : Collinear 𝕜 A) {x y z : E}
    (hx : x ∈ A.extremePoints 𝕜) (hy : y ∈ A.extremePoints 𝕜) (hz : z ∈ A.extremePoints 𝕜) :
    x = y ∨ y = z ∨ z = x := by
  have hcol : Collinear 𝕜 {x, y, z} :=
    hA.subset (by simp [insert_subset_iff, hx.1, hy.1, hz.1])
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h <;> rw [← mem_segment_iff_wbtw] at h
  · grind [TauCeti.eq_or_eq_of_mem_extremePoints_of_mem_segment hy hx.1 hz.1 h]
  · grind [TauCeti.eq_or_eq_of_mem_extremePoints_of_mem_segment hz hy.1 hx.1 h]
  · grind [TauCeti.eq_or_eq_of_mem_extremePoints_of_mem_segment hx hz.1 hy.1 h]

/-- The extreme points of a collinear set, at most its two ends, are affinely independent. -/
theorem Collinear.affineIndependent_extremePoints (hA : Collinear 𝕜 A) :
    AffineIndependent 𝕜 ((↑) : A.extremePoints 𝕜 → E) := by
  rcases (A.extremePoints 𝕜).subsingleton_or_nontrivial with hs | ⟨x, hx, y, hy, hxy⟩
  · have := hs.coe_sort
    exact affineIndependent_of_subsingleton 𝕜 _
  refine AffineIndependent.mono (affineIndepOn_pair 𝕜 x y).affineIndependent fun z hz => ?_
  grind [hA.eq_or_eq_or_eq_of_mem_extremePoints hx hy hz]

end Collinear

section IntrinsicInterior

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [OrderTopology 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul 𝕜 V] {P F : Set V}

/-- An extreme subset meeting the intrinsic interior of its ambient set is that entire set.
Neither convexity nor finite dimension is required. -/
theorem IsExtreme.eq_of_mem_intrinsicInterior (hF : IsExtreme 𝕜 P F) {x : V} (hxF : x ∈ F)
    (hx : x ∈ intrinsicInterior 𝕜 P) : F = P := by
  refine hF.subset.antisymm fun y hy => ?_
  obtain ⟨z, hz, hseg⟩ :=
    TauCeti.exists_mem_and_mem_openSegment_of_mem_intrinsicInterior hx (subset_affineSpan 𝕜 P hy)
  exact hF.left_mem_of_mem_openSegment hy hz hxF hseg

/-- Every proper extreme subset lies in the intrinsic frontier of its ambient set. -/
theorem IsExtreme.subset_intrinsicFrontier (hF : IsExtreme 𝕜 P F) (hne : F ≠ P) :
    F ⊆ intrinsicFrontier 𝕜 P := by
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  exact fun _ hx => ⟨subset_intrinsicClosure (hF.subset hx),
    fun hi => hne (hF.eq_of_mem_intrinsicInterior hx hi)⟩

end IntrinsicInterior

section UnitCube

/-- A `0`-`1` point of a set contained in the unit cube is an extreme point of that set. -/
theorem TauCeti.indicator_one_mem_extremePoints {ι : Type*} {S : Set (ι → ℝ)} (hS : S ⊆ Icc 0 1)
    {s : Set ι} (hs : s.indicator 1 ∈ S) : s.indicator 1 ∈ extremePoints ℝ S := by
  classical
  refine inter_extremePoints_subset_extremePoints_of_subset hS ⟨hs, ?_⟩
  rw [← pi_univ_Icc, extremePoints_pi]
  intro i _
  by_cases hi : i ∈ s <;> simp [hi]

end UnitCube

/-! ### Extreme rays -/

section ExtremeRay

section Module

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  {A B R : Set E}

variable (𝕜) in
/-- The extreme rays of a set `A`: the closed half-lines `{p + t • v | 0 ≤ t}`, with `v ≠ 0`, that
are extreme subsets of `A`. -/
def Set.extremeRays (A : Set E) : Set (Set E) :=
  {R | IsExtreme 𝕜 A R ∧ ∃ p v : E, v ≠ 0 ∧ R = (fun t : 𝕜 ↦ p + t • v) '' Ici 0}

/-- A set is an extreme ray of `A` if and only if it is an extreme subset of `A` and a closed
half-line. -/
theorem Set.mem_extremeRays : R ∈ A.extremeRays 𝕜 ↔
    IsExtreme 𝕜 A R ∧ ∃ p v : E, v ≠ 0 ∧ R = (fun t : 𝕜 ↦ p + t • v) '' Ici 0 := (Iff.rfl)

/-- The extreme rays of an extreme subset of `A` are extreme rays of `A`. -/
theorem IsExtreme.extremeRays_subset_extremeRays (hAB : IsExtreme 𝕜 A B) :
    B.extremeRays 𝕜 ⊆ A.extremeRays 𝕜 :=
  fun _ hR ↦ ⟨hAB.trans hR.1, hR.2⟩

/-- The extreme rays of a set lie in the set. -/
theorem Set.sUnion_extremeRays_subset : ⋃₀ A.extremeRays 𝕜 ⊆ A :=
  sUnion_subset fun _ hR ↦ hR.1.subset

/-- The empty set has no extreme rays. -/
@[simp]
theorem Set.extremeRays_empty : (∅ : Set E).extremeRays 𝕜 = ∅ := by
  refine eq_empty_of_forall_notMem fun R ⟨hR, p, v, _, h⟩ ↦ ?_
  exact hR.subset (h ▸ mem_image_of_mem _ self_mem_Ici : p + (0 : 𝕜) • v ∈ R)

end Module

section Ring

variable {𝕜 E : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Module.IsTorsionFree 𝕜 E] {A R : Set E}

/-- The endpoint of a closed half-line is an extreme point of it. -/
theorem TauCeti.mem_extremePoints_image_add_smul_Ici {p v : E} (hv : v ≠ 0) :
    p ∈ ((fun t : 𝕜 ↦ p + t • v) '' Ici 0).extremePoints 𝕜 := by
  refine mem_extremePoints_iff_left.2 ⟨⟨0, self_mem_Ici, by simp⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ ⟨a, b, ha, hb, hab, h⟩
  have h0 : (a * s + b * t) • v = 0 := by
    have hsum : a • (p + s • v) + b • (p + t • v) = (a + b) • p + (a * s + b * t) • v := by
      simp only [smul_add, add_smul, mul_smul]
      abel
    simpa [hab] using hsum.symm.trans h
  have hst := (smul_eq_zero.1 h0).resolve_right hv
  have has : a * s = 0 :=
    ((add_eq_zero_iff_of_nonneg_left (mul_nonneg ha.le hs) (mul_nonneg hb.le ht)).1 hst).1
  simp [(mul_eq_zero.1 has).resolve_left ha.ne']

/-- An extreme ray of `A` starts at an extreme point of `A`. -/
theorem Set.exists_mem_extremePoints_of_mem_extremeRays (hR : R ∈ A.extremeRays 𝕜) :
    ∃ p ∈ A.extremePoints 𝕜, ∃ v ≠ 0, R = (fun t : 𝕜 ↦ p + t • v) '' Ici 0 := by
  obtain ⟨hAR, p, v, hv, rfl⟩ := hR
  exact ⟨p, hAR.extremePoints_subset_extremePoints
    (TauCeti.mem_extremePoints_image_add_smul_Ici hv), v, hv, rfl⟩

end Ring

end ExtremeRay
