/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Geometry.Convex.Polytope.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import TauCeti.Algebra.Module.Lattice.Subspace
import TauCeti.Analysis.Convex.Hull
import TauCeti.Geometry.Convex.Polytope.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Lattice polytopes

Let `L : Submodule ℤ E` be a subgroup of a module `E` over an ordered semiring `𝕜`. A lattice
polytope is the convex hull of finitely many points of `L`; it is the convex hull of its lattice
points. When `𝕜` is an Archimedean linearly ordered field, such as `ℚ` or `ℝ`, and
`[L.IsLattice 𝕜]`, a lattice polytope contains finitely many lattice points.

## Main definitions

* `Submodule.IsLatticePolytope 𝕜 L P`: the set `P` is the convex hull of a finite subset of `L`.

## Main statements

* `Set.Finite.finite_convexHull_inter`: for `[L.IsLattice 𝕜]`, the convex hull of a finite set
  contains finitely many points of `L`, whether or not the finite set lies in `L`.
* `Submodule.IsLatticePolytope.finite_inter`: for `[L.IsLattice 𝕜]`, a lattice polytope contains
  finitely many lattice points.
* `Submodule.IsLatticePolytope.image`: an affine map that sends `L` into a lattice `M` sends
  lattice polytopes for `L` to lattice polytopes for `M`.
* `Submodule.IsLatticePolytope.isConvexPolytope`: a real lattice polytope is a convex polytope.
* `Submodule.isLatticePolytope_iff_extremePoints_subset`: the real lattice polytopes are the convex
  polytopes whose vertices are lattice points.
* `Submodule.IsLatticePolytope.natCast_smul`: the dilates of a lattice polytope by natural numbers
  are lattice polytopes.
* `Submodule.IsLatticePolytope.isFullLattice_comap_vectorSpan`: for `[L.IsLattice 𝕜]`, the vectors
  of `L` parallel to a lattice polytope form a full lattice in its direction space.
* `Submodule.IsLatticePolytope.exists_affineSpan_eq_top_forall_exists_image_eq`: for a nonempty
  lattice polytope `P`, there is a full-dimensional lattice polytope `Q` in the direction space of
  `P`, whose dilates are carried onto those of `P` by affine embeddings.
* `Submodule.IsLatticePolytope.convexHull_inter_eq`: a lattice polytope is the convex hull of its
  lattice points.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1.
-/

public section

open scoped Pointwise

variable {𝕜 E : Type*} [AddCommGroup E] {L : Submodule ℤ E} {P S : Set E}

namespace Submodule

section Semiring

variable [Semiring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]

variable (𝕜) in
/-- A lattice polytope is the convex hull of a finite set of points of `L`. The empty set is a
lattice polytope. -/
def IsLatticePolytope (L : Submodule ℤ E) (P : Set E) : Prop :=
  ∃ S : Finset E, (S : Set E) ⊆ L ∧ convexHull 𝕜 (S : Set E) = P

/-- The characterization of lattice polytopes as convex hulls of finite sets of lattice points. -/
theorem isLatticePolytope_iff : L.IsLatticePolytope 𝕜 P ↔
    ∃ S : Finset E, (S : Set E) ⊆ L ∧ convexHull 𝕜 (S : Set E) = P := Iff.rfl

/-- The empty set is a lattice polytope. -/
@[simp]
theorem isLatticePolytope_empty : L.IsLatticePolytope 𝕜 (∅ : Set E) :=
  isLatticePolytope_iff.2 ⟨∅, by simp⟩

/-- A point is a lattice polytope exactly when it is a lattice point. -/
@[simp]
theorem isLatticePolytope_singleton_iff {x : E} : L.IsLatticePolytope 𝕜 {x} ↔ x ∈ L := by
  refine ⟨fun h => ?_, fun hx => isLatticePolytope_iff.2 ⟨{x}, by simpa using hx, by simp⟩⟩
  obtain ⟨S, hSL, hS⟩ := isLatticePolytope_iff.1 h
  have hne : (S : Set E).Nonempty := convexHull_nonempty_iff.1 (hS ▸ Set.singleton_nonempty x)
  rw [hne.subset_singleton_iff.1 (hS ▸ subset_convexHull 𝕜 _)] at hSL
  exact Set.singleton_subset_iff.1 hSL

namespace IsLatticePolytope

/-- A lattice polytope is convex. -/
theorem convex (hP : L.IsLatticePolytope 𝕜 P) : Convex 𝕜 P := by
  obtain ⟨S, -, rfl⟩ := hP
  exact convex_convexHull 𝕜 _

/-- A lattice polytope is the convex hull of its lattice points. -/
theorem convexHull_inter_eq (hP : L.IsLatticePolytope 𝕜 P) : convexHull 𝕜 (P ∩ L) = P := by
  obtain ⟨S, hSL, rfl⟩ := hP
  rw [Set.inter_comm, TauCeti.convexHull_inter_convexHull_of_subset hSL]

/-- The dilates of a lattice polytope by natural numbers are lattice polytopes. -/
theorem natCast_smul (hP : L.IsLatticePolytope 𝕜 P) (c : ℕ) :
    L.IsLatticePolytope 𝕜 ((c : 𝕜) • P) := by
  classical
  obtain ⟨S, hSL, rfl⟩ := hP
  have h (T : Set E) : (c : 𝕜) • T = (c • LinearMap.id : E →ₗ[𝕜] E) '' T := by
    ext x
    simp [Set.mem_smul_set, Nat.cast_smul_eq_nsmul]
  refine ⟨S.image (c • LinearMap.id : E →ₗ[𝕜] E), ?_, by
    rw [h, LinearMap.image_convexHull, Finset.coe_image]⟩
  rw [Finset.coe_image, Set.image_subset_iff]
  exact fun x hx ↦ by simpa using L.nsmul_mem (hSL hx) c

end IsLatticePolytope

end Semiring

/-- An affine map that sends `L` into `M` sends lattice polytopes for `L` to lattice polytopes for
`M`. -/
theorem IsLatticePolytope.image {F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] {M : Submodule ℤ F} (hP : L.IsLatticePolytope 𝕜 P)
    (f : E →ᵃ[𝕜] F) (hf : Set.MapsTo f L M) : M.IsLatticePolytope 𝕜 (f '' P) := by
  classical
  obtain ⟨S, hSL, rfl⟩ := hP
  refine ⟨S.image f, ?_, by rw [Finset.coe_image, f.image_convexHull]⟩
  rw [Finset.coe_image]
  exact (hf.mono_left hSL).image_subset

namespace IsLatticePolytope

/-- The vectors of a lattice `L` parallel to a lattice polytope `P` form a full lattice in the
direction space of `P`. The lattice `L` need not be full. -/
theorem isFullLattice_comap_vectorSpan [CommRing 𝕜] [PartialOrder 𝕜]
    [Module 𝕜 E] [L.IsLattice 𝕜] (hP : L.IsLatticePolytope 𝕜 P) :
    (L.comap ((vectorSpan 𝕜 P).subtype.restrictScalars ℤ)).IsFullLattice 𝕜 := by
  rw [isFullLattice_comap_subtype_iff]
  obtain ⟨S, hSL, rfl⟩ := isLatticePolytope_iff.1 hP
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  conv_lhs => rw [vectorSpan_def]
  refine span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨L.sub_mem (hSL hx) (hSL hy), vsub_mem_vectorSpan 𝕜 hx hy⟩

/-- A nonempty lattice polytope `P` is a full-dimensional lattice polytope `Q` in its direction
space `W`, for the lattice of the vectors of `L` in `W`: for every natural number `c` an affine
map whose linear part is the inclusion of `W`, and which sends lattice points to lattice points,
sends `c • Q` onto `c • P`. -/
theorem exists_affineSpan_eq_top_forall_exists_image_eq [Ring 𝕜] [PartialOrder 𝕜]
    [Module 𝕜 E] (hP : L.IsLatticePolytope 𝕜 P) (hne : P.Nonempty) :
    ∃ Q : Set (vectorSpan 𝕜 P),
      (L.comap ((vectorSpan 𝕜 P).subtype.restrictScalars ℤ)).IsLatticePolytope 𝕜 Q ∧
      affineSpan 𝕜 Q = ⊤ ∧ ∀ c : ℕ, ∃ f : vectorSpan 𝕜 P →ᵃ[𝕜] E,
        f.linear = (vectorSpan 𝕜 P).subtype ∧ (∀ y, f y ∈ L ↔ (y : E) ∈ L) ∧
        f '' ((c : 𝕜) • Q) = (c : 𝕜) • P := by
  classical
  obtain ⟨S, hSL, rfl⟩ := isLatticePolytope_iff.1 hP
  obtain ⟨p, hp⟩ := convexHull_nonempty_iff.1 hne
  have hpP := subset_convexHull 𝕜 _ hp
  set W := vectorSpan 𝕜 (convexHull 𝕜 (S : Set E))
  -- The affine embedding `y ↦ y + q`, for a point `q`.
  let f (q : E) : W →ᵃ[𝕜] E := W.subtype.toAffineMap + AffineMap.const 𝕜 W q
  have hf (q : E) (y : W) : f q y = y + q := rfl
  have hinj : Function.Injective (f p) := fun y z h ↦ Subtype.ext (add_right_cancel h)
  have hrange : convexHull 𝕜 (S : Set E) ⊆ Set.range (f p) := fun x hx ↦
    ⟨⟨x - p, vsub_mem_vectorSpan 𝕜 hx hpP⟩, sub_add_cancel x p⟩
  have himage : f p '' (f p ⁻¹' convexHull 𝕜 (S : Set E)) = convexHull 𝕜 (S : Set E) :=
    Set.image_preimage_eq_of_subset hrange
  refine ⟨f p ⁻¹' convexHull 𝕜 (S : Set E),
    isLatticePolytope_iff.2 ⟨S.preimage (f p) hinj.injOn, fun y hy ↦ ?_, ?_⟩,
    ?_, fun c ↦ ⟨f ((c : 𝕜) • p), by ext; simp [f], fun y ↦ ?_, ?_⟩⟩
  · have hyS : f p y ∈ S := Finset.mem_preimage.1 hy
    exact (L.add_mem_iff_left (hSL hp)).1 (hf p y ▸ hSL hyS)
  · refine hinj.image_injective ?_
    rw [himage, AffineMap.image_convexHull, Finset.coe_preimage,
      Set.image_preimage_eq_of_subset ((subset_convexHull 𝕜 _).trans hrange)]
  · rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty 𝕜 W W
      ⟨0, by simpa [hf] using hpP⟩]
    refine map_injective_of_injective W.injective_subtype ?_
    have hlin : (f p).linear = W.subtype := by ext; simp [f]
    rw [map_subtype_top, ← hlin, AffineMap.map_vectorSpan, himage]
  · rw [hf, Nat.cast_smul_eq_nsmul]
    exact L.add_mem_iff_left (L.nsmul_mem (hSL hp) c)
  · conv_rhs => rw [← himage]
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun y _ ↦ by simp [hf, smul_add]

end IsLatticePolytope

end Submodule

namespace Set.Finite

/-- The convex hull of a finite set of points of `L` is a lattice polytope. -/
theorem isLatticePolytope_convexHull (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]
    (hS : S.Finite) (hSL : S ⊆ L) :
    L.IsLatticePolytope 𝕜 (convexHull 𝕜 S) :=
  ⟨hS.toFinset, by simpa using hSL, by simp⟩

/-- For a lattice `L` over an Archimedean field, the convex hull of a finite set contains finitely
many points of `L`. The finite set need not consist of lattice points. -/
theorem finite_convexHull_inter (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Archimedean 𝕜] [Module 𝕜 E] (hS : S.Finite) (L : Submodule ℤ E) [L.IsLattice 𝕜] :
    (convexHull 𝕜 S ∩ L).Finite := by
  classical
  obtain ⟨b, hb⟩ := Submodule.IsLattice.exists_basis_linearIndependent 𝕜 L
  -- The coordinates of `L` extend to functionals on `E`, which are bounded on the convex hull.
  obtain ⟨f, hf⟩ := hb.exists_dual_forall_apply_eq_ite
  have hcoord (x : L) (i) : f i x = b.repr x i := by
    have h : (f i).restrictScalars ℤ ∘ₗ L.subtype = Algebra.linearMap ℤ 𝕜 ∘ₗ b.coord i :=
      b.ext fun j => by
        obtain rfl | h := eq_or_ne i j
        · simp [hf]
        · simp [hf, h]
    simpa using LinearMap.congr_fun h x
  have hbound (i) : ∃ N : ℤ, ∀ x ∈ convexHull 𝕜 S, |f i x| ≤ N := by
    obtain ⟨N, hN⟩ := exists_int_ge (∑ y ∈ hS.toFinset, |f i y|)
    refine ⟨N, fun x hx => abs_le.2 ?_⟩
    refine convexHull_min (t := f i ⁻¹' Set.Icc (-N : 𝕜) N) (fun y hy => abs_le.1 ?_)
      ((convex_Icc _ _).linear_preimage (f i)) hx
    exact (Finset.single_le_sum (f := fun y => |f i y|) (fun y _ => abs_nonneg _)
      (hS.mem_toFinset.2 hy)).trans hN
  choose N hN using hbound
  refine ((Set.finite_Icc (-N) N).image fun n => ((b.equivFun.symm n : L) : E)).subset ?_
  rintro x ⟨hxP, hxL⟩
  have h (i) : |b.repr ⟨x, hxL⟩ i| ≤ N i := by
    have := hN i x hxP
    rw [hcoord ⟨x, hxL⟩ i] at this
    exact_mod_cast this
  exact ⟨b.equivFun ⟨x, hxL⟩, ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩, by simp⟩

end Set.Finite

/-- For a lattice `L` over an Archimedean field, a lattice polytope contains finitely many lattice
points. -/
theorem Submodule.IsLatticePolytope.finite_inter [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Archimedean 𝕜] [Module 𝕜 E] [L.IsLattice 𝕜]
    (hP : L.IsLatticePolytope 𝕜 P) : (P ∩ L).Finite := by
  obtain ⟨S, -, rfl⟩ := hP
  exact S.finite_toSet.finite_convexHull_inter 𝕜 L

/-- A lattice polytope is a convex polytope. -/
theorem Submodule.IsLatticePolytope.isConvexPolytope {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Submodule ℤ E} {P : Set E} (hP : L.IsLatticePolytope ℝ P) :
    P.IsConvexPolytope := by
  obtain ⟨S, -, rfl⟩ := Submodule.isLatticePolytope_iff.mp hP
  exact S.finite_toSet.isConvexPolytope_convexHull

/-- A set is a lattice polytope exactly when it is a convex polytope whose vertices are lattice
points. -/
theorem Submodule.isLatticePolytope_iff_extremePoints_subset {E : Type*} [AddCommGroup E]
    [Module ℝ E] {L : Submodule ℤ E} {P : Set E} :
    L.IsLatticePolytope ℝ P ↔ P.IsConvexPolytope ∧ P.extremePoints ℝ ⊆ L :=
  Submodule.isLatticePolytope_iff.trans Set.exists_finset_subset_convexHull_eq_iff
