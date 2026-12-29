/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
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
* `Submodule.IsLatticePolytope.natCast_smul`: the dilates of a lattice polytope by natural numbers
  are lattice polytopes.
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

namespace IsLatticePolytope

/-- A lattice polytope is convex. -/
theorem convex (hP : L.IsLatticePolytope 𝕜 P) : Convex 𝕜 P := by
  obtain ⟨S, -, rfl⟩ := hP
  exact convex_convexHull 𝕜 _

/-- A lattice polytope is the convex hull of its lattice points. -/
theorem convexHull_inter_eq (hP : L.IsLatticePolytope 𝕜 P) : convexHull 𝕜 (P ∩ L) = P := by
  refine (convexHull_min Set.inter_subset_left hP.convex).antisymm ?_
  obtain ⟨S, hSL, rfl⟩ := hP
  exact convexHull_mono fun x hx => ⟨subset_convexHull 𝕜 _ hx, hSL hx⟩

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

/-- The dilates of a lattice polytope by natural numbers are lattice polytopes. -/
theorem IsLatticePolytope.natCast_smul [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]
    (hP : L.IsLatticePolytope 𝕜 P) (c : ℕ) : L.IsLatticePolytope 𝕜 ((c : 𝕜) • P) := by
  convert hP.image (c • LinearMap.id : E →ₗ[𝕜] E).toAffineMap (M := L)
    fun x hx ↦ by simpa using L.smul_mem c hx using 1
  ext x
  simp [Set.mem_smul_set, Nat.cast_smul_eq_nsmul]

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
