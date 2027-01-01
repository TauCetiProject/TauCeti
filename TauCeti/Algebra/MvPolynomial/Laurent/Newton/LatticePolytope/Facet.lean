/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LatticePolytope.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Algebra.Module.Primitive.Pi
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Exposed.Hull
import TauCeti.Analysis.Convex.Exposed.PrimitiveNormal
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Analysis.Convex.ZeroLocus
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Primitive normals of the facets of a lattice polytope

A lattice polytope of full dimension is cut out by finitely many inequalities
`minWeight ν S ≤ ∑ᵢ νᵢ yᵢ` with primitive integer vectors `ν`, each of which is the only one active
at some point of the polytope (`TauCeti.exists_finset_isPrimitive_latticePolytope_eq`). Every
primitive vector whose lower face has codimension one occurs among these normals
(`TauCeti.mem_of_finrank_vectorSpan_lowerFace_add_one_eq`), because a set of codimension one has at
most two primitive normals, opposite to each other
(`TauCeti.IsPrimitive.eq_or_eq_neg_of_forall_sum_mul_eq`).

## Main results

* `TauCeti.exists_isPrimitive_forall_sum_mul_eq`: a set of lattice points whose direction has
  dimension less than the number of coordinates lies, with its convex hull, in a hyperplane with a
  primitive integer normal.
* `Finset.isConvexPolyhedron_latticePolytope`: a lattice polytope is a convex polyhedron, so only
  finitely many primitive vectors have a lower face of codimension one on it
  (`TauCeti.IsConvexPolyhedron.finite_setOf_finrank_vectorSpan_lowerFace_add_one_eq`).
* `TauCeti.exists_finset_isPrimitive_latticePolytope_eq`: the irredundant presentation of a
  full-dimensional lattice polytope by primitive integer inner normals.
* `TauCeti.mem_of_finrank_vectorSpan_lowerFace_add_one_eq`: every primitive vector whose lower face
  has codimension one occurs in such a presentation.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346).
-/

public section

open Module Set
open scoped Pointwise
open TauCeti.LaurentRing (latticePoint)

namespace TauCeti

variable {K : Type*} [Fintype K]

/-- A set `B` of lattice points whose direction has dimension less than the number of coordinates
lies, with its convex hull, in a hyperplane `∑ᵢ νᵢ yᵢ = c` whose normal `ν` is a primitive integer
vector. -/
theorem exists_isPrimitive_forall_sum_mul_eq {B : Set (K → ℝ)}
    (hB : B ⊆ range (latticePoint : (K →₀ ℤ) → K → ℝ))
    (hdim : finrank ℝ (vectorSpan ℝ B) < Fintype.card K) :
    ∃ ν : K → ℤ, IsPrimitive ν ∧ ∃ c : ℝ, ∀ y ∈ convexHull ℝ B, ∑ i, (ν i : ℝ) * y i = c := by
  -- The integer differences of points of `B` span the direction of `B`.
  let T : Set (K → ℤ) := {v | (fun i ↦ (v i : ℝ)) ∈ B -ᵥ B}
  obtain ⟨ν, hν, hνT⟩ := exists_isPrimitive_forall_dotProduct_eq_zero ℝ (T := T) <|
    (Submodule.finrank_mono <| Submodule.span_mono <| by rintro _ ⟨v, hv, rfl⟩; exact hv).trans_lt
      hdim
  refine ⟨ν, hν, ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact ⟨0, by simp⟩
  refine ⟨∑ i, (ν i : ℝ) * b i, fun y hy ↦ ?_⟩
  have hconv : Convex ℝ {y : K → ℝ | ∑ i, (ν i : ℝ) * y i = ∑ i, (ν i : ℝ) * b i} := by
    simpa using convex_hyperplane (𝕜 := ℝ) (negWeight ν).isLinear (-∑ i, (ν i : ℝ) * b i)
  refine convexHull_min (fun a ha ↦ ?_) hconv hy
  obtain ⟨α, rfl⟩ := hB ha
  obtain ⟨β, rfl⟩ := hB hb
  have h := hνT (fun i ↦ α i - β i) ⟨_, ha, _, hb, by ext; simp [LaurentRing.latticePoint_apply]⟩
  rw [dotProduct] at h
  have h' : ∑ i, (ν i : ℝ) * ((α i : ℝ) - β i) = 0 := by exact_mod_cast h
  simpa [LaurentRing.latticePoint_apply, mul_sub, sub_eq_zero] using h'

variable {S : Finset (K →₀ ℤ)}

omit [Fintype K] in
/-- A lattice polytope is a convex polyhedron. -/
theorem _root_.Finset.isConvexPolyhedron_latticePolytope [Finite K] (S : Finset (K →₀ ℤ)) :
    IsConvexPolyhedron S.latticePolytope := by
  rw [Finset.latticePolytope_def]
  exact (S.finite_toSet.image _).isConvexPolyhedron_convexHull

/-- An affine inequality `g ≤ 0` valid on a lattice polytope and active on a face of codimension
one is, up to a positive factor, the inequality `minWeight ν S ≤ ∑ᵢ νᵢ yᵢ` of a primitive integer
vector `ν`. -/
private theorem exists_isPrimitive_mul_eq_minWeight_sub {g : (K → ℝ) →ᴬ[ℝ] ℝ}
    (hg : ∀ y ∈ S.latticePolytope, g y ≤ 0) (hne : {y ∈ S.latticePolytope | g y = 0}.Nonempty)
    (hspan : vectorSpan ℝ {y ∈ S.latticePolytope | g y = 0} = g.toAffineMap.linear.ker)
    (hg0 : g.toAffineMap.linear ≠ 0) :
    ∃ ν : K → ℤ, IsPrimitive ν ∧ ∃ t : ℝ, 0 < t ∧
      ∀ y, t * g y = minWeight ν S - ∑ i, (ν i : ℝ) * y i := by
  set P := S.latticePolytope
  set F := {y ∈ P | g y = 0}
  have hF : finrank ℝ (vectorSpan ℝ F) + 1 = Fintype.card K := by
    rw [hspan, Module.Dual.finrank_ker_add_one_of_ne_zero hg0, finrank_fintype_fun_eq_card]
  -- The face is the convex hull of lattice points, so it has a primitive normal `μ`.
  obtain ⟨l, hl⟩ : ∃ l : StrongDual ℝ (K → ℝ), F = l.toExposed P :=
    g.isExposed_setOf_eq_of_le hg hne
  obtain ⟨μ, hμ, c, hc⟩ : ∃ μ : K → ℤ, IsPrimitive μ ∧ ∃ c : ℝ,
      ∀ y ∈ F, ∑ i, (μ i : ℝ) * y i = c := by
    have hFB : F = convexHull ℝ (l.toExposed (latticePoint '' (S : Set (K →₀ ℤ)))) := by
      rw [hl, ← ContinuousLinearMap.toExposed_convexHull, ← Finset.latticePolytope_def]
    rw [hFB]
    refine exists_isPrimitive_forall_sum_mul_eq (fun y hy ↦ image_subset_range _ _ hy.1) ?_
    rw [← direction_affineSpan, ← affineSpan_convexHull, ← hFB, direction_affineSpan]
    omega
  obtain ⟨q, hqP, hq⟩ := hne
  -- The linear part of `g` is a nonzero multiple of the weight for `μ`.
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 <| Module.Dual.mem_span_singleton_of_ker_le_ker
    ((ker_negWeight_eq_vectorSpan hμ.ne_zero hF hc).trans hspan).ge
  have hgy (y : K → ℝ) : s * g y = c - ∑ i, (μ i : ℝ) * y i := by
    have h : s • g.toAffineMap =
        (negWeight μ).toLinearMap.toAffineMap + AffineMap.const ℝ (K → ℝ) c :=
      AffineMap.ext_linear (p := q) (by simpa using hs) (by simp [hq, hc q ⟨hqP, hq⟩])
    simpa [neg_add_eq_sub] using AffineMap.congr_fun h y
  have hs0 : s ≠ 0 := by
    rintro rfl
    refine hμ.ne_zero (negWeight_eq_zero_iff.1 (ContinuousLinearMap.coe_injective ?_))
    simpa using hs.symm
  -- After a change of sign the multiple is positive, and the constant is the least weight.
  obtain ⟨ν, hν, t, ht, d, hd⟩ : ∃ ν : K → ℤ, IsPrimitive ν ∧ ∃ t : ℝ, 0 < t ∧ ∃ d : ℝ,
      ∀ y, t * g y = d - ∑ i, (ν i : ℝ) * y i := by
    rcases hs0.lt_or_gt with h | h
    · refine ⟨-μ, hμ.neg, -s, neg_pos.2 h, -c, fun y ↦ ?_⟩
      simp only [neg_mul, hgy, Pi.neg_apply, Int.cast_neg, Finset.sum_neg_distrib]
      ring
    · exact ⟨μ, hμ, s, h, c, hgy⟩
  refine ⟨ν, hν, t, ht, fun y ↦ ?_⟩
  have hqd : ∑ i, (ν i : ℝ) * q i = d := by have := hd q; rw [hq] at this; linarith
  have hqF : q ∈ lowerFace ν P := mem_lowerFace.2 ⟨hqP, fun z hz ↦ by
    have := hd z ▸ mul_nonpos_of_nonneg_of_nonpos ht.le (hg z hz)
    linarith⟩
  rw [hd, ← (mem_lowerFace_latticePolytope_iff.1 hqF).2, hqd]

/-- **The facet presentation of a lattice polytope.** A lattice polytope of full dimension is cut
out by the inequalities `minWeight ν S ≤ ∑ᵢ νᵢ yᵢ` for `ν` in a finite set of primitive integer
vectors, and each of them is the only one active at some point of the polytope. -/
theorem exists_finset_isPrimitive_latticePolytope_eq (hS : affineSpan ℝ S.latticePolytope = ⊤) :
    ∃ Φ : Finset (K → ℤ), (∀ ν ∈ Φ, IsPrimitive ν) ∧
      S.latticePolytope = {y | ∀ ν ∈ Φ, (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i} ∧
      ∀ ν ∈ Φ, ∃ q ∈ S.latticePolytope, ∑ i, (ν i : ℝ) * q i = minWeight ν S ∧
        ∀ μ ∈ Φ, μ ≠ ν → (minWeight μ S : ℝ) < ∑ i, (μ i : ℝ) * q i := by
  classical
  obtain ⟨ι, _, g, hP, hg⟩ := S.isConvexPolyhedron_latticePolytope.exists_irredundant_presentation
  have hdir := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hS
  simp only [hS, AffineSubspace.mem_top, true_and] at hP
  have hle (j : ι) (y) (hy : y ∈ S.latticePolytope) : g j y ≤ 0 := (Set.ext_iff.1 hP y).1 hy j
  have hnormal (j : ι) : ∃ ν : K → ℤ, IsPrimitive ν ∧ ∃ t : ℝ, 0 < t ∧
      ∀ y, t * g j y = minWeight ν S - ∑ i, (ν i : ℝ) * y i := by
    obtain ⟨-, ⟨q, hq, hqj, -⟩, hker, hnot⟩ := hg j
    refine exists_isPrimitive_mul_eq_minWeight_sub (S := S) (hle j) ⟨q, hq, hqj⟩ ?_ fun h ↦ ?_
    · rw [hker, hdir, top_inf_eq]
    · exact hnot (by simp [h])
  choose ν hν t ht hνg using hnormal
  have hzero (j : ι) (y) : g j y = 0 ↔ ∑ i, (ν j i : ℝ) * y i = minWeight (ν j) S := by
    rw [eq_comm (b := (minWeight (ν j) S : ℝ)), ← sub_eq_zero (a := (minWeight (ν j) S : ℝ)),
      ← hνg, mul_eq_zero_iff_left (ht j).ne']
  have hneg (j : ι) (y) : g j y < 0 ↔ (minWeight (ν j) S : ℝ) < ∑ i, (ν j i : ℝ) * y i := by
    rw [← sub_neg (a := (minWeight (ν j) S : ℝ)), ← hνg, ← smul_eq_mul,
      smul_neg_iff_of_pos_left (ht j)]
  refine ⟨Finset.univ.image ν, by simpa using hν, ?_, ?_⟩
  · refine hP.trans (Set.ext fun y ↦ ?_)
    simp [le_iff_lt_or_eq, hzero, hneg, eq_comm]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro j
    obtain ⟨-, ⟨q, hq, hqj, hql⟩, -⟩ := hg j
    exact ⟨q, hq, (hzero j q).1 hqj, fun l hl ↦ (hneg l q).1 (hql l fun h ↦ hl (h ▸ rfl))⟩

/-- **Every facet normal occurs in a presentation.** If a lattice polytope is cut out by the
inequalities `minWeight ν S ≤ ∑ᵢ νᵢ yᵢ` for `ν` in a finite set `Φ` of primitive vectors, then `Φ`
contains every primitive vector whose lower face has codimension one. The polytope need not have
full dimension. -/
theorem mem_of_finrank_vectorSpan_lowerFace_add_one_eq {Φ : Finset (K → ℤ)}
    (hΦ : ∀ ν ∈ Φ, IsPrimitive ν)
    (hP : S.latticePolytope = {y | ∀ ν ∈ Φ, (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i})
    {ν : K → ℤ} (hν : IsPrimitive ν)
    (hdim : finrank ℝ (vectorSpan ℝ (lowerFace ν S.latticePolytope)) + 1 = Fintype.card K) :
    ν ∈ Φ := by
  -- For `S = ∅` every least weight is zero, so the presented set would contain the origin.
  have hS : S.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.1 ?_
    rintro rfl
    have h0 : (0 : K → ℝ) ∈ (∅ : Finset (K →₀ ℤ)).latticePolytope := by rw [hP]; simp
    simp at h0
  obtain ⟨α, hα, hαν⟩ := exists_weight_eq_minWeight ν hS
  have hα' : latticePoint α ∈ lowerFace ν S.latticePolytope :=
    mem_lowerFace_latticePolytope_iff.2 ⟨Finset.latticePoint_mem_latticePolytope hα, by
      rw [LaurentRing.sum_mul_latticePoint, hαν]⟩
  -- Choose a point `q` of the face at which an inequality is active only if it is on all of it.
  let g (μ : Φ) : (K → ℝ) →ᵃ[ℝ] ℝ :=
    (negWeight μ.val).toLinearMap.toAffineMap + AffineMap.const ℝ _ (minWeight μ.val S : ℝ)
  have hgy (μ : Φ) (y) : g μ y = -∑ i, (μ.val i : ℝ) * y i + minWeight μ.val S := by simp [g]
  have hPg (y) : y ∈ S.latticePolytope ↔ ∀ μ, g μ y ≤ 0 := by rw [hP]; simp [hgy]
  obtain ⟨q, hq, hact⟩ :=
    S.convex_latticePolytope.lowerFace.exists_mem_zero_iff_forall ⟨_, hα'⟩ g
  by_contra hνΦ
  -- An inequality active at `q` has normal `-ν`, so it allows moving from `q` in direction `-ν`.
  have hdir (μ : Φ) (hμ : g μ q = 0) : (g μ).linear (fun i ↦ -(ν i : ℝ)) ≤ 0 := by
    have hμν : μ.val = -ν := (hν.eq_or_eq_neg_of_forall_sum_mul_eq (hΦ _ μ.property) hdim
      (fun y hy ↦ (mem_lowerFace_latticePolytope_iff.1 hy).2) fun y hy ↦ by
        have := (hact μ).1 hμ y hy
        rw [hgy] at this
        exact (neg_add_eq_zero.1 this)).resolve_left fun h ↦ hνΦ (h ▸ μ.property)
    simpa [g, hμν] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ν i : ℝ)
  obtain ⟨ε, hε, hmem⟩ := exists_pos_smul_add_forall_le g ((hPg q).1 (lowerFace_subset hq)) hdir
  -- The new point lies in the polytope, but its weight is below the least one.
  have hlt := minWeight_le_sum_mul (ν := ν) ((hPg _).2 hmem)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hν.ne_zero
  have hsq : 0 < ∑ i, (ν i : ℝ) * ν i :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.2 (Int.cast_ne_zero.2 hi)⟩
  have hsum : ∑ i, (ν i : ℝ) * (ε • (fun i ↦ -(ν i : ℝ)) + q) i =
      minWeight ν S - ε * ∑ i, (ν i : ℝ) * ν i := by
    rw [← (mem_lowerFace_latticePolytope_iff.1 hq).2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  linarith [mul_pos hε hsq]

end TauCeti
