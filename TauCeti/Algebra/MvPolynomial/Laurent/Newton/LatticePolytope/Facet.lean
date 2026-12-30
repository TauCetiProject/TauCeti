/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LatticePolytope
import TauCeti.Algebra.Module.Primitive.Pi
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Exposed.Hull
import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Primitive normals of the facets of a lattice polytope

A lattice polytope of full dimension is cut out by finitely many inequalities
`minWeight ν S ≤ ∑ᵢ νᵢ yᵢ`, one for each facet, where `ν` is the primitive integer inner normal of
the facet (`TauCeti.exists_finset_isPrimitive_latticePolytope_eq`). The normals occurring are
exactly the primitive vectors whose lower face has codimension one
(`TauCeti.mem_of_finrank_vectorSpan_lowerFace_add_one_eq`), because a set of codimension one has at
most two primitive normals, opposite to each other
(`TauCeti.IsPrimitive.eq_or_eq_neg_of_forall_sum_mul_eq`).

## Main results

* `TauCeti.exists_isPrimitive_forall_sum_mul_eq`: a set of lattice points that does not affinely
  span the space lies, with its convex hull, in a hyperplane with a primitive integer normal.
* `TauCeti.IsPrimitive.eq_or_eq_neg_of_forall_sum_mul_eq`: a primitive normal of a set of
  codimension one is unique up to sign.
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

/-- A set `B` of lattice points that does not affinely span `K → ℝ` lies, with its convex hull, in
a hyperplane `∑ᵢ νᵢ yᵢ = c` whose normal `ν` is a primitive integer vector. -/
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
  have h' : ∑ i, (ν i : ℝ) * ((α i : ℝ) - β i) = 0 := by exact_mod_cast h
  simpa [LaurentRing.latticePoint_apply, mul_sub, sub_eq_zero] using h'

/-- **Primitive normals are unique up to sign.** If the weights for two primitive vectors `ν` and
`ν'` are constant on a set of codimension one, then `ν' = ν` or `ν' = -ν`. -/
theorem IsPrimitive.eq_or_eq_neg_of_forall_sum_mul_eq {ν ν' : K → ℤ} (hν : IsPrimitive ν)
    (hν' : IsPrimitive ν') {F : Set (K → ℝ)}
    (hF : finrank ℝ (vectorSpan ℝ F) + 1 = Fintype.card K) {c c' : ℝ}
    (hc : ∀ y ∈ F, ∑ i, (ν i : ℝ) * y i = c) (hc' : ∀ y ∈ F, ∑ i, (ν' i : ℝ) * y i = c') :
    ν' = ν ∨ ν' = -ν := by
  classical
  have hker := (ker_negWeight_eq_vectorSpan hν.ne_zero hF hc).trans
    (ker_negWeight_eq_vectorSpan hν'.ne_zero hF hc').symm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 <|
    Module.Dual.mem_span_singleton_of_ker_le_ker hker.le
  have hcoord (i : K) : (ν' i : ℝ) = t * ν i := by
    have := LinearMap.congr_fun ht (Pi.single i 1)
    simpa [Pi.single_apply, eq_comm] using this
  have hlat := Toric.isIntegralLattice_intCast_compLeft K
  rcases le_total 0 t with h | h
  · exact .inl <| hlat.eq_of_isPrimitive_of_eq_smul hν hν' h <| by ext i; simp [hcoord]
  · exact .inr <| hlat.eq_of_isPrimitive_of_eq_smul hν.neg hν' (neg_nonneg.2 h) <| by
      ext i; simp [hcoord]

variable {S : Finset (K →₀ ℤ)}

/-- An affine inequality `g ≤ 0` valid on a lattice polytope and active on a face of codimension
one is, up to a positive factor, the inequality `minWeight ν S ≤ ∑ᵢ νᵢ yᵢ` of a primitive integer
vector `ν`. -/
theorem exists_isPrimitive_mul_eq_minWeight_sub {g : (K → ℝ) →ᴬ[ℝ] ℝ}
    (hg : ∀ y ∈ latticePolytope S, g y ≤ 0) (hne : {y ∈ latticePolytope S | g y = 0}.Nonempty)
    (hspan : vectorSpan ℝ {y ∈ latticePolytope S | g y = 0} = g.toAffineMap.linear.ker)
    (hg0 : g.toAffineMap.linear ≠ 0) :
    ∃ ν : K → ℤ, IsPrimitive ν ∧ ∃ t : ℝ, 0 < t ∧
      ∀ y, t * g y = minWeight ν S - ∑ i, (ν i : ℝ) * y i := by
  set P := latticePolytope S
  set F := {y ∈ P | g y = 0}
  have hF : finrank ℝ (vectorSpan ℝ F) + 1 = Fintype.card K := by
    rw [hspan, Module.Dual.finrank_ker_add_one_of_ne_zero hg0, finrank_fintype_fun_eq_card]
  -- The face is the convex hull of lattice points, so it has a primitive normal `μ`.
  obtain ⟨l, hl⟩ : ∃ l : StrongDual ℝ (K → ℝ), F = l.toExposed P :=
    g.isExposed_setOf_eq_of_le hg hne
  obtain ⟨μ, hμ, c, hc⟩ : ∃ μ : K → ℤ, IsPrimitive μ ∧ ∃ c : ℝ,
      ∀ y ∈ F, ∑ i, (μ i : ℝ) * y i = c := by
    have hFB : F = convexHull ℝ (l.toExposed (latticePoint '' (S : Set (K →₀ ℤ)))) := by
      rw [hl, ← ContinuousLinearMap.toExposed_convexHull, ← latticePolytope_def]
    rw [hFB]
    refine exists_isPrimitive_forall_sum_mul_eq (fun y hy ↦ image_subset_range _ _ hy.1) ?_
    rw [← direction_affineSpan, ← affineSpan_convexHull, ← hFB, direction_affineSpan]
    omega
  obtain ⟨q, hqP, hq⟩ := hne
  -- The linear part of `g` is a nonzero multiple of the weight for `μ`.
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 <| Module.Dual.mem_span_singleton_of_ker_le_ker
    ((ker_negWeight_eq_vectorSpan hμ.ne_zero hF hc).trans hspan).ge
  have hgy (y : K → ℝ) : s * g y = c - ∑ i, (μ i : ℝ) * y i := by
    have h := LinearMap.congr_fun hs (y - q)
    have h' : g.toAffineMap.linear (y - q) = g y := by
      have := g.toAffineMap.linear_apply_vsub y q
      simpa [hq] using this
    rw [LinearMap.smul_apply, h', smul_eq_mul, ContinuousLinearMap.coe_coe, map_sub,
      negWeight_apply, negWeight_apply, hc q ⟨hqP, hq⟩] at h
    linarith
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
theorem exists_finset_isPrimitive_latticePolytope_eq (hS : affineSpan ℝ (latticePolytope S) = ⊤) :
    ∃ Φ : Finset (K → ℤ), (∀ ν ∈ Φ, IsPrimitive ν) ∧
      latticePolytope S = {y | ∀ ν ∈ Φ, (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i} ∧
      ∀ ν ∈ Φ, ∃ q ∈ latticePolytope S, ∑ i, (ν i : ℝ) * q i = minWeight ν S ∧
        ∀ μ ∈ Φ, μ ≠ ν → (minWeight μ S : ℝ) < ∑ i, (μ i : ℝ) * q i := by
  classical
  have hpoly : IsConvexPolyhedron (latticePolytope S) := by
    rw [latticePolytope_def]
    exact (S.finite_toSet.image _).isConvexPolyhedron_convexHull
  obtain ⟨ι, _, g, hP, hg⟩ := hpoly.exists_irredundant_presentation
  have hdir : vectorSpan ℝ (latticePolytope S) = ⊤ := by
    rw [← direction_affineSpan, hS, AffineSubspace.direction_top]
  simp only [hS, AffineSubspace.mem_top, true_and] at hP
  have hle (j : ι) (y) (hy : y ∈ latticePolytope S) : g j y ≤ 0 := (Set.ext_iff.1 hP y).1 hy j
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

/-- **Every facet normal occurs in a presentation.** If a lattice polytope of full dimension is cut
out by the inequalities `minWeight ν S ≤ ∑ᵢ νᵢ yᵢ` for `ν` in a finite set `Φ` of primitive vectors,
then `Φ` contains every primitive vector whose lower face has codimension one. -/
theorem mem_of_finrank_vectorSpan_lowerFace_add_one_eq
    (hS : affineSpan ℝ (latticePolytope S) = ⊤) {Φ : Finset (K → ℤ)}
    (hΦ : ∀ ν ∈ Φ, IsPrimitive ν)
    (hP : latticePolytope S = {y | ∀ ν ∈ Φ, (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i})
    {ν : K → ℤ} (hν : IsPrimitive ν)
    (hdim : finrank ℝ (vectorSpan ℝ (lowerFace ν (latticePolytope S))) + 1 = Fintype.card K) :
    ν ∈ Φ := by
  -- Nonzero weights are not constant on `P`.
  have hproper {μ : K → ℤ} (hμ : μ ≠ 0) : lowerFace μ (latticePolytope S) ≠ latticePolytope S := by
    intro h
    have := finrank_vectorSpan_lowerFace_lt hμ (latticePolytope S)
    rw [h, ← direction_affineSpan, hS, AffineSubspace.direction_top, finrank_top,
      finrank_fintype_fun_eq_card] at this
    exact this.false
  have hPne : (latticePolytope S).Nonempty := by
    by_contra h
    exact hproper hν.ne_zero (by simp [not_nonempty_iff_eq_empty.1 h])
  obtain ⟨α, hα, hαν⟩ := exists_weight_eq_minWeight ν (latticePolytope_nonempty_iff.1 hPne)
  have hq : latticePoint α ∈ lowerFace ν (latticePolytope S) :=
    mem_lowerFace_latticePolytope_iff.2 ⟨latticePoint_mem_latticePolytope hα, by
      rw [LaurentRing.sum_mul_latticePoint, hαν]⟩
  -- Some inequality of the presentation is active on the whole face.
  let g (μ : Φ) : (K → ℝ) →ᴬ[ℝ] ℝ :=
    (negWeight μ.val).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (minWeight μ.val S : ℝ)
  have hgy (μ : Φ) (y) : g μ y = -∑ i, (μ.val i : ℝ) * y i + minWeight μ.val S := by simp [g]
  have hPg : latticePolytope S = {y | ∀ μ, g μ y ≤ 0} :=
    hP.trans (by ext y; simp [hgy])
  obtain ⟨I, hI⟩ := IsExposed.eq_setOf_active g (hPg ▸ isExposed_lowerFace ν (latticePolytope S))
    ⟨_, hq⟩
  obtain ⟨⟨μ, hμΦ⟩, hμI⟩ : I.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.1 fun h ↦ hproper hν.ne_zero (hI.trans ?_)
    simpa only [h, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true] using hPg.symm
  have hμ (y) (hy : y ∈ lowerFace ν (latticePolytope S)) :
      ∑ i, (μ i : ℝ) * y i = minWeight μ S := by
    have := ((Set.ext_iff.1 hI y).1 hy).2 _ hμI
    rw [hgy] at this
    linarith
  rcases (hΦ μ hμΦ).eq_or_eq_neg_of_forall_sum_mul_eq hν hdim hμ
    fun y hy ↦ (mem_lowerFace_latticePolytope_iff.1 hy).2 with h | rfl
  · exact h ▸ hμΦ
  -- If `ν = -μ`, then the weight for `μ` is both at least and at most its value on the face.
  refine absurd (lowerFace_subset.antisymm fun y hy ↦ ?_) (hproper (hΦ μ hμΦ).ne_zero)
  refine mem_lowerFace_latticePolytope_iff.2 ⟨hy, le_antisymm ?_ (minWeight_le_sum_mul hy)⟩
  rw [← hμ _ hq]
  simpa using (mem_lowerFace.1 hq).2 y hy

end TauCeti
