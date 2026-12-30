/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LatticePolytope.Basic
public import TauCeti.LinearAlgebra.Matrix.Integer
import TauCeti.Algebra.MvPolynomial.Laurent.Newton.LatticePolytope.Facet
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Convex.Exposed.PrimitiveNormal
import TauCeti.Analysis.Convex.Polyhedron.PrimitiveNormal
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Module.HalfSpace
import TauCeti.Geometry.Toric.Delzant.Pyramid
import TauCeti.MeasureTheory.Measure.Lebesgue.Cone.Unimodular
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The facet formula for the volume of a lattice polytope

Let `P = S.latticePolytope` be the convex hull in `ℝⁿ⁺¹` of a finite set `S` of lattice points. For
a primitive integer vector `ν`, complete `ν` to a unimodular matrix with further rows `A ν`. The map
`realLatticeMap (A ν)` identifies each hyperplane `∑ᵢ νᵢ yᵢ = c` with `ℝⁿ`, so that
`V ν = vol (realLatticeMap (A ν) '' lowerFace ν P)` is the lattice volume of the face of `P` with
inner normal `ν`. It is nonzero only for finitely many `ν`, and
`(n + 1) vol P = -∑_ν minWeight ν S · V ν` over the primitive vectors `ν`
(`Finset.volume_latticePolytope_eq_neg_finsum`).

If `P` has full dimension, it is the union of the pyramids over its facets with apex an interior
point `p`, and the pyramid over the facet with normal `ν` has volume
`(∑ᵢ νᵢ pᵢ - minWeight ν S) · V ν / (n + 1)`. So
`(n + 1) vol P = ∑_ν (∑ᵢ νᵢ pᵢ - minWeight ν S) · V ν`. The right-hand side is an affine function of
`p` which is constant on an open set, so the formula holds for every `p`
(`Finset.volume_latticePolytope_eq_finsum`); the case `p = 0` is the facet formula, and the
vanishing of the linear part is Minkowski's relation `∑_ν V ν · ν = 0`
(`Finset.finsum_mul_volume_lowerFace_eq_zero`).

The formulas hold without an assumption on the dimension of `P`, both sides being zero when `P` is
not full-dimensional. If `P` has codimension one, the two opposite primitive normals of its
hyperplane have `P` itself as lower face, and they contribute equal volumes with opposite signs. If
`P` has larger codimension, every `V ν` is zero.

## Main results

* `Finset.finite_setOf_volume_lowerFace_latticePolytope_ne_zero`: only finitely many primitive
  vectors have a lower face of nonzero lattice volume.
* `Finset.volume_latticePolytope_eq_finsum`: the volume as a signed sum of volumes of pyramids over
  lower faces, with an arbitrary apex. For an apex in the polytope all terms are nonnegative; for an
  exterior apex some can be negative.
* `Finset.volume_latticePolytope_eq_neg_finsum`: the facet formula for the volume.
* `Finset.finsum_mul_volume_lowerFace_eq_zero`: Minkowski's relation between the primitive normals.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Proposition E.8 and Corollary E.9.
-/

public section

open MeasureTheory Module Set

namespace TauCeti

variable {n : ℕ} {S : Finset (Fin (n + 1) →₀ ℤ)}

/-! ### Preparations -/

/-- A lower face for a nonzero vector whose codimension is not one has lattice volume zero. -/
private theorem volume_image_lowerFace_eq_zero {ν : Fin (n + 1) → ℤ} (hν : ν ≠ 0)
    (B : Fin n → Fin (n + 1) → ℤ) (h : finrank ℝ (vectorSpan ℝ
      (lowerFace ν S.latticePolytope)) + 1 ≠ Fintype.card (Fin (n + 1))) :
    volume (realLatticeMap B '' lowerFace ν S.latticePolytope) = 0 := by
  have hlt := finrank_vectorSpan_lowerFace_lt hν S.latticePolytope
  rw [← LinearMap.coe_toAffineMap, Measure.addHaar_image_eq_zero_of_finrank_vectorSpan_lt]
  rw [Fintype.card_fin] at h hlt
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- The volume of the pyramid over a lower face with apex on the inner side of the face. -/
private theorem mul_volume_convexJoin_lowerFace {ν : Fin (n + 1) → ℤ}
    {B : Fin n → Fin (n + 1) → ℤ} (hB : IsUnit (Matrix.of (Fin.cons ν B)).det)
    {p : Fin (n + 1) → ℝ} (hp : (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * p i) :
    (n + 1) * volume.real (convexJoin ℝ {p} (lowerFace ν S.latticePolytope)) =
      (∑ i, (ν i : ℝ) * p i - minWeight ν S) *
        volume.real (realLatticeMap B '' lowerFace ν S.latticePolytope) := by
  rw [measureReal_def, Measure.volume_convexJoin_singleton_eq_of_isUnit_det hB p
      (isCompact_lowerFace_latticePolytope ν S).isClosed.measurableSet
      fun y hy ↦ (mem_lowerFace_latticePolytope_iff.1 hy).2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hp), ← measureReal_def]
  field

/-! ### The pyramid decomposition with an arbitrary apex -/

variable {A : (Fin (n + 1) → ℤ) → Fin n → Fin (n + 1) → ℤ}

/-- The volume as a finite sum over primitive normals, for a polytope in a hyperplane: the volume is
zero, and the two primitive normals of the hyperplane contribute opposite terms. -/
private theorem exists_finset_volume_eq_sum_of_affineSpan_ne_top
    (hA : ∀ ν, IsPrimitive ν → IsUnit (Matrix.of (Fin.cons ν (A ν))).det)
    (hS : affineSpan ℝ S.latticePolytope ≠ ⊤) :
    ∃ Φ : Finset (Fin (n + 1) → ℤ), (∀ ν ∈ Φ, IsPrimitive ν) ∧
      (∀ ν, IsPrimitive ν → ν ∉ Φ →
        volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) = 0) ∧
      ∀ p : Fin (n + 1) → ℝ, (n + 1) * volume.real S.latticePolytope =
        ∑ ν ∈ Φ, (∑ i, (ν i : ℝ) * p i - minWeight ν S) *
          volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) := by
  have hvol : volume.real S.latticePolytope = 0 := by
    rw [measureReal_def, measure_mono_null (subset_affineSpan ℝ _)
      (Measure.addHaar_affineSubspace volume _ hS), ENNReal.toReal_zero]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp⟩
  have hPne := Finset.latticePolytope_nonempty_iff.2 hne
  -- The polytope lies in a hyperplane with primitive normal `μ`.
  obtain ⟨μ, hμ, c, hc⟩ : ∃ μ : Fin (n + 1) → ℤ, IsPrimitive μ ∧ ∃ c : ℝ,
      ∀ y ∈ S.latticePolytope, ∑ i, (μ i : ℝ) * y i = c := by
    simp only [Finset.latticePolytope_def]
    refine exists_isPrimitive_forall_sum_mul_eq (image_subset_range _ _) ?_
    rw [← direction_affineSpan, ← affineSpan_convexHull, ← Finset.latticePolytope_def,
      direction_affineSpan, ← finrank_fintype_fun_eq_card ℝ]
    exact Submodule.finrank_lt fun h ↦ hS <|
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hPne).2 h
  -- So the polytope is its own lower face for `μ` and for `-μ`.
  have hface {ν : Fin (n + 1) → ℤ} {d : ℝ}
      (hd : ∀ y ∈ S.latticePolytope, ∑ i, (ν i : ℝ) * y i = d) :
      lowerFace ν S.latticePolytope = S.latticePolytope ∧ (minWeight ν S : ℝ) = d := by
    have h : lowerFace ν S.latticePolytope = S.latticePolytope :=
      lowerFace_subset.antisymm fun y hy ↦
        mem_lowerFace.2 ⟨hy, fun z hz ↦ (hd y hy).trans (hd z hz).symm |>.le⟩
    obtain ⟨q, hq⟩ := hPne
    exact ⟨h, (mem_lowerFace_latticePolytope_iff.1 (h.symm ▸ hq)).2.symm.trans (hd q hq)⟩
  obtain ⟨hF, hm⟩ := hface hc
  obtain ⟨hF', hm'⟩ := hface (ν := -μ) (d := -c) fun y hy ↦ by simp [hc y hy]
  refine ⟨{μ, -μ}, by simp [hμ], fun ν hν hνΦ ↦ ?_, fun p ↦ ?_⟩
  · rw [measureReal_def, volume_image_lowerFace_eq_zero hν.ne_zero _ fun hdim ↦ hνΦ ?_,
      ENNReal.toReal_zero]
    simpa using hμ.eq_or_eq_neg_of_forall_sum_mul_eq hν hdim
      (fun y hy ↦ hc y (lowerFace_subset hy))
      fun y hy ↦ (mem_lowerFace_latticePolytope_iff.1 hy).2
  · have hV := Measure.volume_realLatticeMap_image_eq_of_isUnit_det (hA μ hμ) (hA _ hμ.neg)
      (.inr rfl) S.isCompact_latticePolytope.isClosed.measurableSet hc
    rw [Finset.sum_pair (self_ne_neg.2 hμ.ne_zero), hF, hF', hm, hm', hvol]
    simp only [measureReal_def, hV, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    ring

/-- The volume of a full-dimensional lattice polytope as the sum of the volumes of the pyramids over
the facets of a presentation, with apex strictly inside all of their half-spaces. -/
private theorem volume_eq_sum_of_forall_minWeight_lt
    (hA : ∀ ν, IsPrimitive ν → IsUnit (Matrix.of (Fin.cons ν (A ν))).det)
    {Φ : Finset (Fin (n + 1) → ℤ)} (hΦ : ∀ ν ∈ Φ, IsPrimitive ν)
    (hP : S.latticePolytope = {y | ∀ ν ∈ Φ, (minWeight ν S : ℝ) ≤ ∑ i, (ν i : ℝ) * y i})
    (hact : ∀ ν ∈ Φ, ∃ q ∈ S.latticePolytope, ∑ i, (ν i : ℝ) * q i = minWeight ν S ∧
      ∀ μ ∈ Φ, μ ≠ ν → (minWeight μ S : ℝ) < ∑ i, (μ i : ℝ) * q i)
    {p : Fin (n + 1) → ℝ} (hp : ∀ ν ∈ Φ, (minWeight ν S : ℝ) < ∑ i, (ν i : ℝ) * p i) :
    (n + 1) * volume.real S.latticePolytope =
      ∑ ν ∈ Φ, (∑ i, (ν i : ℝ) * p i - minWeight ν S) *
        volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) := by
  have hcpt := S.isCompact_latticePolytope
  have : Nonempty Φ := by
    refine Finset.nonempty_coe_sort.2 (Finset.ne_empty_iff_nonempty.1 ?_)
    rintro rfl
    exact noncompact_univ (Fin (n + 1) → ℝ) (by rw [hP] at hcpt; simpa using hcpt)
  have hface (ν : Fin (n + 1) → ℤ) : {y ∈ S.latticePolytope | ∑ k, (ν k : ℝ) * y k =
      minWeight ν S} = lowerFace ν S.latticePolytope :=
    Set.ext fun y ↦ mem_lowerFace_latticePolytope_iff.symm
  have hvol := Toric.volume_setOf_forall_le_eq_sum_volume_convexJoin (P := S.latticePolytope)
    (u := fun (ν : Φ) k ↦ (ν.val k : ℝ)) (c := fun ν ↦ (minWeight ν.val S : ℝ))
    (hP.trans (by simp)) hcpt.isBounded
    (fun ν ↦
      have ⟨q, hq, hqν, hlt⟩ := hact ν.val ν.property
      ⟨q, hq, hqν, fun μ hμ ↦ hlt _ μ.property (Subtype.coe_ne_coe.2 hμ)⟩)
    (p := p) fun ν ↦ hp ν.val ν.property
  simp only [hface] at hvol
  have hfin (ν : Φ) : volume (convexJoin ℝ {p} (lowerFace ν.val S.latticePolytope)) ≠ ⊤ :=
    (isCompact_singleton.convexJoin (isCompact_lowerFace_latticePolytope _ _)).measure_ne_top
  rw [measureReal_def, hvol, ENNReal.toReal_sum fun ν _ ↦ hfin ν, Finset.mul_sum,
    ← Finset.sum_coe_sort Φ]
  exact Finset.sum_congr rfl fun ν _ ↦
    mul_volume_convexJoin_lowerFace (hA _ (hΦ _ ν.property)) (hp _ ν.property).le

/-- The volume as a finite sum over the facet normals, for a full-dimensional polytope. -/
private theorem exists_finset_volume_eq_sum_of_affineSpan_eq_top
    (hA : ∀ ν, IsPrimitive ν → IsUnit (Matrix.of (Fin.cons ν (A ν))).det)
    (hS : affineSpan ℝ S.latticePolytope = ⊤) :
    ∃ Φ : Finset (Fin (n + 1) → ℤ), (∀ ν ∈ Φ, IsPrimitive ν) ∧
      (∀ ν, IsPrimitive ν → ν ∉ Φ →
        volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) = 0) ∧
      ∀ p : Fin (n + 1) → ℝ, (n + 1) * volume.real S.latticePolytope =
        ∑ ν ∈ Φ, (∑ i, (ν i : ℝ) * p i - minWeight ν S) *
          volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) := by
  obtain ⟨Φ, hΦ, hP, hact⟩ := exists_finset_isPrimitive_latticePolytope_eq hS
  refine ⟨Φ, hΦ, fun ν hν hνΦ ↦ ?_, fun p ↦ ?_⟩
  · rw [measureReal_def, volume_image_lowerFace_eq_zero hν.ne_zero _ fun hdim ↦
      hνΦ (mem_of_finrank_vectorSpan_lowerFace_add_one_eq hS hΦ hP hν hdim), ENNReal.toReal_zero]
  set V : (Fin (n + 1) → ℤ) → ℝ := fun ν ↦
    volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope)
  -- The formula holds for `p` in the interior of the polytope.
  have hint {x} (hx : x ∈ interior S.latticePolytope) : (n + 1) * volume.real S.latticePolytope
      = ∑ ν ∈ Φ, (∑ i, (ν i : ℝ) * x i - minWeight ν S) * V ν := by
    refine volume_eq_sum_of_forall_minWeight_lt hA hΦ hP hact fun ν hν ↦ ?_
    have h := lt_apply_of_mem_interior (φ := -(negWeight ν).toLinearMap) (c := minWeight ν S)
      (neg_ne_zero.2 fun h ↦ (hΦ ν hν).ne_zero <|
        negWeight_eq_zero_iff.1 (ContinuousLinearMap.coe_injective h))
      (fun y hy ↦ by simpa using minWeight_le_sum_mul (ν := ν) hy) hx
    simpa using h
  -- Its linear part is constant on the interior, hence zero.
  obtain ⟨q, hq⟩ := S.convex_latticePolytope.interior_nonempty_iff_affineSpan_eq_top.2 hS
  have hlin : ∑ ν ∈ Φ, V ν • negWeight ν = 0 := by
    rw [← (∑ ν ∈ Φ, V ν • negWeight ν).fderiv (x := q)]
    refine fderiv_eq_zero_of_eqOn_const ℝ isOpen_interior
      (c := -((n + 1) * volume.real S.latticePolytope + ∑ ν ∈ Φ, minWeight ν S * V ν))
      (fun x hx ↦ ?_) hq
    beta_reduce
    rw [hint hx, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, sum_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [smul_apply, negWeight_apply, smul_eq_mul]
    ring
  have hsum (x : Fin (n + 1) → ℝ) : ∑ ν ∈ Φ, (∑ i, (ν i : ℝ) * x i - minWeight ν S) * V ν =
      -∑ ν ∈ Φ, minWeight ν S * V ν := by
    have h := DFunLike.congr_fun hlin x
    simp only [sum_apply, smul_apply, negWeight_apply,
      smul_eq_mul, mul_neg, Finset.sum_neg_distrib, zero_apply,
      neg_eq_zero] at h
    simp only [mul_comm _ (V _), mul_sub, Finset.sum_sub_distrib, h, zero_sub]
  rw [hint hq, hsum, hsum]

/-- The volume as a finite sum over primitive normals, in any dimension. -/
private theorem exists_finset_volume_eq_sum (S : Finset (Fin (n + 1) →₀ ℤ))
    (hA : ∀ ν, IsPrimitive ν → IsUnit (Matrix.of (Fin.cons ν (A ν))).det) :
    ∃ Φ : Finset (Fin (n + 1) → ℤ), (∀ ν ∈ Φ, IsPrimitive ν) ∧
      (∀ ν, IsPrimitive ν → ν ∉ Φ →
        volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) = 0) ∧
      ∀ p : Fin (n + 1) → ℝ, (n + 1) * volume.real S.latticePolytope =
        ∑ ν ∈ Φ, (∑ i, (ν i : ℝ) * p i - minWeight ν S) *
          volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) := by
  by_cases hS : affineSpan ℝ S.latticePolytope = ⊤
  · exact exists_finset_volume_eq_sum_of_affineSpan_eq_top hA hS
  · exact exists_finset_volume_eq_sum_of_affineSpan_ne_top hA hS

/-- A sum over primitive vectors weighted by the lattice volumes of the lower faces is a sum over
any finite set of primitive vectors outside of which these volumes vanish. -/
private theorem finsum_mul_volume_eq_sum {Φ : Finset (Fin (n + 1) → ℤ)}
    (hΦ : ∀ ν ∈ Φ, IsPrimitive ν)
    (hzero : ∀ ν, IsPrimitive ν → ν ∉ Φ →
      volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) = 0)
    (f : (Fin (n + 1) → ℤ) → ℝ) :
    ∑ᶠ (ν : Fin (n + 1) → ℤ) (_ : IsPrimitive ν),
        f ν * volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) =
      ∑ ν ∈ Φ, f ν * volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) :=
  finsum_cond_eq_sum_of_cond_iff _ fun {ν} hν ↦
    ⟨fun h ↦ by_contra fun hνΦ ↦ hν (by rw [hzero ν h hνΦ, mul_zero]), hΦ ν⟩

/-! ### The facet formulas -/

/-- Only finitely many primitive vectors have a lower face of nonzero volume in the coordinates
`A ν`, for any integer matrices `A ν`: such a lower face has codimension one in the ambient space.
For a full-dimensional lattice polytope these faces are facets. -/
theorem _root_.Finset.finite_setOf_volume_lowerFace_latticePolytope_ne_zero
    (S : Finset (Fin (n + 1) →₀ ℤ)) (A : (Fin (n + 1) → ℤ) → Fin n → Fin (n + 1) → ℤ) :
    {ν | IsPrimitive ν ∧
      volume (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) ≠ 0}.Finite :=
  S.isConvexPolyhedron_latticePolytope.finite_setOf_finrank_vectorSpan_lowerFace_add_one_eq.subset
    fun ν ⟨hν, hne⟩ ↦ ⟨hν, not_not.1 (mt (volume_image_lowerFace_eq_zero hν.ne_zero (A ν)) hne)⟩

/-- **The pyramid formula with an arbitrary apex.** For every point `p`, inside or outside the
lattice polytope `P = S.latticePolytope`,
`(n + 1) vol P = ∑_ν (∑ᵢ νᵢ pᵢ - minWeight ν S) · vol (realLatticeMap (A ν) '' lowerFace ν P)`
over the primitive integer vectors `ν`, where `A ν` completes `ν` to a unimodular matrix. Up to the
factor `n + 1`, the summand for `ν` is the volume of the pyramid with apex `p` over the lower face
for `ν`, with a negative sign if `∑ᵢ νᵢ pᵢ < minWeight ν S`, which happens only for `p` outside
`P`. -/
theorem _root_.Finset.volume_latticePolytope_eq_finsum (S : Finset (Fin (n + 1) →₀ ℤ))
    (hA : ∀ ν, IsPrimitive ν → IsUnit (Matrix.of (Fin.cons ν (A ν))).det)
    (p : Fin (n + 1) → ℝ) :
    (n + 1) * volume.real S.latticePolytope =
      ∑ᶠ (ν : Fin (n + 1) → ℤ) (_ : IsPrimitive ν), (∑ i, (ν i : ℝ) * p i - minWeight ν S) *
        volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) := by
  obtain ⟨Φ, hΦ, hzero, h⟩ := exists_finset_volume_eq_sum S hA
  rw [finsum_mul_volume_eq_sum hΦ hzero, ← h]

/-- **The facet formula for the volume of a lattice polytope.** For `P = S.latticePolytope`,
`(n + 1) vol P = -∑_ν minWeight ν S · vol (realLatticeMap (A ν) '' lowerFace ν P)` over the
primitive integer vectors `ν`, where `A ν` completes `ν` to a unimodular matrix. Only the finitely
many `ν` whose lower face has codimension one in the ambient space contribute. For `P` of full
dimension they are the inner normals of the facets; for `P` of codimension one they are the two
primitive normals of its hyperplane, whose terms cancel
(`Finset.finite_setOf_volume_lowerFace_latticePolytope_ne_zero`). -/
theorem _root_.Finset.volume_latticePolytope_eq_neg_finsum (S : Finset (Fin (n + 1) →₀ ℤ))
    (hA : ∀ ν, IsPrimitive ν → IsUnit (Matrix.of (Fin.cons ν (A ν))).det) :
    (n + 1) * volume.real S.latticePolytope =
      -∑ᶠ (ν : Fin (n + 1) → ℤ) (_ : IsPrimitive ν), (minWeight ν S : ℝ) *
        volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) := by
  obtain ⟨Φ, hΦ, hzero, h⟩ := exists_finset_volume_eq_sum S hA
  rw [finsum_mul_volume_eq_sum hΦ hzero, h 0]
  simp

/-- **Minkowski's relation for a lattice polytope.** The primitive vectors `ν`, weighted by the
lattice volumes of their lower faces, sum to zero; the statement is for each coordinate. For a
full-dimensional polytope this is a relation between the inner normals of the facets. -/
theorem _root_.Finset.finsum_mul_volume_lowerFace_eq_zero (S : Finset (Fin (n + 1) →₀ ℤ))
    (hA : ∀ ν, IsPrimitive ν → IsUnit (Matrix.of (Fin.cons ν (A ν))).det) (i : Fin (n + 1)) :
    ∑ᶠ (ν : Fin (n + 1) → ℤ) (_ : IsPrimitive ν), (ν i : ℝ) *
      volume.real (realLatticeMap (A ν) '' lowerFace ν S.latticePolytope) = 0 := by
  obtain ⟨Φ, hΦ, hzero, h⟩ := exists_finset_volume_eq_sum S hA
  -- Compare the pyramid formulas for the apexes `0` and `eᵢ`.
  have hdiff := (h (Pi.single i 1)).symm.trans (h 0)
  rw [finsum_mul_volume_eq_sum hΦ hzero]
  simpa [Pi.single_apply, sub_mul, Finset.sum_sub_distrib] using hdiff

end TauCeti
