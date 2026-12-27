/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Field
import TauCeti.Geometry.Manifold.VectorBundle.Section.Evaluation
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Tangent endomorphism fields in a chart

A tangent endomorphism field `A` of a manifold `M` with model vector space `E`, read in the extended
chart at a point `x`, is a map `z ↦ A.inChart x z` from `E` to the endomorphisms of `E`. This file
studies it as a function of both the field and the point.

On a closed manifold the `C^k` fields form a Banach space, `k` finite, and
`(A, z) ↦ A.inChart x z` is of class `C^k` on the product of this space with the chart target. This
is the chart form of the joint regularity of evaluation of `C^k` sections. The expression is linear
in `A`, so its derivative at `(A, z)` is `(Y, w) ↦ Y.inChart x z + D(A.inChart x)(z) w`.

Differential operators whose coefficients are endomorphism fields evaluated along a map, such as the
Cauchy–Riemann operator of an almost complex structure, depend on the field through this expression.

## Main definitions

* `TauCeti.EndomorphismField.inChart`: an endomorphism field read in a chart.

## Main results

* `TauCeti.EndomorphismField.contDiffOn_inChart`: for a fixed `C^n` field it is `C^n` on the chart
  target.
* `TauCeti.EndomorphismField.contDiffOn_uncurry_inChart`: it is jointly `C^k` in the field and the
  point.
* `TauCeti.EndomorphismField.fderiv_uncurry_inChart`: its joint derivative.

## References

* R. Abraham and J. Robbin, *Transversal mappings and flows*, W. A. Benjamin, 1967, Chapter II
  (the evaluation map of a space of `C^k` sections is `C^k`).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.EndomorphismField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A tangent endomorphism field `A` read in the extended chart at `x`: the endomorphism of the
model space given at `z` by `A` at the point of `M` with coordinate `z`, in the trivialization of
the tangent bundle at `x`. The formula is total; it is meaningful on the chart target. -/
def inChart (A : EndomorphismField I n M) (x : M) (z : E) : E →L[ℝ] E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
    ((extChartAt I x).symm z) x ((extChartAt I x).symm z) (A ((extChartAt I x).symm z))

/-- The chart expression in terms of the trivialization of the tangent bundle. -/
theorem inChart_def (A : EndomorphismField I n M) (x : M) (z : E) :
    A.inChart x z = ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x
      ((extChartAt I x).symm z) x ((extChartAt I x).symm z) (A ((extChartAt I x).symm z)) :=
  (rfl)

/-- The zero field reads as zero in a chart. -/
@[simp]
theorem inChart_zero (x : M) (z : E) : (0 : EndomorphismField I n M).inChart x z = 0 := by
  ext v
  simp [inChart, ContinuousLinearMap.inCoordinates]

/-- The chart expression is additive in the field. -/
@[simp]
theorem inChart_add (A B : EndomorphismField I n M) (x : M) (z : E) :
    (A + B).inChart x z = A.inChart x z + B.inChart x z := by
  ext v
  simp [inChart, ContinuousLinearMap.inCoordinates]

/-- The chart expression commutes with negation of the field. -/
@[simp]
theorem inChart_neg (A : EndomorphismField I n M) (x : M) (z : E) :
    (-A).inChart x z = -A.inChart x z := by
  ext v
  simp [inChart, ContinuousLinearMap.inCoordinates]

/-- The chart expression commutes with subtraction of fields. -/
@[simp]
theorem inChart_sub (A B : EndomorphismField I n M) (x : M) (z : E) :
    (A - B).inChart x z = A.inChart x z - B.inChart x z := by
  ext v
  simp [inChart, ContinuousLinearMap.inCoordinates]

/-- The chart expression is homogeneous in the field. -/
@[simp]
theorem inChart_smul (r : ℝ) (A : EndomorphismField I n M) (x : M) (z : E) :
    (r • A).inChart x z = r • A.inChart x z := by
  ext v
  simp [inChart, ContinuousLinearMap.inCoordinates]

/-- On the chart target, the chart expression is multiplicative in the field. -/
theorem inChart_mul (A B : EndomorphismField I n M) (x : M) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    (A * B).inChart x z = A.inChart x z * B.inChart x z :=
  ContinuousLinearMap.inCoordinates_comp _ _
    (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz)

/-- On the chart target, the unit field reads as the identity. -/
theorem inChart_one (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) :
    (1 : EndomorphismField I n M).inChart x z = 1 :=
  ContinuousLinearMap.inCoordinates_id
    (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz)

/-- The chart expression of a `Cⁿ` endomorphism field is `Cⁿ` on the chart target. -/
theorem contDiffOn_inChart (A : EndomorphismField I n M) (x : M) :
    ContDiffOn ℝ n (A.inChart x) (extChartAt I x).target := by
  let e := trivializationAt E (TangentSpace I) x
  have hA : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) n
      (fun y ↦ (trivializationAt (E →L[ℝ] E)
        (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x ⟨y, A y⟩).2) e.baseSet :=
    ((trivializationAt (E →L[ℝ] E) (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      x).contMDiffOn_section_iff (IB := I) (n := (n : ℕ∞ω)) (s := fun y ↦ A y)
        e.open_baseSet fun _ hy ↦ ⟨hy, hy⟩).1 A.contMDiff.contMDiffOn
  have hφ : ContMDiffOn 𝓘(ℝ, E) I n (extChartAt I x).symm (extChartAt I x).target :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by exact_mod_cast le_top)
  refine contMDiffOn_iff_contDiffOn.1 ((hA.comp hφ fun _ hz ↦
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz).congr fun z _ ↦ ?_)
  rw [Function.comp_apply, hom_trivializationAt_apply, inChart_def]

variable [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] {k : ℕ}

/-- **The chart expression of `C^k` endomorphism fields is jointly `C^k`** in the field and the
point: `(A, z) ↦ A.inChart x z` is `C^k` on the product of the Banach space of `C^k` endomorphism
fields of a compact manifold with the chart target. -/
theorem contDiffOn_uncurry_inChart (x : M) :
    ContDiffOn ℝ k (fun q : EndomorphismField I (k : ℕ∞) M × E ↦ q.1.inChart x q.2)
      (univ ×ˢ (extChartAt I x).target) := by
  let e := trivializationAt (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
  have hev : ContMDiff (𝓘(ℝ, EndomorphismField I (k : ℕ∞) M).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) k
      fun q : EndomorphismField I (k : ℕ∞) M × M ↦ (⟨q.2, q.1 q.2⟩ :
        TotalSpace (E →L[ℝ] E) fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContMDiffSection.contMDiff_totalSpace_eval_of_continuous k _ _ _
      (exists_mem_baseSet_trivializationAt I)
      (LinearMap.id : EndomorphismField I (k : ℕ∞) M →ₗ[ℝ] _) <| by
        rw [← topology_eq_frameTopology_trivializationAt (I := I) (n := (k : ℕ∞)) (M := M)]
        exact continuous_id
  have hφ : ContMDiffOn 𝓘(ℝ, E) I k (extChartAt I x).symm (extChartAt I x).target :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).of_le (by exact_mod_cast le_top)
  have hsymm : ContMDiffOn 𝓘(ℝ, EndomorphismField I (k : ℕ∞) M × E)
      (𝓘(ℝ, EndomorphismField I (k : ℕ∞) M).prod I) k
      (fun q : EndomorphismField I (k : ℕ∞) M × E ↦ (q.1, (extChartAt I x).symm q.2))
      (univ ×ˢ (extChartAt I x).target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk <|
      hφ.comp contDiff_snd.contMDiff.contMDiffOn fun q hq ↦ hq.2
  have he : ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) k e e.source :=
    e.contMDiffOn
  have h := contMDiff_snd.comp_contMDiffOn (he.comp (hev.comp_contMDiffOn hsymm) fun q hq ↦ by
    have hz := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hq.2
    exact e.mem_source.2 ⟨hz, hz⟩)
  exact contMDiffOn_iff_contDiffOn.1 <| h.congr fun q _ ↦ by
    simp only [e, Function.comp_apply, hom_trivializationAt_apply, inChart_def]

/-- **The derivative of the chart expression** in the field and the point: at `(A, z)` it sends
`(Y, w)` to `Y.inChart x z + D(A.inChart x)(z) w`. -/
theorem fderiv_uncurry_inChart (hk : k ≠ 0) (x : M) (A Y : EndomorphismField I (k : ℕ∞) M) {z : E}
    (hz : z ∈ (extChartAt I x).target) (w : E) :
    fderiv ℝ (fun q : EndomorphismField I (k : ℕ∞) M × E ↦ q.1.inChart x q.2) (A, z) (Y, w) =
      Y.inChart x z + fderiv ℝ (A.inChart x) z w := by
  have hd : DifferentiableAt ℝ
      (fun q : EndomorphismField I (k : ℕ∞) M × E ↦ q.1.inChart x q.2) (A, z) :=
    ((contDiffOn_uncurry_inChart x).contDiffAt ((isOpen_univ.prod
      (isOpen_extChartAt_target x)).mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simpa using hk)
  have hsplit : (Y, w) = (Y, 0) + ((0 : EndomorphismField I (k : ℕ∞) M), w) := by simp
  rw [hsplit, map_add]
  congr 1
  · -- The expression is affine along the line `t ↦ (A + t Y, z)`.
    have h1 : HasDerivAt (fun t : ℝ ↦ (A + t • Y, z)) (Y, (0 : E)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add A
      rw [one_smul] at h
      exact h.prodMk (hasDerivAt_const 0 z)
    have h2 : HasDerivAt (fun t : ℝ ↦ A.inChart x z + t • Y.inChart x z) (Y.inChart x z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Y.inChart x z)).const_add (A.inChart x z)
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)).unique
      (h2.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
    simp
  · have h1 := hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right A z)
    exact (DFunLike.congr_fun h1.fderiv w).symm

end TauCeti.EndomorphismField
