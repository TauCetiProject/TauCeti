/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.LinearAlgebra.Pi.FunLeft
import TauCeti.Geometry.Manifold.PartitionOfUnity.LocallyConstant

/-!
# Evaluation at finitely many points on the conformal Sobolev space

Let `U ⊆ ℝ × ℝ` be an open set with a weight `ρ` of bounded geometry and let `2 < p < ∞`, so that
every element of `W^{1,p}_0(U, V)` has a bounded continuous representative
(`TauCeti.ConformalSobolev.continuousValue`). For a finite family of points `z : κ → ℝ × ℝ`, this
file studies the evaluation map
`TauCeti.ConformalSobolev.pointEval p hρ z : W^{1,p}_0(U, V) → V^κ`, `ξ ↦ (ξ (z i))ᵢ`,
the linearization of the evaluation of maps at marked points.

* **Interpolation.** Every function on a finite subset of `U` is the restriction of a test section
  (`TauCeti.ConformalSobolev.exists_testSection_eqOn`).
* **The range.** For points of `U`, possibly with repetitions, the values of the evaluation map are
  exactly the tuples which agree at coinciding points
  (`TauCeti.ConformalSobolev.range_pointEval`): the range depends only on the partition of the
  index set according to equality of the points. For distinct points the evaluation map is onto
  (`TauCeti.ConformalSobolev.surjective_pointEval`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.4 (evaluation maps).
-/

public section

noncomputable section

open Function Set
open scoped ENNReal Manifold

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} {κ : Type*}

/-- **Interpolation by test sections.** Every function on a finite subset `Z` of an open set `U`
is the restriction of a test section in `U`. -/
theorem exists_testSection_eqOn (hU : IsOpen U) {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) (hZU : Z ⊆ U)
    (f : ℝ × ℝ → V) : ∃ ξ : testSection V U, EqOn ξ f Z := by
  obtain ⟨K, hK, hZK, hKU⟩ := exists_compact_between hZ.isCompact hU hZU
  -- A smooth function equal to `f` on `Z` and to `0` off the interior of the compact set `K ⊆ U`.
  obtain ⟨ψ, hψ0, hψ⟩ := exists_contMDiffMap_eventually_eq_of_finite 𝓘(ℝ, ℝ × ℝ) (n := 2) hZ
    isOpen_interior.isClosed_compl (disjoint_compl_left_iff_subset.2 hZK) f
  have hψK (x : ℝ × ℝ) (hx : x ∉ K) : ψ x = 0 :=
    hψ0.self_of_nhdsSet x fun h ↦ hx (interior_subset h)
  exact ⟨⟨ψ, mem_testSection_iff.2 ⟨ψ.contMDiff.contDiff, .intro hK hψK,
    (closure_minimal (support_subset_iff'.2 hψK) hK.isClosed).trans hKU⟩⟩,
    fun x hx ↦ (hψ x hx).self_of_nhds⟩

variable [CompleteSpace V] [Fact (1 ≤ p)]

variable (p) in
/-- **Evaluation at a family of points** on `W^{1,p}_0(U, V)`, for a weight `ρ` of bounded geometry
on `U` and `2 < p < ∞`: the continuous linear map sending `ξ` to the values of its continuous
representative at the points `z i`. For `p ≤ 2` it is `0`, as
`TauCeti.ConformalSobolev.continuousValue` is. -/
def pointEval (hρ : HasBoundedGeometry U ρ) (z : κ → ℝ × ℝ) : W1p V U ρ p →L[ℝ] (κ → V) :=
  ContinuousLinearMap.pi fun i ↦ (BoundedContinuousFunction.evalCLM ℝ (z i)).comp
    (continuousValue p hρ)

/-- The evaluation map takes the values of the continuous representative. -/
@[simp]
theorem pointEval_apply (hρ : HasBoundedGeometry U ρ) (z : κ → ℝ × ℝ) (ξ : W1p V U ρ p) (i : κ) :
    pointEval p hρ z ξ i = continuousValue p hρ ξ (z i) :=
  (rfl)

/-- On a test section the evaluation map takes the values of the section. -/
theorem pointEval_toW1p (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) (z : κ → ℝ × ℝ)
    (ξ : testSection V U) : pointEval p hρ z (toW1p p hρ.isWeight ξ) = (ξ : ℝ × ℝ → V) ∘ z := by
  ext i
  rw [pointEval_apply, coe_continuousValue_toW1p hρ hp hpt, comp_apply]

/-- **The range of the evaluation map.** For `2 < p < ∞` and a finite family of points of `U`,
possibly with repetitions, the values of the evaluation map on `W^{1,p}_0(U, V)` are exactly the
tuples of the form `(f (z i))ᵢ`, that is, those which agree at coinciding points
(`LinearMap.mem_range_funLeft_iff`). -/
theorem range_pointEval [Finite κ] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {z : κ → ℝ × ℝ} (hz : ∀ i, z i ∈ U) :
    (pointEval (V := V) p hρ z).range = (LinearMap.funLeft ℝ V z).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact ⟨continuousValue p hρ ξ, rfl⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨ξ, hξ⟩ := exists_testSection_eqOn hρ.isWeight.isOpen (finite_range z)
      (range_subset_iff.2 hz) f
    exact ⟨toW1p p hρ.isWeight ξ, (pointEval_toW1p hρ hp hpt z ξ).trans
      (funext fun i ↦ hξ (mem_range_self i))⟩

/-- **Evaluation at distinct points is onto.** For `2 < p < ∞` and finitely many distinct points
of `U`, the evaluation map on `W^{1,p}_0(U, V)` is onto `V^κ`. -/
theorem surjective_pointEval [Finite κ] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {z : κ → ℝ × ℝ} (hz : ∀ i, z i ∈ U) (hzi : Injective z) :
    Surjective (pointEval (V := V) p hρ z) :=
  LinearMap.range_eq_top.1 ((range_pointEval hρ hp hpt hz).trans
    (LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective ℝ V z hzi)))

end TauCeti.ConformalSobolev
