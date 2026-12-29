/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.LocallyConstant
import TauCeti.LinearAlgebra.Prod.Ker
import TauCeti.LinearAlgebra.Submodule.Quotient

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
  (`TauCeti.ConformalSobolev.pointEval_surjective`).
* **Operators together with evaluation.** Let `U` be connected, let `D` be a bounded operator on
  `W^{1,p}_0(U, V)` and let `T` be a subspace of its target which spans the cokernel of `D` off null
  sets: `S ⊔ T = ⊤` for every closed subspace `S` of finite codimension that contains `D ξ` for the
  test sections `ξ` supported in a connected open subset of `U` of full measure. Then
  `ξ ↦ (D ξ, (ξ (z i))ᵢ)` and `T × 0` together span a dense subspace of the pairs `(y, a)` with `a`
  in the range of the evaluation map
  (`TauCeti.ConformalSobolev.topologicalClosure_range_prod_pointEval_sup_prod_bot_eq`). If `Y` is
  complete and the range of `D` has finite codimension, they span all of these pairs
  (`TauCeti.ConformalSobolev.range_prod_pointEval_sup_prod_bot_eq`), and when `T` is spanned by a
  set, finitely many of its elements suffice
  (`TauCeti.ConformalSobolev.exists_fin_range_prod_pointEval_sup_span_range_prod_bot_eq`). The
  hypothesis on `T` is what unique continuation gives when `D` is a real Cauchy–Riemann operator.
* **Dependence on the point.** Near every point of `U` the elements of `W^{1,p}_0(U, V)` satisfy a
  Hölder estimate that is uniform on bounded sets
  (`TauCeti.ConformalSobolev.exists_forall_mem_ball_dist_continuousValue_le`), so the evaluation at
  a point of `U` depends continuously on the point in the operator norm
  (`TauCeti.ConformalSobolev.continuousOn_evalCLM_comp_continuousValue`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.4 (evaluation maps) and Appendix B.1 (Morrey's
  inequality).
-/

public section

noncomputable section

open Function MeasureTheory Metric Module Set
open scoped BoundedContinuousFunction ENNReal NNReal Manifold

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
tuples of the form `(f (z i))ᵢ`, that is, those which agree at coinciding points (the tuples `a`
with `a.FactorsThrough z`). -/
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
theorem pointEval_surjective [Finite κ] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {z : κ → ℝ × ℝ} (hz : ∀ i, z i ∈ U) (hzi : Injective z) :
    Surjective (pointEval (V := V) p hρ z) :=
  LinearMap.range_eq_top.1 ((range_pointEval hρ hp hpt hz).trans
    (LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective ℝ V z hzi)))

/-! ### Operators together with evaluation -/

section Operator

variable [FiniteDimensional ℝ V] [Finite κ] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : κ → ℝ × ℝ} {D : W1p V U ρ p →L[ℝ] Y} {T : Submodule ℝ Y}

/-- **An operator together with evaluation has dense range, up to a subspace spanning its
cokernel.** Let `U` be a connected open set with a weight of bounded geometry, let `2 < p < ∞`, and
let `z i` be finitely many points of `U`, possibly with repetitions. Let `D` be a bounded operator
on `W^{1,p}_0(U, V)` and `T` a subspace of its target `Y` such that `S ⊔ T = ⊤` for every closed
subspace `S` of finite codimension that contains `D ξ` for all test sections `ξ` supported in some
connected open `Ω ⊆ U` of full measure. Then the pairs `(D ξ + t, (ξ (z i))ᵢ)`, `t ∈ T`, are dense
in the pairs `(y, a)` for which `a` agrees at coinciding points. The range of `D` need not be
closed. -/
theorem topologicalClosure_range_prod_pointEval_sup_prod_bot_eq (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hU : IsPreconnected U) (hz : ∀ i, z i ∈ U)
    (hT : ∀ Ω : Set (ℝ × ℝ), IsOpen Ω → IsPreconnected Ω → Ω ⊆ U → volume (U \ Ω) = 0 →
      ∀ S : Submodule ℝ Y, IsClosed (S : Set Y) → S.CoFG →
        (∀ ξ : testSection V U, tsupport (ξ : ℝ × ℝ → V) ⊆ Ω → D (toW1p p hρ.isWeight ξ) ∈ S) →
          S ⊔ T = ⊤) :
    ((D.prod (pointEval p hρ z)).range ⊔ T.prod ⊥).topologicalClosure =
      (⊤ : Submodule ℝ Y).prod (LinearMap.funLeft ℝ V z).range := by
  cases nonempty_fintype κ
  rw [← range_pointEval hρ hp hpt hz]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (sup_le ?_ ?_) ?_) ?_
  · rintro _ ⟨ξ, rfl⟩
    exact ⟨Submodule.mem_top, ξ, rfl⟩
  · exact Submodule.prod_mono le_top bot_le
  · rw [Submodule.prod_coe]
    exact isClosed_univ.prod (Submodule.isClosed_of_finiteDimensional _)
  rintro ⟨y, _⟩ ⟨-, ξ, rfl⟩
  refine (Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero _ _).2 fun Λ hΛ ↦ ?_
  have hD (ζ : W1p V U ρ p) : Λ (D ζ, pointEval p hρ z ζ) = 0 :=
    hΛ _ (Submodule.mem_sup_left ⟨ζ, rfl⟩)
  -- The restriction of `Λ` to the first factor vanishes on `T` and on `D ξ` for the test sections
  -- `ξ` supported in the complement of the points, which is connected and of full measure.
  have hZ : (range z).Finite := finite_range z
  -- Finite sets are null for Lebesgue measure on the plane, the product of that on the line.
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (NullSingletonClass (volume.prod volume))
  have hS := hT (U \ range z) (hρ.isWeight.isOpen.sdiff hZ.isClosed)
    (hU.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (by simp [one_add_one_eq_two])
      hρ.isWeight.isOpen (hZ.isClosed.preimage continuous_subtypeVal)
      (hZ.preimage Subtype.val_injective.injOn).isDiscrete) sdiff_subset
    (measure_mono_null (by simp) (hZ.measure_zero volume))
    (Λ.comp (ContinuousLinearMap.inl ℝ Y (κ → V))).ker
    (Λ.comp (ContinuousLinearMap.inl ℝ Y (κ → V))).isClosed_ker (Submodule.CoFG.ker _)
    fun ζ hζ ↦ by
      have hev : pointEval p hρ z (toW1p p hρ.isWeight ζ) = 0 := by
        ext i
        rw [pointEval_toW1p hρ hp hpt, comp_apply,
          image_eq_zero_of_notMem_tsupport fun hi ↦ (hζ hi).2 (mem_range_self i), Pi.zero_apply]
      simpa [hev] using hD (toW1p p hρ.isWeight ζ)
  rw [sup_eq_left.2 fun t ht ↦ by
    simpa using hΛ (t, 0) (Submodule.mem_sup_right ⟨ht, zero_mem _⟩)] at hS
  have hinl (w : Y) : Λ (w, 0) = 0 := by
    simpa using (hS ▸ Submodule.mem_top : w ∈ (Λ.comp (ContinuousLinearMap.inl ℝ Y (κ → V))).ker)
  have hadd : ((y, pointEval p hρ z ξ) : Y × (κ → V)) =
      (y - D ξ, 0) + (D ξ, pointEval p hρ z ξ) := by simp
  exact (congrArg Λ hadd).trans (by rw [map_add, hinl, hD, add_zero])

variable [CompleteSpace Y]

/-- **An operator together with evaluation has the largest possible range, up to a subspace
spanning its cokernel.** Under the hypotheses of
`TauCeti.ConformalSobolev.topologicalClosure_range_prod_pointEval_sup_prod_bot_eq`, if `Y` is
complete and the range of `D` has finite codimension, then the pairs `(D ξ + t, (ξ (z i))ᵢ)`,
`t ∈ T`, are exactly the pairs `(y, a)` for which `a` agrees at coinciding points. -/
theorem range_prod_pointEval_sup_prod_bot_eq (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hU : IsPreconnected U) (hz : ∀ i, z i ∈ U) (hD : D.range.CoFG)
    (hT : ∀ Ω : Set (ℝ × ℝ), IsOpen Ω → IsPreconnected Ω → Ω ⊆ U → volume (U \ Ω) = 0 →
      ∀ S : Submodule ℝ Y, IsClosed (S : Set Y) → S.CoFG →
        (∀ ξ : testSection V U, tsupport (ξ : ℝ × ℝ → V) ⊆ Ω → D (toW1p p hρ.isWeight ξ) ∈ S) →
          S ⊔ T = ⊤) :
    (D.prod (pointEval p hρ z)).range ⊔ T.prod ⊥ =
      (⊤ : Submodule ℝ Y).prod (LinearMap.funLeft ℝ V z).range := by
  cases nonempty_fintype κ
  have : FiniteDimensional ℝ (Y ⧸ D.range) := hD
  have := ContinuousLinearMap.finiteDimensional_quotient_range_prod D (pointEval p hρ z)
  rw [← topologicalClosure_range_prod_pointEval_sup_prod_bot_eq hρ hp hpt hU hz hT]
  exact (Submodule.isClosed_mono_of_finiteDimensional_quotient
    (D.prod (pointEval p hρ z)).isClosed_range_of_finite_coker
      le_sup_left).submodule_topologicalClosure_eq.symm

omit [CompleteSpace Y] in
/-- **Finitely many directions suffice for an operator with evaluation.** Let the range of `D` have
finite codimension. If the range of `ξ ↦ (D ξ, (ξ (z i))ᵢ)` and the pairs `(t, 0)`, for `t` in the
span of a set `s`, together span the pairs `(y, a)` for which `a` agrees at coinciding points, then
finitely many elements of `s` already do. -/
theorem exists_fin_range_prod_pointEval_sup_span_range_prod_bot_eq (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (hz : ∀ i, z i ∈ U) (hD : D.range.CoFG) {s : Set Y}
    (hs : (D.prod (pointEval p hρ z)).range ⊔ (Submodule.span ℝ s).prod ⊥ =
      (⊤ : Submodule ℝ Y).prod (LinearMap.funLeft ℝ V z).range) :
    ∃ (n : ℕ) (d : Fin n → Y), (∀ i, d i ∈ s) ∧
      (D.prod (pointEval p hρ z)).range ⊔ (Submodule.span ℝ (range d)).prod ⊥ =
        (⊤ : Submodule ℝ Y).prod (LinearMap.funLeft ℝ V z).range := by
  cases nonempty_fintype κ
  rw [← range_pointEval hρ hp hpt hz] at hs ⊢
  have : FiniteDimensional ℝ (Y ⧸ D.range) := hD
  have : FiniteDimensional ℝ (W1p V U ρ p ⧸ (pointEval p hρ z).ker) := Submodule.CoFG.ker _
  obtain ⟨n, d, hds, hd⟩ := Submodule.exists_fin_sup_span_range_eq_top
    (LinearMap.range_prod_sup_prod_bot_eq_iff.1 hs)
  exact ⟨n, d, hds, LinearMap.range_prod_sup_prod_bot_eq_iff.2 hd⟩

end Operator

/-! ### Dependence on the point -/

/-- **A local Hölder estimate.** For `2 < p < ∞` every point `z₀` of `U` has a ball about it on
which the continuous representatives of the elements `ξ` of `W^{1,p}_0(U, V)` are Hölder continuous
with exponent `1 - 2 / p` and constant `C ‖ξ‖`, where `C` does not depend on `ξ`. -/
theorem exists_forall_mem_ball_dist_continuousValue_le (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ∃ C : ℝ≥0, ∀ (ξ : W1p V U ρ p), ∀ z ∈ ball z₀ r, ∀ w ∈ ball z₀ r,
      dist (continuousValue p hρ ξ z) (continuousValue p hρ ξ w) ≤
        C * ‖ξ‖ * dist z w ^ (1 - 2 / p.toReal) := by
  lift p to ℝ≥0 using hpt
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hp' : (finrank ℝ (ℝ × ℝ) : ℝ≥0) < p := by rw [hn]; exact_mod_cast hp
  -- On a compact ball in `U` the weight is bounded above and below.
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hρ.isWeight.isOpen.mem_nhds hz₀)
  obtain ⟨a, b, ha, hab⟩ :=
    hρ.isWeight.exists_pos_forall_le_and_le (isCompact_closedBall z₀ R) hRU
  -- Morrey's inequality on the ball about the midpoint, with a constant depending only on `p`.
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ {ξ : ℝ × ℝ → V} {z w : ℝ × ℝ} {N : ℝ≥0}, ContDiff ℝ 1 ξ →
      eLpNorm (fderiv ℝ ξ) p (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖)) ≤ N →
        dist (ξ z) (ξ w) ≤ A * N * dist z w ^ (1 - finrank ℝ (ℝ × ℝ) / (p : ℝ)) :=
    ⟨_, fun hξ hN ↦ dist_le_of_contDiffOn_ball_midpoint_of_finrank_lt hξ.contDiffOn hp' hN⟩
  set D : ℝ≥0∞ := ENNReal.ofReal (2 * √b) * ENNReal.ofReal a⁻¹ ^ (1 / (p : ℝ≥0∞)).toReal
  have hD : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  refine ⟨R / 3, by positivity, A.toNNReal * D.toNNReal, fun ξ z hz w hw ↦ ?_⟩
  induction ξ using W1p_induction p hρ.isWeight with
  | hP =>
    refine isClosed_le ?_ (by fun_prop)
    exact (((BoundedContinuousFunction.evalCLM ℝ z).comp (continuousValue p hρ)).continuous).dist
      ((BoundedContinuousFunction.evalCLM ℝ w).comp (continuousValue p hρ)).continuous
  | h ξ =>
    have hξ : ContDiff ℝ 1 (ξ : ℝ × ℝ → V) :=
      (mem_testSection_iff.1 ξ.property).1.of_le one_le_two
    have hzw : ‖z - w‖ < 2 * (R / 3) := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right z w z₀, mem_ball.1 hz, mem_ball.1 hw]
    have hsub : ball (midpoint ℝ z w) ‖z - w‖ ⊆ closedBall z₀ R := fun y hy ↦ by
      have hm := (convex_ball z₀ (R / 3)).midpoint_mem hz hw
      rw [mem_closedBall]
      linarith [dist_triangle y (midpoint ℝ z w) z₀, mem_ball.1 hy, mem_ball.1 hm]
    have hj := (memLp_orthonormalJet hρ.isWeight ξ.property (p : ℝ≥0∞)).eLpNorm_ne_top
    have hN : eLpNorm (fderiv ℝ (ξ : ℝ × ℝ → V)) p
        (volume.restrict (ball (midpoint ℝ z w) ‖z - w‖)) ≤
          ((D * eLpNorm (orthonormalJet ρ (ξ : ℝ × ℝ → V)) p (areaMeasure U ρ)).toNNReal :
            ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hD hj), mul_assoc]
      exact eLpNorm_fderiv_volume_restrict_le_mul_eLpNorm_orthonormalJet hρ.isWeight hξ.contDiffOn
        measurableSet_ball (hsub.trans hRU) ha (fun y hy ↦ hab y (hsub hy)) ENNReal.coe_ne_top
    rw [coe_continuousValue_toW1p hρ hp ENNReal.coe_ne_top, norm_toW1p]
    refine (hA hξ hN).trans ?_
    rw [hn, ENNReal.toNNReal_mul]
    push_cast
    rw [ENNReal.coe_toReal, ← mul_assoc]
    gcongr
    exact Real.le_coe_toNNReal A

/-- **Evaluation at a point is norm-continuous in the point.** For `2 < p < ∞`, the evaluations
`ξ ↦ ξ z` of the continuous representatives of the elements of `W^{1,p}_0(U, V)`, as bounded linear
maps to `V`, depend continuously on `z ∈ U` in the operator norm. -/
theorem continuousOn_evalCLM_comp_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) :
    ContinuousOn (fun z : ℝ × ℝ ↦
      (BoundedContinuousFunction.evalCLM ℝ z : (ℝ × ℝ →ᵇ V) →L[ℝ] V).comp (continuousValue p hρ))
      U := fun z₀ hz₀ ↦ by
  obtain ⟨r, hr, C, hC⟩ := exists_forall_mem_ball_dist_continuousValue_le (V := V) hρ hp hpt hz₀
  have h2 : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
  have hα : 0 < 1 - 2 / p.toReal := sub_pos.2 ((div_lt_one (by linarith)).2 h2)
  refine (((HolderOnWith.of_dist_clm_apply_le (C := C) (α := (1 - 2 / p.toReal).toNNReal)
    fun z hz w hw ξ ↦ ?_).continuousOn (Real.toNNReal_pos.2 hα)).continuousAt
      (ball_mem_nhds z₀ hr)).continuousWithinAt
  simpa only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    Real.coe_toNNReal _ hα.le] using hC ξ z hz w hw

end TauCeti.ConformalSobolev
