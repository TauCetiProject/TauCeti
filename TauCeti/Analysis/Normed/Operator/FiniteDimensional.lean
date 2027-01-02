/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Bounded operators on a finite-dimensional space

Bounded operators out of a finite-dimensional space are determined by the images of a basis,
with operator norm controlled by the norms of those images. Hence such operators into `E` are
approximated in operator norm by operators factoring through any operator `g : F →L[𝕜] E` of
dense range. On a finite-dimensional domain over a locally compact field, such as `ℝ`, `ℂ` or a
`p`-adic field, strict pointwise norm bounds are equivalent to strict operator-norm bounds. Over
`ℝ` or `ℂ` the operator norm of a map out of a nontrivial finite-dimensional space is attained at
a unit vector.

## Main results

* `Finset.exists_norm_apply_le_of_mem_span`: a bound `M` at finitely many generators gives a
  uniform bound `‖T x‖ ≤ C * M * ‖x‖` on their span, without completeness of the field.
* `ContinuousLinearMap.denseRange_comp`: on operators out of a finite-dimensional space,
  postcomposition with an operator of dense range has dense range.
* `ContinuousLinearMap.tendsto_opNorm_zero_of_forall_tendsto_zero`: on a finite-dimensional
  domain, pointwise convergence to zero gives operator-norm convergence to zero.
* `ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional`: on a
  finite-dimensional domain, pointwise convergence is equivalent to convergence in the
  operator-norm topology, and `ContinuousLinearMap.tendsto_comp_of_tendsto_apply`: pointwise
  convergence becomes operator-norm convergence after composing with an operator of
  finite-dimensional range. The same equivalence holds for operators with values in a topological
  vector space isomorphic to a normed space
  (`ContinuousLinearEquiv.tendsto_pointwise_iff_tendsto_of_finiteDimensional`).
* `ContinuousLinearMap.IsInvertible.det_ne_zero`,
  `ContinuousLinearMap.isInvertible_iff_det_ne_zero`: an invertible endomorphism of a
  finite-dimensional space has nonzero determinant, and over a complete field the converse holds.
* `ContinuousLinearMap.IsInvertible.flip`: over a complete field, the flip of an invertible map from
  a normed space onto the dual of a finite-dimensional space is invertible.
* `ContinuousLinearMap.opNorm_eq_norm_apply_of_finrank_eq_one`: on a space of dimension one, the
  operator norm is the norm of the value at a unit vector.
* `ContinuousLinearMap.exists_norm_eq_one_and_norm_apply_eq_opNorm`: over `ℝ` or `ℂ`, the
  operator norm of a map out of a nontrivial finite-dimensional space is attained at a unit vector.
* `ContinuousLinearMap.opNorm_lt_iff`: a strict norm bound can be checked on
  every nonzero vector of a finite-dimensional domain over a locally compact field.
* `IsCompact.isCompact_setOfPred_mapsTo`: out of a finite-dimensional space over a complete field,
  the operators sending a neighbourhood of `0` into a compact set form a compact set.
* `IsCompact.exists_pos_forall_mul_norm_le`: a continuous compact family of injective operators
  on a finite-dimensional real space has a uniform positive lower norm bound.
* `LinearMap.norm_toContinuousLinearMap_pos`: a nonzero linear map out of a finite-dimensional
  space has positive operator norm.
* `LinearMap.norm_toContinuousLinearMap_linearIsometry_comp`,
  `LinearMap.norm_toContinuousLinearMap_comp_linearIsometryEquiv`: the operator norm of a linear
  map out of a finite-dimensional space is unchanged by a linear isometry on the left and an
  isometric isomorphism on the right.
* `LinearMap.rank_le_of_tendsto`: a finite rank bound passes to pointwise limits of linear maps, on
  a domain of any dimension.
-/

public section

/-- There is a constant `C > 0` such that if a `ContinuousLinearMap` satisfies `‖T x‖ ≤ M`
for every generator `x ∈ s`, then `‖T x‖ ≤ C * M * ‖x‖` for every `x` in the span of `s`.
No completeness of the field is needed. -/
theorem Finset.exists_norm_apply_le_of_mem_span {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (s : Finset E) :
    ∃ C > (0 : ℝ), ∀ {T : E →L[𝕜] F} {M : ℝ}, (∀ x ∈ s, ‖T x‖ ≤ M) →
      ∀ x ∈ Submodule.span 𝕜 (s : Set E), ‖T x‖ ≤ C * M * ‖x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun {_ _} _ x hx ↦ ?_⟩
    simp_all
  | @insert y s _ ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    let V := Submodule.span 𝕜 (s : Set E)
    by_cases hy : y ∈ closure (V : Set E)
    · refine ⟨C, hC, fun {T M} hT x hx ↦ ?_⟩
      have hcl : closure (V : Set E) ⊆ {z : E | ‖T z‖ ≤ C * M * ‖z‖} :=
        closure_minimal (fun _ hz ↦ hbound (T := T)
          (fun z hz ↦ hT z (Finset.mem_insert_of_mem hz)) _ hz)
          (isClosed_le (by fun_prop) (by fun_prop))
      have hspan : Submodule.span 𝕜 (↑(insert y s) : Set E) ≤ V.topologicalClosure := by
        rw [Finset.coe_insert]
        exact Submodule.span_le.mpr (Set.insert_subset hy fun _ hz ↦
          Submodule.le_topologicalClosure V (Submodule.subset_span hz))
      exact hcl (hspan hx)
    · let d := Metric.infDist y (V : Set E)
      have hd : 0 < d := (Metric.infDist_pos_iff_notMem_closure ⟨0, V.zero_mem⟩).1 hy
      refine ⟨d⁻¹ + C * (1 + d⁻¹ * ‖y‖), by positivity, fun {T M} hT x hx ↦ ?_⟩
      have hM : 0 ≤ M := (norm_nonneg _).trans (hT y (Finset.mem_insert_self _ _))
      rw [Finset.coe_insert, Submodule.mem_span_insert] at hx
      obtain ⟨a, z, hz, rfl⟩ := hx
      have ha : ‖a‖ ≤ d⁻¹ * ‖a • y + z‖ := by
        by_cases ha : a = 0
        · simp only [ha, norm_zero]; positivity
        have hdist : d ≤ ‖y + a⁻¹ • z‖ := by
          simpa only [dist_eq_norm, neg_smul, sub_neg_eq_add] using
            (Metric.infDist_le_dist_of_mem (x := y) (V.smul_mem (-a⁻¹) hz))
        have hnorm : ‖a‖ * ‖y + a⁻¹ • z‖ = ‖a • y + z‖ := by
          rw [← norm_smul, smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
        rw [← div_eq_inv_mul, le_div_iff₀ hd, ← hnorm]
        exact mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      have hz' : ‖z‖ ≤ (1 + d⁻¹ * ‖y‖) * ‖a • y + z‖ := calc
        ‖z‖ ≤ ‖a • y + z‖ + ‖a‖ * ‖y‖ := by
          simpa only [add_sub_cancel_left, norm_smul] using norm_sub_le (a • y + z) (a • y)
        _ ≤ ‖a • y + z‖ + (d⁻¹ * ‖a • y + z‖) * ‖y‖ := by gcongr
        _ = _ := by ring
      calc
        ‖T (a • y + z)‖ ≤ ‖a‖ * ‖T y‖ + ‖T z‖ := by
          simpa only [map_add, map_smul, norm_smul] using norm_add_le (a • T y) (T z)
        _ ≤ ‖a‖ * M + C * M * ‖z‖ := by
          gcongr
          · exact hT y (Finset.mem_insert_self _ _)
          · exact hbound (T := T) (fun w hw ↦ hT w (Finset.mem_insert_of_mem hw)) z hz
        _ ≤ (d⁻¹ * ‖a • y + z‖) * M + C * M * ((1 + d⁻¹ * ‖y‖) * ‖a • y + z‖) := by
          gcongr
        _ = _ := by ring

namespace ContinuousLinearMap

open Filter Topology in
/-- On a finite-dimensional domain, pointwise convergence to zero implies convergence to zero
in operator norm, for any filter and without completeness of the scalar field. -/
theorem tendsto_opNorm_zero_of_forall_tendsto_zero {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {F ι : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter ι} {T : ι → V →L[𝕜] F} (h : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖T i‖) l (𝓝 0) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝕜) (M := V)
  obtain ⟨C, hC, hbound⟩ := s.exists_norm_apply_le_of_mem_span (𝕜 := 𝕜) (F := F)
  have hsum : Tendsto (fun i ↦ C * ∑ x ∈ s, ‖T i x‖) l (𝓝 0) := by
    simpa using (tendsto_finsetSum s fun x _ ↦ (h x).norm).const_mul C
  have hle (i : ι) : ‖T i‖ ≤ C * ∑ x ∈ s, ‖T i x‖ := by
    have hnonneg : 0 ≤ ∑ x ∈ s, ‖T i x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine (T i).opNorm_le_bound (mul_nonneg hC.le hnonneg) fun x ↦
      hbound (T := T i) (fun y hy ↦ Finset.single_le_sum (fun z _ ↦ norm_nonneg (T i z)) hy)
        x (hs ▸ Submodule.mem_top)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hsum

open Filter Topology in
/-- For a finite-dimensional domain, pointwise convergence of `ContinuousLinearMap`s is
equivalent to convergence in the operator-norm topology. -/
theorem tendsto_pointwise_iff_tendsto_of_finiteDimensional {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter ι} {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F} :
    (∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (T₀ x))) ↔ Tendsto T l (𝓝 T₀) := by
  constructor
  · intro h
    have hzero (x : E) : Tendsto (fun i ↦ (T i - T₀) x) l (𝓝 0) := by
      simpa only [sub_apply, sub_self] using (h x).sub (tendsto_const_nhds (x := T₀ x))
    exact tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_opNorm_zero_of_forall_tendsto_zero hzero)
  · intro h x
    simpa only [Function.comp_def, apply_apply] using
      ((ContinuousLinearMap.apply 𝕜 F x).continuous.tendsto T₀).comp h

open Filter Topology in
/-- Pointwise convergence of operators becomes convergence in operator norm after composing on the
right with an operator of finite-dimensional range. -/
theorem tendsto_comp_of_tendsto_apply {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] {l : Filter ι} {T : ι → F →L[𝕜] G}
    {T₀ : F →L[𝕜] G} (h : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (T₀ x))) (A : E →L[𝕜] F)
    [FiniteDimensional 𝕜 (LinearMap.range (A : E →ₗ[𝕜] F))] :
    Tendsto (fun i ↦ T i ∘L A) l (𝓝 (T₀ ∘L A)) := by
  -- `A` factors through its finite-dimensional range, on which the convergence is uniform.
  have hA : A = (LinearMap.range (A : E →ₗ[𝕜] F)).subtypeL ∘L A.rangeRestrict :=
    (subtypeL_comp_codRestrict A _ _).symm
  have hT := (tendsto_pointwise_iff_tendsto_of_finiteDimensional
    (T := fun i ↦ T i ∘L (LinearMap.range (A : E →ₗ[𝕜] F)).subtypeL)
    (T₀ := T₀ ∘L (LinearMap.range (A : E →ₗ[𝕜] F)).subtypeL)).1 fun x ↦ by
      simpa only [comp_apply, Submodule.subtypeL_apply] using h x
  rw [hA]
  simpa only [Function.comp_def, flip_apply, compL_apply, comp_assoc] using
    (((compL 𝕜 E _ G).flip A.rangeRestrict).continuous.tendsto _).comp hT

/-- On a space of dimension one, the operator norm of a continuous linear map is the norm of its
value at any unit vector. -/
theorem opNorm_eq_norm_apply_of_finrank_eq_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hE : Module.finrank 𝕜 E = 1) (T : E →L[𝕜] F) {e : E} (he : ‖e‖ = 1) : ‖T‖ = ‖T e‖ := by
  have hspan := (finrank_eq_one_iff_of_ne_zero' e (by rintro rfl; simp at he)).1 hE
  refine T.opNorm_eq_of_bounds (norm_nonneg _) (fun v ↦ ?_) fun N _ hN ↦ by simpa [he] using hN e
  obtain ⟨c, rfl⟩ := hspan v
  rw [map_smul, norm_smul, norm_smul, he, mul_one, mul_comm]

/-- **The operator norm is attained in finite dimension.** A continuous linear map `T` out of a
nontrivial finite-dimensional normed space over `ℝ` or `ℂ` has a unit vector `x` with
`‖T x‖ = ‖T‖`: the unit sphere is compact and nonempty, and `x ↦ ‖T x‖` attains its supremum on
it. -/
theorem exists_norm_eq_one_and_norm_apply_eq_opNorm {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    ∃ x, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  have := FiniteDimensional.proper_rclike 𝕜 E
  have hsphere : ∀ y : E, y ≠ 0 → (‖y‖⁻¹ : 𝕜) • y ∈ Metric.sphere (0 : E) 1 := fun y hy ↦
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨_, hsphere v hv⟩
    (continuous_norm.comp T.continuous).continuousOn
  rw [mem_sphere_zero_iff_norm] at hx
  refine ⟨x, hx, le_antisymm (by simpa [hx] using T.le_opNorm x) ?_⟩
  refine T.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  -- The normalized vector `y / ‖y‖` lies on the sphere, where `x` maximizes `‖T ·‖`.
  have hle : ‖T ((‖y‖⁻¹ : 𝕜) • y)‖ ≤ ‖T x‖ := hmax (hsphere y hy)
  rwa [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_le_iff₀
    (norm_pos_iff.2 hy), mul_comm] at hle

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

omit [CompleteSpace 𝕜] in
/-- An invertible endomorphism of a finite-dimensional space has nonzero determinant. -/
theorem IsInvertible.det_ne_zero {A : V →L[𝕜] V} (hA : A.IsInvertible) :
    A.toLinearMap.det ≠ 0 := fun hz ↦
  (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hA.injective)

/-- In finite dimension over a complete field, a continuous linear endomorphism is invertible
exactly when its determinant is nonzero. -/
theorem isInvertible_iff_det_ne_zero {A : V →L[𝕜] V} : A.IsInvertible ↔ A.det ≠ 0 := by
  refine ⟨IsInvertible.det_ne_zero, fun h ↦ ?_⟩
  have := FiniteDimensional.completeSpace 𝕜 V
  exact isInvertible_iff_isUnit.2 <| isUnit_iff_isUnit_toLinearMap.2 <|
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)

/-- **The flip of an invertible pairing is invertible.** Let `V` be a finite-dimensional normed
space over a complete nontrivially normed field `𝕜`. If `B : W →L[𝕜] StrongDual 𝕜 V` is invertible,
then so is the transposed map `B.flip : V →L[𝕜] StrongDual 𝕜 W`. -/
theorem IsInvertible.flip {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {B : W →L[𝕜] StrongDual 𝕜 V} (hB : B.IsInvertible) : B.flip.IsInvertible := by
  obtain ⟨L, rfl⟩ := hB
  have : FiniteDimensional 𝕜 W := L.symm.toLinearEquiv.finiteDimensional
  have hdim : Module.finrank 𝕜 V = Module.finrank 𝕜 (StrongDual 𝕜 W) := by
    rw [dual_finrank_eq, L.toLinearEquiv.finrank_eq, dual_finrank_eq]
  -- The transpose of the algebraic pairing `W ≃ₗ[𝕜] Module.Dual 𝕜 V` is injective.
  have hflip := LinearMap.flip_injective_iff₂.2
    (L.toLinearEquiv.trans (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := V)).symm).surjective
  exact (isInvertible_iff_injective_of_finrank_eq hdim).2 fun x y hxy ↦
    hflip (LinearMap.ext fun w ↦ by simpa using DFunLike.congr_fun hxy w)

/-- On continuous linear maps out of a finite-dimensional space, postcomposition with a
continuous linear map of dense range has dense range: each `T : V →L[𝕜] E` is approximated in
operator norm by maps `g.comp U` with `U : V →L[𝕜] F`. -/
theorem denseRange_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {g : F →L[𝕜] E} (hg : DenseRange g) :
    DenseRange (g.comp : (V →L[𝕜] F) → V →L[𝕜] E) := by
  rw [Metric.denseRange_iff]
  intro T r hr
  -- Approximate the images of a basis of `V` by points of the range of `g`.
  let v := Module.finBasis 𝕜 V
  obtain ⟨C, hC, hv⟩ := v.exists_opNorm_le (F := E)
  have hrC : 0 < r / (2 * C) := by positivity
  choose y hy using fun i ↦ Metric.denseRange_iff.1 hg (T (v i)) _ hrC
  refine ⟨v.constrL y, ?_⟩
  rw [dist_eq_norm]
  calc ‖T - g.comp (v.constrL y)‖ ≤ C * (r / (2 * C)) :=
        hv hrC.le fun i ↦ by
          simpa [Module.Basis.constrL_basis, ← dist_eq_norm] using (hy i).le
    _ = r / 2 := by field_simp
    _ < r := half_lt_self hr

section StrictNorm

open Metric

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [NontriviallyNormedField 𝕜₂] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- On a finite-dimensional domain over a locally compact field, the operator norm is less than
`c > 0` exactly when `‖A x‖ < c * ‖x‖` for every nonzero vector `x`: the supremum defining the
operator norm is attained. The positivity of `c` is needed for the zero-dimensional domain. -/
theorem opNorm_lt_iff (A : E →SL[σ₁₂] F) {c : ℝ} (hc : 0 < c) :
    ‖A‖ < c ↔ ∀ x ≠ 0, ‖A x‖ < c * ‖x‖ := by
  refine ⟨fun h x hx ↦ (A.le_opNorm x).trans_lt ?_, fun h ↦ ?_⟩
  · exact mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hx)
  cases subsingleton_or_nontrivial E
  · simpa only [Subsingleton.elim A 0, norm_zero] using hc
  have := FiniteDimensional.proper 𝕜 E
  obtain ⟨k, hk⟩ := NormedField.exists_one_lt_norm 𝕜
  -- The ratio `‖A x‖ / ‖x‖` attains its maximum on the compact shell `S`, which contains a
  -- rescaling of every nonzero vector; by `opNorm_le_of_shell` this maximum bounds `‖A‖`.
  let S := closedBall (0 : E) 1 ∩ {x | 1 / ‖k‖ ≤ ‖x‖}
  have hmem {x : E} (h₁ : 1 / ‖k‖ ≤ ‖x‖) (h₂ : ‖x‖ < 1) : x ∈ S :=
    ⟨mem_closedBall_zero_iff.2 h₂.le, h₁⟩
  have hpos {x : E} (hx : x ∈ S) : 0 < ‖x‖ := (one_div_pos.2 (one_pos.trans hk)).trans_le hx.2
  have hS : IsCompact S :=
    (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  obtain ⟨d, -, hd₁, hd₂, -⟩ := rescale_to_shell hk one_pos hy
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn ⟨d • y, hmem hd₂ hd₁⟩
    (A.continuous.norm.continuousOn.div continuous_norm.continuousOn fun x hx ↦ (hpos hx).ne')
  calc ‖A‖ ≤ ‖A x‖ / ‖x‖ := A.opNorm_le_of_shell one_pos (by positivity) hk fun z hz₁ hz₂ ↦
        (div_le_iff₀ (hpos (hmem hz₁ hz₂))).1 (hmax (hmem hz₁ hz₂))
    _ < c := (div_lt_iff₀ (hpos hx)).2 (h x (norm_pos_iff.1 (hpos hx)))

end StrictNorm

end ContinuousLinearMap

namespace ContinuousLinearEquiv

open Filter Topology in
/-- For a finite-dimensional domain, pointwise convergence of continuous linear maps with values in
a topological vector space `W` isomorphic to a normed space is equivalent to their convergence in
`E →L[𝕜] W`. -/
theorem tendsto_pointwise_iff_tendsto_of_finiteDimensional {𝕜 E W F ι : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousConstSMul 𝕜 W] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (e : W ≃L[𝕜] F) {l : Filter ι} {T : ι → E →L[𝕜] W} {T₀ : E →L[𝕜] W} :
    (∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (T₀ x))) ↔ Tendsto T l (𝓝 T₀) := by
  -- Transport along `e` to operators with values in the normed space `F`.
  rw [((ContinuousLinearEquiv.refl 𝕜 E).arrowCongr e).toHomeomorph.isInducing.tendsto_nhds_iff,
    ← ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional]
  refine forall_congr' fun x ↦ ?_
  simp only [Function.comp_def, coe_toHomeomorph, arrowCongr_apply, refl_symm, refl_apply]
  exact e.toHomeomorph.isInducing.tendsto_nhds_iff

end ContinuousLinearEquiv

open Set Metric in
/-- A continuous family of injective linear maps out of a finite-dimensional real normed
space has a uniform positive lower norm bound on every compact parameter set. -/
theorem IsCompact.exists_pos_forall_mul_norm_le {X V E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set X} (hK : IsCompact K)
    {A : X → V →L[ℝ] E} (hA : ContinuousOn A K)
    (hi : ∀ x ∈ K, Function.Injective (A x)) :
    ∃ c > (0 : ℝ), ∀ x ∈ K, ∀ v, c * ‖v‖ ≤ ‖A x v‖ := by
  have hcont : ContinuousOn (fun p : X × V ↦ ‖A p.1 p.2‖)
      (K ×ˢ sphere (0 : V) 1) :=
    ((hA.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ K ×ˢ sphere (0 : V) 1) ↦ hp.1)).clm_apply
      continuous_snd.continuousOn).norm
  obtain ⟨c, hc, hbound⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).exists_forall_le'
    hcont (a := 0) fun p hp ↦ by
      have hp₂ : ‖p.2‖ = 1 := by simpa [mem_sphere] using hp.2
      apply norm_pos_iff.mpr
      intro hzero
      simp [(hi p.1 hp.1) (hzero.trans (map_zero _).symm)] at hp₂
  refine ⟨c, hc, fun x hx v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by simp [norm_smul, hv]
  have hb : c ≤ ‖A x v‖ / ‖v‖ := by
    simpa [norm_smul, div_eq_inv_mul] using hbound (x, ‖v‖⁻¹ • v) ⟨hx, hu⟩
  exact (le_div_iff₀ hp).mp hb

section MapsTo

open Filter Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Out of a finite-dimensional normed space over a complete field, the operators sending a
neighbourhood `s` of `0` into a compact set `K` form a compact set. -/
theorem IsCompact.isCompact_setOfPred_mapsTo {K : Set F} (hK : IsCompact K) {s : Set E}
    (hs : s ∈ 𝓝 (0 : E)) : IsCompact {T : E →L[𝕜] F | MapsTo T s K} := by
  -- An operator is determined by its values on a basis contained in `s`, and these values lie
  -- in `K`.
  let v := Module.finBasis 𝕜 E
  -- Some nonzero multiple `a • v` of a basis lies in `s`.
  have hev : ∀ᶠ a in 𝓝[≠] (0 : 𝕜), ∀ i, a • v i ∈ s := eventually_all.2 fun i ↦
    nhdsWithin_le_nhds <| (continuous_id.smul continuous_const).tendsto' 0 (0 : E)
      (zero_smul 𝕜 _) hs
  obtain ⟨a, hav, ha : a ≠ 0⟩ := (hev.and self_mem_nhdsWithin).exists
  -- Operators out of `E` are identified with their values on the basis `w = a • v` inside `s`.
  let w := v.map (LinearEquiv.smulOfNeZero 𝕜 E a ha)
  let e : (E →L[𝕜] F) ≃L[𝕜] (Fin _ → F) :=
    (w.equivFunL.arrowCongr (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing _)
  refine (e.toHomeomorph.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ hK)).of_isClosed_subset
    (hK.isClosed.setOfPred_mapsTo fun x _ ↦ continuous_eval_const x) fun T hT ↦ ?_
  simp only [mem_preimage, mem_univ_pi]
  intro i
  -- `piRing` evaluates at `Pi.single i 1`, the coordinate vector of `w i`; the inverse of
  -- `equivFunL` is that of `equivFun` by definition.
  have hwi : w.equivFunL.symm (Pi.single i 1) = w i := Basis.equivFun_symm_single w i
  have hw : w i = a • v i := by simp [w]
  change T (w.equivFunL.symm (Pi.single i 1)) ∈ K
  exact hwi ▸ hw ▸ hT (hav i)

end MapsTo

namespace LinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A nonzero linear map out of a finite-dimensional space has positive operator norm. -/
theorem norm_toContinuousLinearMap_pos {A : E →ₗ[𝕜] F} (hA : A ≠ 0) :
    0 < ‖toContinuousLinearMap A‖ := by
  rw [norm_pos_iff]
  exact (map_ne_zero_iff _ toContinuousLinearMap.injective).mpr hA

/-- Composing a linear map out of a finite-dimensional space on the left with a linear isometry
leaves its operator norm unchanged. -/
theorem norm_toContinuousLinearMap_linearIsometry_comp (W : F →ₗᵢ[𝕜] G) (A : E →ₗ[𝕜] F) :
    ‖toContinuousLinearMap (W.toLinearMap ∘ₗ A)‖ = ‖toContinuousLinearMap A‖ := by
  have h : toContinuousLinearMap (W.toLinearMap ∘ₗ A) =
      W.toContinuousLinearMap.comp (toContinuousLinearMap A) := by
    ext; simp
  rw [h, W.norm_toContinuousLinearMap_comp]

/-- Composing a linear map out of a finite-dimensional space on the right with an isometric
isomorphism leaves its operator norm unchanged. -/
theorem norm_toContinuousLinearMap_comp_linearIsometryEquiv [FiniteDimensional 𝕜 G]
    (A : E →ₗ[𝕜] F) (U : G ≃ₗᵢ[𝕜] E) :
    ‖toContinuousLinearMap (A ∘ₗ (U : G →ₗ[𝕜] E))‖ = ‖toContinuousLinearMap A‖ := by
  have h : toContinuousLinearMap (A ∘ₗ (U : G →ₗ[𝕜] E)) =
      (toContinuousLinearMap A).comp (U : G →L[𝕜] E) := by
    ext; simp
  rw [h, (toContinuousLinearMap A).opNorm_comp_linearIsometryEquiv]

open Filter Topology in
/-- An eventual finite rank bound passes to the pointwise limit of linear maps, since
any independent family of `n + 1` images would stay independent along the filter. -/
theorem rank_le_of_tendsto {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter ι} [l.NeBot] {A : ι → E →ₗ[𝕜] F} (R : E →ₗ[𝕜] F) {n : ℕ}
    (h : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (R x))) (hr : ∀ᶠ i in l, (A i).rank ≤ n) :
    R.rank ≤ n := by
  by_contra! hlt
  have hh : ((n + 1 : ℕ) : Cardinal) ≤ R.rank := by
    rw [Nat.cast_succ, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  obtain ⟨s, hs, hi⟩ := LinearMap.le_rank_iff_exists_linearIndependent_finset.mp hh
  have ht : Tendsto (fun i (x : (s : Set E)) ↦ A i x) l (𝓝 fun x ↦ R x) :=
    tendsto_pi_nhds.mpr fun x ↦ h x
  obtain ⟨i, hli, hi⟩ := ((ht.eventually hi.eventually).and hr).exists
  have hle : ((n + 1 : ℕ) : Cardinal) ≤ n :=
    (LinearMap.le_rank_iff_exists_linearIndependent_finset.mpr ⟨s, hs, hli⟩).trans hi
  exact absurd (Nat.cast_le.mp hle) (by omega)

end LinearMap
