/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Tactic.NoncommRing

/-!
# Compact operators on quotients and bounded sequences

This file records sequential consequences of compactness for bounded sequences in seminormed
spaces. These give the subsequence and separation arguments used in Riesz theory for compact
perturbations of the identity. It also shows that the compact operators form a two-sided ideal of
the algebra of bounded operators, that a compact operator descends to a compact operator on the
quotient by a submodule of its kernel, and characterizes compact operators into complete spaces by
total boundedness of the image of a closed ball; in particular the range of a compact operator is
separable, and so is a target space in which that range is dense.

The ideal property also controls perturbations that are compact only relative to an operator `T`:
if `K T` is compact, then replacing `F` by `F + K` keeps `(F² - 1) T` compact, provided `[F, T]`
is compact, and keeps `[F, T]` compact when `T K` is compact as well. These are the rules behind
the compact perturbations of Fredholm modules.

## Main declarations

* `TauCeti.mem_compactOperator`: membership in Mathlib's submodule `compactOperator` of compact
  continuous linear maps is `IsCompactOperator`.
* `IsCompactOperator.mul_left`, `IsCompactOperator.mul_right`: products of a compact operator
  with a bounded operator, on either side, are compact.
* `ContinuousLinearMap.isCompactOperator_sub_comm`: `f - g` is compact exactly when `g - f` is.
* `ContinuousLinearMap.isCompactOperator_add_commutator`,
  `ContinuousLinearMap.isCompactOperator_add_mul_self_sub_one_mul`: the conditions `[F, T]` and
  `(F² - 1) T` compact survive perturbing `F` by an operator `K` compact relative to `T`.
* `IsCompactOperator.exists_subseq_tendsto`: a compact operator sends a bounded sequence
  to a sequence with a convergent subsequence.
* `IsCompactOperator.exists_dist_lt_of_norm_le`: a compact operator cannot keep the
  images of a bounded sequence pairwise separated.
* `IsCompactOperator.liftQL`: the operator induced by a compact operator on a quotient by a
  submodule of its kernel is compact.
* `IsCompactOperator.totallyBounded_image_closedBall`: a compact operator maps closed balls to
  totally bounded sets.
* `IsCompactOperator.isSeparable_range`: the range of a compact operator is separable.
* `IsCompactOperator.separableSpace_of_denseRange`: the target of a compact operator of dense range
  is separable.
* `ContinuousLinearMap.norm_mkQL_span_comp_le_of_isCover`: quotienting the target by the span of
  the centres of an `ε`-cover of the image of the unit ball leaves an operator of norm at most
  `‖c‖ ε`, for any scalar `c` with `1 < ‖c‖`.
* `ContinuousLinearMap.exists_finiteDimensional_quotient_norm_le`: a compact operator becomes
  arbitrarily small after quotienting its target by a finite-dimensional subspace.
* `IsCompactOperator.finiteDimensional_of_norm_le_mul_norm`: a compact additive map bounded below
  has finite-dimensional domain over a complete nontrivially normed field.
* `isCompactOperator_iff_totallyBounded_image_closedBall`: a linear map into a complete space is
  compact exactly when it maps a closed ball of positive radius to a totally bounded set.
* `isCompactOperator_of_denseRange_of_forall_exists_dist_le`: an operator into a complete space
  is compact when, for every `ε > 0`, its values on the points of norm less than `1` of a dense
  family lie within `ε` of a totally bounded set.

## References

* R. Kress, *Linear Integral Equations*, Theorem 2.26.
-/

public section

namespace TauCeti

section CompactOperator

variable {R₁ R₂ : Type*} [Semiring R₁] [CommSemiring R₂] {σ₁₂ : R₁ →+* R₂} {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R₁ M₁] [TopologicalSpace M₂] [AddCommGroup M₂]
  [Module R₂ M₂] [ContinuousConstSMul R₂ M₂] [IsTopologicalAddGroup M₂]

/-- Membership in Mathlib's submodule `compactOperator σ₁₂ M₁ M₂` is compactness of the operator. -/
@[simp]
theorem mem_compactOperator {f : M₁ →SL[σ₁₂] M₂} :
    f ∈ compactOperator σ₁₂ M₁ M₂ ↔ IsCompactOperator f :=
  Iff.rfl

end CompactOperator

end TauCeti

namespace IsCompactOperator

open Filter
open scoped Topology

section Mul

variable {R : Type*} [Semiring R] {M : Type*} [TopologicalSpace M] [AddCommMonoid M] [Module R M]

/-- A bounded operator times a compact operator is compact. -/
theorem mul_left {T : M →L[R] M} (hT : IsCompactOperator T) (S : M →L[R] M) :
    IsCompactOperator (S * T) :=
  hT.clm_comp S

/-- A compact operator times a bounded operator is compact. -/
theorem mul_right {T : M →L[R] M} (hT : IsCompactOperator T) (S : M →L[R] M) :
    IsCompactOperator (T * S) :=
  hT.comp_clm S

end Mul

variable {𝕜₁ 𝕜₂ X Y : Type*} [NontriviallyNormedField 𝕜₁] [SeminormedRing 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [SeminormedAddCommGroup X] [NormedSpace 𝕜₁ X] [AddCommMonoid Y]
  [Module 𝕜₂ Y] {K : X →ₛₗ[σ₁₂] Y}
variable {R : ℝ} {u : ℕ → X}

/-- A compact operator sends a bounded sequence to a sequence with a convergent subsequence. -/
theorem exists_subseq_tendsto [TopologicalSpace Y] [ContinuousConstSMul 𝕜₂ Y]
    [FirstCountableTopology Y] (hK : IsCompactOperator K) (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (y : Y) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun k => K (u (ψ k))) atTop (𝓝 y) := by
  obtain ⟨S, hS, hSsub⟩ := hK.image_closedBall_subset_compact R
  obtain ⟨y, -, ψ, hψ, hψy⟩ :=
    hS.tendsto_subseq fun n => hSsub ⟨u n, by simpa using hu n, rfl⟩
  exact ⟨y, ψ, hψ, hψy⟩

/-- A compact operator cannot keep the images of a bounded sequence pairwise separated: some
two indices `m < n` always have images within any prescribed positive distance. -/
theorem exists_dist_lt_of_norm_le [PseudoMetricSpace Y] [ContinuousConstSMul 𝕜₂ Y]
    (hK : IsCompactOperator K) (hu : ∀ n, ‖u n‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ m n, m < n ∧ dist (K (u m)) (K (u n)) < ε := by
  obtain ⟨y, ψ, hψ, hψy⟩ := hK.exists_subseq_tendsto hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hψy.cauchySeq ε hε
  exact ⟨ψ N, ψ (N + 1), hψ N.lt_succ_self, dist_comm (K (u (ψ N))) _ ▸ hN _ N.le_succ⟩

section Quotient

variable {R₁ R₂ M N : Type*} [Ring R₁] [Ring R₂] {σ : R₁ →+* R₂} [AddCommGroup M] [Module R₁ M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [AddCommGroup N] [Module R₂ N]
  [TopologicalSpace N]

/-- A compact operator descends to a compact operator on the quotient by a submodule of its
kernel. -/
theorem liftQL {S : Submodule R₁ M} {f : M →SL[σ] N} (hf : IsCompactOperator f)
    (h : S ≤ f.ker) : IsCompactOperator (S.liftQL f h) := by
  -- The quotient map is open, so it carries a neighbourhood of `0` that `f` maps into a compact
  -- set `C` to a neighbourhood of `0` that the induced map sends into `C`.
  obtain ⟨C, hC, hfC⟩ := hf
  refine ⟨C, hC, Filter.mem_of_superset (x := S.mkQ '' (f ⁻¹' C)) ?_ ?_⟩
  · simpa using S.isOpenMap_mkQ.image_mem_nhds hfC
  · rintro _ ⟨m, hm, rfl⟩
    simpa using hm

end Quotient

end IsCompactOperator

namespace ContinuousLinearMap

section Sub

variable {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] {σ₁₂ : R₁ →+* R₂} {M₁ M₂ : Type*}
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R₁ M₁] [TopologicalSpace M₂]
  [AddCommGroup M₂] [IsTopologicalAddGroup M₂] [Module R₂ M₂]

/-- Whether a difference of continuous linear maps is compact does not depend on the order of
subtraction. -/
theorem isCompactOperator_sub_comm {f g : M₁ →SL[σ₁₂] M₂} :
    IsCompactOperator (f - g) ↔ IsCompactOperator (g - f) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · rw [← neg_sub, FunLike.coe_neg]
    exact h.neg

end Sub

section Perturbation

variable {R : Type*} [Ring R] {M : Type*} [TopologicalSpace M] [AddCommGroup M]
  [IsTopologicalAddGroup M] [Module R M]

/-- If `[F, T]` is compact and so are `K T` and `T K`, then `[F + K, T]` is compact. -/
theorem isCompactOperator_add_commutator {F K T : M →L[R] M}
    (hc : IsCompactOperator ⇑(F * T - T * F)) (hK : IsCompactOperator ⇑(K * T))
    (hK' : IsCompactOperator ⇑(T * K)) : IsCompactOperator ⇑((F + K) * T - T * (F + K)) := by
  have e : (F + K) * T - T * (F + K) = (F * T - T * F) + K * T - T * K := by
    noncomm_ring
  rw [e, FunLike.coe_sub, FunLike.coe_add]
  exact (hc.add hK).sub hK'

/-- If `[F, T]`, `(F² - 1) T` and `K T` are compact, then `((F + K)² - 1) T` is compact. -/
theorem isCompactOperator_add_mul_self_sub_one_mul {F K T : M →L[R] M}
    (hc : IsCompactOperator ⇑(F * T - T * F)) (hs : IsCompactOperator ⇑((F * F - 1) * T))
    (hK : IsCompactOperator ⇑(K * T)) : IsCompactOperator ⇑(((F + K) * (F + K) - 1) * T) := by
  have e : ((F + K) * (F + K) - 1) * T = (F * F - 1) * T + F * (K * T) + (K * T) * F +
      K * (F * T - T * F) + K * (K * T) := by
    noncomm_ring
  simp only [e, FunLike.coe_add]
  exact ((((hs.add (hK.mul_left F)).add (hK.mul_right F)).add (hc.mul_left K)).add
    (hK.mul_left K))

end Perturbation

end ContinuousLinearMap

section TotallyBounded

variable {𝕜₁ 𝕜₂ M₁ M₂ : Type*} [NontriviallyNormedField 𝕜₁] [SeminormedRing 𝕜₂]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} [SeminormedAddCommGroup M₁] [NormedSpace 𝕜₁ M₁]
  [UniformSpace M₂] [AddCommMonoid M₂] [Module 𝕜₂ M₂] [ContinuousConstSMul 𝕜₂ M₂]
  {f : M₁ →ₛₗ[σ₁₂] M₂}

/-- A compact operator maps every closed ball to a totally bounded set. -/
theorem IsCompactOperator.totallyBounded_image_closedBall (hf : IsCompactOperator f) (r : ℝ) :
    TotallyBounded (f '' Metric.closedBall 0 r) := by
  obtain ⟨K, hK, hfK⟩ := hf.image_closedBall_subset_compact r
  exact hK.totallyBounded.subset hfK

/-- A linear map into a complete space is a compact operator exactly when it maps a closed ball of
positive radius to a totally bounded set. -/
theorem isCompactOperator_iff_totallyBounded_image_closedBall [CompleteSpace M₂]
    (f : M₁ →ₛₗ[σ₁₂] M₂) {r : ℝ} (hr : 0 < r) :
    IsCompactOperator f ↔ TotallyBounded (f '' Metric.closedBall 0 r) :=
  ⟨fun hf ↦ hf.totallyBounded_image_closedBall r, fun hf ↦
    (isCompactOperator_iff_image_closedBall_subset_compact f hr).mpr
      ⟨_, hf.closure.isCompact_of_isClosed isClosed_closure, subset_closure⟩⟩

/-- The range of a compact operator into a space with countably generated uniformity is separable:
it is the union of the images of the closed balls of integer radii, which are totally bounded. -/
theorem IsCompactOperator.isSeparable_range [(uniformity M₂).IsCountablyGenerated]
    (hf : IsCompactOperator f) : TopologicalSpace.IsSeparable (Set.range f) := by
  rw [← Set.image_univ, ← Metric.iUnion_closedBall_nat 0, Set.image_iUnion]
  exact .iUnion fun n ↦ (hf.totallyBounded_image_closedBall n).isSeparable

/-- The target space of a compact operator of dense range is separable, when its uniformity is
countably generated. -/
theorem IsCompactOperator.separableSpace_of_denseRange [(uniformity M₂).IsCountablyGenerated]
    (hf : IsCompactOperator f) (hd : DenseRange f) : TopologicalSpace.SeparableSpace M₂ := by
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hd.closure_range]
  exact hf.isSeparable_range.closure

end TotallyBounded

/-- A compact additive map on a normed additive group with continuous scalar multiplication over
a complete nontrivially normed field has finite-dimensional domain if it is bounded below by
`‖x‖ ≤ C * ‖K x‖` (Kress, Theorem 2.26). -/
theorem IsCompactOperator.finiteDimensional_of_norm_le_mul_norm
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E] [SeminormedAddCommGroup F]
    [FunLike G E F] [AddMonoidHomClass G E F] {K : G} {C : ℝ}
    (hK : IsCompactOperator (K : E → F)) (hbound : ∀ x : E, ‖x‖ ≤ C * ‖K x‖) :
    FiniteDimensional 𝕜 E := by
  have ha : AntilipschitzWith (Real.toNNReal C) (K : E → F) :=
    AddMonoidHomClass.antilipschitz_of_bound K fun x ↦ (hbound x).trans <|
      mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)
  let e : E ≃ Set.range (K : E → F) := Equiv.ofInjective _ ha.injective
  have he : LipschitzWith (Real.toNNReal C) e.symm :=
    (ha.codRestrict fun x ↦ Set.mem_range_self x).to_rightInverse e.apply_symm_apply
  obtain ⟨s, hs, hnhds⟩ := hK
  have htb : TotallyBounded ((Subtype.val : Set.range (K : E → F) → F) ⁻¹' s) :=
    totallyBounded_preimage isUniformEmbedding_subtypeVal.isUniformInducing hs.totallyBounded
  apply FiniteDimensional.of_totallyBounded_nhds_zero 𝕜 hnhds
  refine (htb.image he.uniformContinuous).subset ?_
  intro x hx
  have hxe : e x ∈ (Subtype.val : Set.range (K : E → F) → F) ⁻¹' s := by
    simpa only [Set.mem_preimage, e, Equiv.ofInjective_apply] using hx
  exact ⟨e x, hxe, e.symm_apply_apply x⟩

namespace ContinuousLinearMap

open Metric Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

open scoped NNReal in
/-- If `N` is an `ε`-cover of the image of the closed unit ball under `T`, then quotienting the
target by the span of `N` leaves an operator of norm at most `‖c‖ ε`, for every scalar `c` with
`1 < ‖c‖`. -/
theorem norm_mkQL_span_comp_le_of_isCover (T : E →L[𝕜] F) {ε : ℝ≥0} {N : Set F}
    (hN : IsCover ε ((T : E → F) '' closedBall 0 1) N) {c : 𝕜} (hc : 1 < ‖c‖) :
    ‖(Submodule.span 𝕜 N).mkQL ∘L T‖ ≤ ‖c‖ * ε := by
  -- Compare norms on the shell `1 / ‖c‖ ≤ ‖x‖ < 1`.
  refine opNorm_le_of_shell one_pos (by positivity) hc fun x hx₁ hx₂ ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 <| hN.subset_iUnion_closedBall <|
    mem_image_of_mem T (mem_closedBall_zero_iff.2 hx₂.le)
  have hqy : (Submodule.span 𝕜 N).mkQL y = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hy)
  calc ‖((Submodule.span 𝕜 N).mkQL ∘L T) x‖ = ‖(Submodule.span 𝕜 N).mkQL (T x - y)‖ := by
        rw [map_sub, hqy, sub_zero, comp_apply]
    _ ≤ ‖T x - y‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ ε := by rw [← dist_eq_norm]; exact mem_closedBall.1 hxy
    _ = ‖c‖ * ε * (1 / ‖c‖) := by field_simp
    _ ≤ ‖c‖ * ε * ‖x‖ := by gcongr

/-- A compact operator becomes arbitrarily small after quotienting its target by a
finite-dimensional subspace. No finite-rank approximation hypothesis is required. -/
theorem exists_finiteDimensional_quotient_norm_le (K : E →L[𝕜] F)
    (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule 𝕜 F, FiniteDimensional 𝕜 W ∧ ‖W.mkQL.comp K‖ ≤ ε := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc₀ : 0 < ‖c‖ := one_pos.trans hc
  -- Cover the image of the unit ball by finitely many balls of radius `ε / ‖c‖`; their centres
  -- span `W`.
  obtain ⟨N, -, hNfin, hN⟩ := exists_finite_isCover_of_totallyBounded
    (Real.toNNReal_pos.2 (div_pos hε hc₀)).ne'
    (hK.totallyBounded_image_closedBall (f := K.toLinearMap) 1)
  refine ⟨Submodule.span 𝕜 N, FiniteDimensional.span_of_finite 𝕜 hNfin, ?_⟩
  refine (K.norm_mkQL_span_comp_le_of_isCover hN hc).trans_eq ?_
  rw [Real.coe_toNNReal _ (div_pos hε hc₀).le]
  field_simp

end ContinuousLinearMap

section DenseApproximation

open Metric Set

variable {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Compactness from approximation on a dense family.** Let `j` have dense range in `E`. If, for
every `ε > 0`, the values `T (j a)` at the points `j a` of norm less than `1` all lie within `ε` of
one totally bounded set, then `T` is a compact operator. This is the shape of Rellich-type
arguments: classical functions are dense, and their values are approximated, up to an error
controlled by the norm, by a family that is totally bounded by an Arzelà–Ascoli or
Fréchet–Kolmogorov criterion. -/
theorem isCompactOperator_of_denseRange_of_forall_exists_dist_le (T : E →L[𝕜] F) {j : α → E}
    (hj : DenseRange j)
    (h : ∀ ε > 0, ∃ t : Set F, TotallyBounded t ∧ ∀ a, ‖j a‖ < 1 → ∃ y ∈ t, dist (T (j a)) y ≤ ε) :
    IsCompactOperator T := by
  -- The values at the points `j a` of norm less than `1` are totally bounded.
  have hS : TotallyBounded ((fun a ↦ T (j a)) '' {a | ‖j a‖ < 1}) := by
    refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
    obtain ⟨t, ht, happrox⟩ := h (ε / 2) (by positivity)
    obtain ⟨c, hc, hcover⟩ := Metric.totallyBounded_iff.1 ht (ε / 2) (by positivity)
    refine ⟨c, hc, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hdist⟩ := happrox a ha
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcover hy)
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    rw [mem_ball] at hyz ⊢
    linarith [dist_triangle (T (j a)) y z]
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
    ⟨ball 0 1, ball_mem_nhds 0 one_pos, _, hS.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  -- A point of the open unit ball is a limit of points `j a` of norm less than `1`.
  have hxc : x ∈ closure (j '' {a | ‖j a‖ < 1}) := by
    refine closure_mono ?_ (isOpen_ball.inter_closure ⟨hx, hj x⟩)
    rintro _ ⟨hb, a, rfl⟩
    exact ⟨a, by simpa using hb, rfl⟩
  have himage := image_closure_subset_closure_image T.continuous ⟨x, hxc, rfl⟩
  rwa [image_image] at himage

end DenseApproximation

end
