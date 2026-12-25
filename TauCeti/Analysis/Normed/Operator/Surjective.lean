/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Stability of surjectivity under small perturbations

An additive endomorphism of a complete normed group that is uniformly closer than `1` to the
identity is surjective, by the contraction mapping principle; the next two results reduce to it.

Surjectivity onto a finite-dimensional space is stable under small perturbations in the operator
norm: the surjective maps form an open subset of the space of continuous linear maps. The source
is an arbitrary seminormed space over a complete nontrivially normed field. Between Banach spaces
the surjective maps form an open subset as well, since a surjection has a bounded nonlinear right
inverse by the open mapping theorem.

Surjectivity onto a complete normed group is stable under perturbations that are small relative
to the map itself. If `Q` is a surjective linear map from a module `D` over any semiring into a
complete normed group and `‖K z‖ ≤ θ * ‖Q z‖` for every `z` with `θ < 1`, then `Q + K` is
surjective: `K` factors as `S ∘ Q` with `S` additive and `‖S y‖ ≤ θ * ‖y‖`, and
`Q + K = (id + S) ∘ Q` with `id + S` within `θ` of the identity. No topology on `D` is needed,
which is what makes the statement usable for operators defined on the domain of an unbounded
operator.

Mathlib records the companion fact that a surjective continuous linear map between Banach spaces
is an open map, in `ContinuousLinearMap.isOpenMap`; the openness proved here is openness of the
locus of such maps inside `E →L[𝕜] F`, not of any one of them.

## Main results

* `TauCeti.surjective_of_norm_sub_apply_le`: an additive endomorphism of a complete normed
  group (for instance a linear map over any ring) uniformly closer than `1` to the identity is
  surjective.
* `TauCeti.isOpen_setOf_surjective`: surjectivity onto a finite-dimensional space is an open
  condition on continuous linear maps.
* `TauCeti.isOpen_setOf_surjective_of_completeSpace`: surjectivity between Banach spaces is an
  open condition on continuous linear maps.
* `LinearMap.surjective_add_of_norm_le`: a surjective linear map into a complete normed group
  stays surjective under a perturbation bounded by `θ < 1` times the map.
* `ContinuousLinearMap.surjective_of_comp_eq_id`: a continuous linear map with a continuous linear
  right inverse is onto.
* `ContinuousLinearMap.surjective_of_norm_sub_lt_inv_rightInverse`: a perturbation smaller than
  the reciprocal bound of a given bounded nonlinear right inverse stays surjective.
* `ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_injective`: if `A` has a bounded
  linear right inverse `Q`, the projection `ξ ↦ ξ - Q (A ξ)` onto the kernel of `A` is injective
  on the kernel of every `A'` with `‖Q‖ ‖A' - A‖ < 1`.
* `ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective`: if moreover `A'` has a
  bounded linear right inverse `Q'` with `‖Q'‖ ‖A' - A‖ < 1` and the kernel of `A'` is
  finite-dimensional, this projection is a linear isomorphism between the two kernels.
* `ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_lt` and its special case
  `ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half`: an approximate bounded
  linear right inverse, with `‖T ∘ Q₀ - id‖ < 1`, corrects to an exact one.
* `ContinuousLinearMap.exists_rightInverse_of_norm_sub_mul_le_half`: a perturbation `T` of an
  operator `T₀` with a right inverse `Q₀`, with `‖T - T₀‖ ‖Q₀‖ ≤ 1 / 2`, has a right inverse of
  norm at most `2 ‖Q₀‖`; in particular
  (`ContinuousLinearMap.exists_rightInverse_norm_le_of_norm_sub_le`), if `‖Q₀‖ ≤ 4 K` and
  `‖T - T₀‖ ≤ 1 / (8 (K + 1))`, it has one of norm at most `8 K`.
* `ContinuousLinearMap.eventually_exists_rightInverse_norm_le` and
  `ContinuousLinearMap.exists_eventually_nhdsSet_rightInverse_norm_le`: along a continuous family
  of operators, right inverses persist near a point with twice the norm, and over a compact set of
  parameters they can be chosen with norms bounded by one constant.
* `ContinuousLinearMap.exists_tendsto_mem_ker_of_comp_eq_id` and
  `ContinuousLinearMap.exists_tendsto_mem_ker_of_surjective`: near an operator with a bounded
  linear right inverse, for instance a surjection onto a finite-dimensional space, every vector of
  its kernel is a limit of vectors of the kernels of nearby operators.
* `ContinuousLinearMap.exists_basis_tendsto_mem_ker_of_surjective`: near a surjection onto a
  finite-dimensional space with a one-dimensional kernel, a basis vector of that kernel and its
  negative are limits of nonzero vectors of the kernels of nearby operators.
* `ContinuousLinearMap.surjective_coprod_toSpanSingleton_iff`: a continuous linear map extended
  by the line through a vector is surjective exactly when its range and the vector span the
  target.
* `ContinuousLinearMap.range_comp_sub_smulRight_sup_span_eq_top`: for a surjective `L`, the range
  of `L ∘ (1 - ℓ.smulRight u)` (the restriction of `L` to `ker ℓ` when `ℓ u = 1`) together with
  `L u` spans the target.
-/

public section

open Function

namespace TauCeti

section ContractingPerturbation

variable {M F : Type*} [NormedAddCommGroup M] [CompleteSpace M] [FunLike F M M]
  [AddMonoidHomClass F M M]

/-- On a complete normed group, an additive endomorphism `v` with `‖x - v x‖ ≤ c * ‖x‖` for some
`c < 1` is surjective: `v s = y` for the fixed point `s` of the contraction `x ↦ x - v x + y`.
This applies in particular to linear and continuous linear endomorphisms over any ring. -/
theorem surjective_of_norm_sub_apply_le {v : F} {c : ℝ} (hc : c < 1)
    (h : ∀ x, ‖x - v x‖ ≤ c * ‖x‖) : Surjective v := by
  intro y
  have hf : ContractingWith (Real.toNNReal c) (fun x ↦ x - v x + y) :=
    ⟨Real.toNNReal_lt_one.mpr hc, LipschitzWith.of_dist_le' fun x z ↦ by
      simpa [dist_eq_norm, map_sub, sub_sub_sub_comm] using h (x - z)⟩
  have hs : _ - _ + y = _ := hf.fixedPoint_isFixedPt
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj] at hs
  exact ⟨_, hs.symm⟩

end ContractingPerturbation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Surjectivity onto a finite-dimensional space is an open condition on continuous linear
maps. -/
theorem isOpen_setOf_surjective : IsOpen {A : E →L[𝕜] F | Surjective A} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  rw [Metric.isOpen_iff]
  rintro A (hA : Surjective A)
  obtain ⟨R, hAR⟩ := A.exists_rightInverse_of_surjective (A.range_eq_top_of_surjective hA)
  have hAR (y : F) : A (R y) = y := by simpa using DFunLike.congr_fun hAR y
  refine ⟨(‖R‖ + 1)⁻¹, by positivity, fun B hB ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hB
  have hlt : ‖B - A‖ * ‖R‖ < 1 := calc
    ‖B - A‖ * ‖R‖ ≤ ‖B - A‖ * (‖R‖ + 1) := by gcongr; linarith
    _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := by gcongr
    _ = 1 := inv_mul_cancel₀ (by positivity)
  -- Since `A ∘ R = id`, the endomorphism `B ∘ R` of `F` is within `‖B - A‖ * ‖R‖ < 1` of the
  -- identity, hence onto.
  have hBR : Surjective (B.comp R) := surjective_of_norm_sub_apply_le hlt fun y ↦ calc
    ‖y - B.comp R y‖ = ‖(B - A) (R y)‖ := by
      rw [norm_sub_rev, ContinuousLinearMap.comp_apply, sub_apply, hAR]
    _ ≤ ‖B - A‖ * (‖R‖ * ‖y‖) := (B - A).le_opNorm_of_le (R.le_opNorm y)
    _ = ‖B - A‖ * ‖R‖ * ‖y‖ := (mul_assoc _ _ _).symm
  rw [ContinuousLinearMap.coe_comp] at hBR
  exact hBR.of_comp

end TauCeti

namespace LinearMap

variable {R D Y : Type*} [Semiring R] [AddCommGroup D] [Module R D]
  [NormedAddCommGroup Y] [Module R Y] [CompleteSpace Y]

/-- **Surjectivity is stable under relatively small perturbations.** If `Q : D →ₗ[R] Y` is a
surjective linear map into a complete normed group and `‖K z‖ ≤ θ * ‖Q z‖` for every `z`, with
`θ < 1`, then `Q + K` is surjective. Only additivity is used: the scalars `R` are an arbitrary
semiring, unrelated to the norm of `Y`, and `R = ℕ` covers additive homomorphisms. -/
theorem surjective_add_of_norm_le (Q K : D →ₗ[R] Y) (hQ : Surjective Q) {θ : ℝ} (hθ : θ < 1)
    (hK : ∀ z, ‖K z‖ ≤ θ * ‖Q z‖) : Surjective (Q + K) := by
  have hker : Q.toAddMonoidHom.ker ≤ K.toAddMonoidHom.ker := fun z hz ↦ by
    rw [AddMonoidHom.mem_ker, toAddMonoidHom_coe] at hz ⊢
    simpa [hz] using hK z
  -- `K` factors through `Q` as `S ∘ Q`, with `S` additive. (`liftOfSurjective` abbreviates
  -- `liftOfRightInverse` at `surjInv hQ`, hence the lemma used for `hS`.)
  let S : Y →+ Y := Q.toAddMonoidHom.liftOfSurjective hQ ⟨K.toAddMonoidHom, hker⟩
  have hS (z : D) : S (Q z) = K z :=
    Q.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨K.toAddMonoidHom, hker⟩ z
  -- `Q + K = (id + S) ∘ Q`, and `id + S` is within `θ` of the identity, hence onto.
  have hQK : ⇑(Q + K) = ⇑(AddMonoidHom.id Y + S) ∘ ⇑Q := by
    ext z
    simp [hS]
  have hSY : Surjective ⇑(AddMonoidHom.id Y + S) :=
    TauCeti.surjective_of_norm_sub_apply_le hθ fun y ↦ by
      obtain ⟨z, rfl⟩ := hQ y
      simpa [hS] using hK z
  rw [hQK]
  exact hSY.comp hQ

end LinearMap

namespace ContinuousLinearMap

open Filter Set Topology

/-- A continuous linear map with a continuous linear right inverse is onto. This is Mathlib's
`LinearMap.surjective_of_comp_eq_id` for continuous linear maps. -/
theorem surjective_of_comp_eq_id {R M₁ M₂ : Type*} [Semiring R] [TopologicalSpace M₁]
    [AddCommMonoid M₁] [Module R M₁] [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
    {f : M₁ →L[R] M₂} {g : M₂ →L[R] M₁} (h : f.comp g = ContinuousLinearMap.id R M₂) :
    Surjective f :=
  LinearMap.surjective_of_comp_eq_id (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M₂) congr(($h : M₂ →ₗ[R] M₂))

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A perturbation smaller than the reciprocal bound of a nonlinear right inverse stays onto.
No complement to the kernel is needed. -/
theorem surjective_of_norm_sub_lt_inv_rightInverse [CompleteSpace E]
    (T S : E →L[𝕜] F) (R : T.NonlinearRightInverse)
    (h : ‖S - T‖ < (R.nnNorm : ℝ)⁻¹) : Function.Surjective S := by
  have ha : ApproximatesLinearOn (S : E → F) T univ ‖S - T‖₊ := by
    intro x _ y _
    have he : S x - S y - T (x - y) = (S - T) (x - y) := by
      simp only [map_sub, sub_apply]
      abel
    rw [he]
    exact (S - T).le_opNorm _
  have hnn : ‖S - T‖₊ < R.nnNorm⁻¹ := by exact_mod_cast h
  have hopen : IsOpen (Set.range S) := by
    simpa only [image_univ] using ha.open_image R isOpen_univ (Or.inr hnn)
  apply LinearMap.range_eq_top.1
  apply Submodule.eq_top_of_nonempty_interior'
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe, hopen.interior_eq]
  exact ⟨0, 0, map_zero S⟩

/-- **Kernels of operators near a surjection.** If `A` has a bounded linear right inverse `Q` and
`‖Q‖ ‖A' - A‖ < 1`, then the projection `ξ ↦ ξ - Q (A ξ)` onto the kernel of `A` along the range of
`Q` (`ContinuousLinearMap.projKerOfRightInverse`) is injective on the kernel of `A'`. -/
theorem projKerOfRightInverse_comp_ker_subtypeL_injective {A A' : E →L[𝕜] F} {Q : F →L[𝕜] E}
    (hQ : Function.RightInverse Q A) (h : ‖Q‖ * ‖A' - A‖ < 1) :
    Function.Injective ((A.projKerOfRightInverse Q hQ).comp A'.ker.subtypeL) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  -- An element of the kernel of `A'` killed by the projection is `Q (A - A') ξ`, so it is zero.
  have hξ : (ξ : E) = Q ((A - A') ξ) := by
    have h0 : (ξ : E) - Q (A ξ) = 0 := by
      simpa using congr(($hξ : E))
    have hA' : A' ξ = 0 := ξ.property
    rw [sub_apply, hA', sub_zero]
    exact sub_eq_zero.1 h0
  have hle : ‖(ξ : E)‖ ≤ ‖Q‖ * ‖A' - A‖ * ‖(ξ : E)‖ := by
    calc ‖(ξ : E)‖ = ‖Q ((A - A') ξ)‖ := by rw [← hξ]
      _ ≤ ‖Q‖ * (‖A - A'‖ * ‖(ξ : E)‖) :=
        (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((A - A').le_opNorm _) (norm_nonneg _))
      _ = ‖Q‖ * ‖A' - A‖ * ‖(ξ : E)‖ := by rw [norm_sub_rev, mul_assoc]
  have hz : ‖(ξ : E)‖ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg (ξ : E)) (Ne.symm hne)
    exact lt_irrefl _ (hle.trans_lt (mul_lt_of_lt_one_left hpos h))
  exact Subtype.ext (norm_eq_zero.1 hz)

/-- **Kernels of two nearby surjections.** If `A` and `A'` have bounded linear right inverses `Q`
and `Q'` with `‖Q‖ ‖A' - A‖ < 1` and `‖Q'‖ ‖A' - A‖ < 1`, and the kernel of `A'` is
finite-dimensional, then the projection `ξ ↦ ξ - Q (A ξ)` onto the kernel of `A` along the range
of `Q` restricts to a linear isomorphism from the kernel of `A'` onto that of `A`. -/
theorem projKerOfRightInverse_comp_ker_subtypeL_bijective {A A' : E →L[𝕜] F} {Q Q' : F →L[𝕜] E}
    (hQ : Function.RightInverse Q A) (hQ' : Function.RightInverse Q' A')
    (h : ‖Q‖ * ‖A' - A‖ < 1) (h' : ‖Q'‖ * ‖A' - A‖ < 1) [FiniteDimensional 𝕜 A'.ker] :
    Function.Bijective ((A.projKerOfRightInverse Q hQ).comp A'.ker.subtypeL) := by
  have hf := projKerOfRightInverse_comp_ker_subtypeL_injective hQ h
  have hg := projKerOfRightInverse_comp_ker_subtypeL_injective hQ' (by rwa [norm_sub_rev])
  have : FiniteDimensional 𝕜 A.ker := Module.Finite.of_injective _ hg
  -- The two kernels embed into each other, so they have the same finite dimension.
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
      (LinearMap.finrank_le_finrank_of_injective hg))).1 hf⟩

/-- **Approximate right inverses can be corrected.** If `Q₀` is an approximate bounded linear
right inverse of `T`, with `‖T ∘ Q₀ - id‖ < 1`, then `T` has a bounded linear right inverse `Q`
with `‖Q‖ ≤ ‖Q₀‖ / (1 - ‖T ∘ Q₀ - id‖)`, namely `Q₀ ∘ (T ∘ Q₀)⁻¹`, where `T ∘ Q₀` is inverted by
its Neumann series. -/
theorem exists_rightInverse_of_norm_comp_sub_id_lt [CompleteSpace F] (T : E →L[𝕜] F)
    (Q₀ : F →L[𝕜] E) (h : ‖T.comp Q₀ - ContinuousLinearMap.id 𝕜 F‖ < 1) :
    ∃ Q : F →L[𝕜] E, T.comp Q = ContinuousLinearMap.id 𝕜 F ∧
      ‖Q‖ ≤ ‖Q₀‖ * (1 - ‖T.comp Q₀ - ContinuousLinearMap.id 𝕜 F‖)⁻¹ := by
  set t : F →L[𝕜] F := ContinuousLinearMap.id 𝕜 F - T.comp Q₀
  have ht : ‖t‖ < 1 := by rwa [norm_sub_rev]
  set U := Units.oneSub t ht
  have hU : (U : F →L[𝕜] F) = T.comp Q₀ := by
    rw [Units.val_oneSub, one_def, sub_sub_cancel]
  refine ⟨Q₀.comp ((U⁻¹ : (F →L[𝕜] F)ˣ) : F →L[𝕜] F), ?_, ?_⟩
  · rw [← comp_assoc, ← hU, ← mul_def, Units.mul_inv, one_def]
  · rw [norm_sub_rev]
    refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Q₀))
    rw [← Ring.inverse_unit, Units.val_oneSub]
    refine (NormedRing.norm_inverse_one_sub_le ht).trans ?_
    have h1 : ‖(1 : F →L[𝕜] F)‖ ≤ 1 := by
      rw [one_def]
      exact norm_id_le
    linarith

/-- **Approximate right inverses within `1 / 2`.** If `‖T ∘ Q₀ - id‖ ≤ 1 / 2`, then `T` has a
bounded linear right inverse of norm at most `2 ‖Q₀‖`. -/
theorem exists_rightInverse_of_norm_comp_sub_id_le_half [CompleteSpace F] (T : E →L[𝕜] F)
    (Q₀ : F →L[𝕜] E) (h : ‖T.comp Q₀ - ContinuousLinearMap.id 𝕜 F‖ ≤ 1 / 2) :
    ∃ Q : F →L[𝕜] E, T.comp Q = ContinuousLinearMap.id 𝕜 F ∧ ‖Q‖ ≤ 2 * ‖Q₀‖ := by
  obtain ⟨Q, hQ, hQn⟩ := T.exists_rightInverse_of_norm_comp_sub_id_lt Q₀ (by linarith)
  refine ⟨Q, hQ, hQn.trans ?_⟩
  have hinv : (1 - ‖T.comp Q₀ - ContinuousLinearMap.id 𝕜 F‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (norm_nonneg Q₀)

/-- **Right inverses under small perturbations.** If `Q₀` is a bounded linear right inverse of
`T₀` and `‖T - T₀‖ ‖Q₀‖ ≤ 1 / 2`, then `T` has a bounded linear right inverse of norm at most
`2 ‖Q₀‖`. -/
theorem exists_rightInverse_of_norm_sub_mul_le_half [CompleteSpace F] {T₀ : E →L[𝕜] F}
    {Q₀ : F →L[𝕜] E} (hQ₀ : T₀.comp Q₀ = ContinuousLinearMap.id 𝕜 F) (T : E →L[𝕜] F)
    (h : ‖T - T₀‖ * ‖Q₀‖ ≤ 1 / 2) :
    ∃ Q : F →L[𝕜] E, T.comp Q = ContinuousLinearMap.id 𝕜 F ∧ ‖Q‖ ≤ 2 * ‖Q₀‖ :=
  T.exists_rightInverse_of_norm_comp_sub_id_le_half Q₀ <| by
    rw [← hQ₀, ← sub_comp]
    exact (opNorm_comp_le _ _).trans h

/-- **Right inverses under perturbations of size `1 / (8 (K + 1))`.** If `Q₀` is a bounded linear
right inverse of `T₀` of norm at most `4 K` and `‖T - T₀‖ ≤ 1 / (8 (K + 1))`, then `T` has a
bounded linear right inverse of norm at most `8 K`. The perturbation bound does not degenerate as
`K → 0`, which suits a family of perturbations controlled by a bound `K` fixed in advance. -/
theorem exists_rightInverse_norm_le_of_norm_sub_le [CompleteSpace F] {T₀ T : E →L[𝕜] F}
    {Q₀ : F →L[𝕜] E} (hQ₀ : T₀.comp Q₀ = ContinuousLinearMap.id 𝕜 F) {K : ℝ} (hQ₀K : ‖Q₀‖ ≤ 4 * K)
    (hT : ‖T - T₀‖ ≤ 1 / (8 * (K + 1))) :
    ∃ Q : F →L[𝕜] E, T.comp Q = ContinuousLinearMap.id 𝕜 F ∧ ‖Q‖ ≤ 8 * K := by
  have hK : 0 ≤ K := by linarith [(norm_nonneg Q₀).trans hQ₀K]
  obtain ⟨Q, hQ, hQn⟩ := exists_rightInverse_of_norm_sub_mul_le_half hQ₀ T (by
    calc ‖T - T₀‖ * ‖Q₀‖ ≤ 1 / (8 * (K + 1)) * (4 * K) :=
          mul_le_mul hT hQ₀K (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith)
  exact ⟨Q, hQ, hQn.trans (by linarith)⟩

/-- **Right inverses along a family.** If a family of operators `A` is continuous at `x` and `A x`
has a bounded linear right inverse `Q₀`, then near `x` every `A y` has a bounded linear right
inverse of norm at most `2 ‖Q₀‖`. -/
theorem eventually_exists_rightInverse_norm_le [CompleteSpace F] {X : Type*} [TopologicalSpace X]
    {A : X → E →L[𝕜] F} {x : X} (hA : ContinuousAt A x) {Q₀ : F →L[𝕜] E}
    (hQ₀ : (A x).comp Q₀ = ContinuousLinearMap.id 𝕜 F) :
    ∀ᶠ y in 𝓝 x, ∃ Q : F →L[𝕜] E, (A y).comp Q = ContinuousLinearMap.id 𝕜 F ∧ ‖Q‖ ≤ 2 * ‖Q₀‖ := by
  have h : Tendsto (fun y ↦ ‖A y - A x‖ * ‖Q₀‖) (𝓝 x) (𝓝 0) := by
    simpa using ((hA.sub_const (A x)).norm).mul_const ‖Q₀‖
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
  exact exists_rightInverse_of_norm_sub_mul_le_half hQ₀ (A y) hy

/-- **Uniformly bounded right inverses over a compact set.** If a family of operators `A` is
continuous at each point of a compact set `K`, and `A x` has a bounded linear right inverse for
every `x ∈ K`, then on a neighbourhood of `K` every `A x` has a bounded linear right inverse of norm
at most a single constant `C`. -/
theorem exists_eventually_nhdsSet_rightInverse_norm_le [CompleteSpace F] {X : Type*}
    [TopologicalSpace X] {A : X → E →L[𝕜] F} {K : Set X} (hK : IsCompact K)
    (hA : ∀ x ∈ K, ContinuousAt A x)
    (hQ : ∀ x ∈ K, ∃ Q : F →L[𝕜] E, (A x).comp Q = ContinuousLinearMap.id 𝕜 F) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝ˢ K,
      ∃ Q : F →L[𝕜] E, (A x).comp Q = ContinuousLinearMap.id 𝕜 F ∧ ‖Q‖ ≤ C := by
  choose Q hQ using hQ
  -- Cover `K` by finitely many neighbourhoods on which the right inverse at the centre corrects.
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover_nhdsSet' _ fun x hx ↦
    eventually_exists_rightInverse_norm_le (hA x hx) (hQ x hx)
  refine ⟨∑ x ∈ t, 2 * ‖Q x x.property‖, Filter.mem_of_superset ht fun y hy ↦ ?_⟩
  obtain ⟨x, hxt, Q', hQ', hQ'n⟩ := mem_iUnion₂.1 hy
  exact ⟨Q', hQ', hQ'n.trans (Finset.single_le_sum (f := fun x : K ↦ 2 * ‖Q x x.property‖)
    (fun _ _ ↦ by positivity) hxt)⟩

/-- **Kernel vectors of nearby operators.** If operators `A a` tend along a filter to an operator
`A₀` with a bounded linear right inverse, then every vector of the kernel of `A₀` is the limit of
vectors `v a` with, eventually, `A a (v a) = 0`. -/
theorem exists_tendsto_mem_ker_of_comp_eq_id [CompleteSpace F] {α : Type*}
    {l : Filter α} {A : α → E →L[𝕜] F} {A₀ : E →L[𝕜] F} (hA : Filter.Tendsto A l (𝓝 A₀))
    {Q₀ : F →L[𝕜] E} (hQ₀ : A₀.comp Q₀ = ContinuousLinearMap.id 𝕜 F) {x₀ : E} (hx₀ : A₀ x₀ = 0) :
    ∃ v : α → E, Filter.Tendsto v l (𝓝 x₀) ∧ ∀ᶠ a in l, A a (v a) = 0 := by
  -- Eventually `A a` has a right inverse `Q a` of norm `≤ 2 ‖Q₀‖`; then `v a = x₀ - Q a (A a x₀)`
  -- lies in the kernel of `A a` and differs from `x₀` by at most `2 ‖Q₀‖ ‖A a x₀‖ → 0`.
  have hev := hA.eventually (eventually_exists_rightInverse_norm_le continuousAt_id hQ₀)
  choose! Q hQ using fun a (h : ∃ Q : F →L[𝕜] E,
    (A a).comp Q = ContinuousLinearMap.id 𝕜 F ∧ ‖Q‖ ≤ 2 * ‖Q₀‖) ↦ h
  have hAx : Filter.Tendsto (fun a ↦ A a x₀) l (𝓝 0) := by
    have h := ((apply 𝕜 F x₀).continuous.tendsto A₀).comp hA
    rw [Function.comp_def] at h
    simpa [hx₀] using h
  -- The correction `Q a (A a x₀)` tends to `0`.
  have hcorr : Filter.Tendsto (fun a ↦ Q a (A a x₀)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hAx.norm.const_mul (2 * ‖Q₀‖))
    filter_upwards [hev] with a ha
    exact ((Q a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hQ a ha).2 (norm_nonneg _))
  refine ⟨fun a ↦ x₀ - Q a (A a x₀), by simpa using tendsto_const_nhds.sub hcorr, ?_⟩
  filter_upwards [hev] with a ha
  have h := congrArg (fun L : F →L[𝕜] F ↦ L (A a x₀)) (hQ a ha).1
  simp only [comp_apply, id_apply] at h
  rw [map_sub, h, sub_self]

/-- **Kernel vectors of operators near a surjection onto a finite-dimensional space.** If operators
`A a` tend along a filter to a surjective operator `A₀` onto a finite-dimensional space, then every
vector of the kernel of `A₀` is the limit of vectors `v a` with, eventually, `A a (v a) = 0`. -/
theorem exists_tendsto_mem_ker_of_surjective [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] {α : Type*} {l : Filter α} {A : α → E →L[𝕜] F} {A₀ : E →L[𝕜] F}
    (hA : Filter.Tendsto A l (𝓝 A₀)) (hA₀ : Surjective A₀) {x₀ : E} (hx₀ : A₀ x₀ = 0) :
    ∃ v : α → E, Filter.Tendsto v l (𝓝 x₀) ∧ ∀ᶠ a in l, A a (v a) = 0 := by
  have := FiniteDimensional.completeSpace 𝕜 F
  obtain ⟨Q₀, hQ₀⟩ := A₀.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hA₀)
  exact exists_tendsto_mem_ker_of_comp_eq_id hA hQ₀ hx₀

/-- **Kernel lines of operators near a surjection.** If operators `A a` tend along a filter to a
surjective operator `A₀` onto a finite-dimensional space whose kernel is a line, there are a basis
`b₀` of that line, the basis `b₀'` made of the negative of its vector, and vectors `v a`, eventually
nonzero and in the kernel of `A a`, converging to the vector of `b₀`, so that `-v a` converges to
that of `b₀'`. -/
theorem exists_basis_tendsto_mem_ker_of_surjective [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {α : Type*} {l : Filter α} {A : α → E →L[𝕜] F} {A₀ : E →L[𝕜] F}
    (hA : Filter.Tendsto A l (𝓝 A₀)) (hA₀ : Surjective A₀)
    (hk : Module.finrank 𝕜 (LinearMap.ker A₀.toLinearMap) = 1) :
    ∃ (b₀ b₀' : Module.Basis (Fin 1) 𝕜 (LinearMap.ker A₀.toLinearMap)) (v : α → E),
      Filter.Tendsto (fun a (_ : Fin 1) ↦ v a) l (𝓝 fun i ↦ (b₀ i : E)) ∧
      Filter.Tendsto (fun a (_ : Fin 1) ↦ -v a) l (𝓝 fun i ↦ (b₀' i : E)) ∧
      ∀ᶠ a in l, A a (v a) = 0 ∧ v a ≠ 0 := by
  set b₀ := Module.basisUnique (Fin 1) hk
  obtain ⟨v, hv, hvker⟩ := exists_tendsto_mem_ker_of_surjective hA hA₀
    (LinearMap.mem_ker.1 (b₀ 0).property)
  refine ⟨b₀, FiniteDimensional.basisSingleton (Fin 1) hk (-b₀ 0) (neg_ne_zero.2 (b₀.ne_zero 0)),
    v, tendsto_pi_nhds.2 fun i ↦ by rw [Subsingleton.elim i 0]; exact hv,
    tendsto_pi_nhds.2 fun i ↦ by
      simpa only [FiniteDimensional.basisSingleton_apply, Submodule.coe_neg] using hv.neg,
    hvker.and (hv.eventually_ne fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0))⟩

/-- A continuous linear map and a vector together span the target exactly when the map extended
by the line through the vector is surjective. -/
theorem surjective_coprod_toSpanSingleton_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] (L : V →L[𝕜] F) (v : F) :
    Function.Surjective (L.coprod (toSpanSingleton 𝕜 v)) ↔
      LinearMap.range (L : V →ₗ[𝕜] F) ⊔ (𝕜 ∙ v) = ⊤ := by
  rw [← coe_coe, ← LinearMap.range_eq_top, range_coprod, toLinearMap_toSpanSingleton,
    LinearMap.range_toSpanSingleton]

/-- If `L` is onto, then the range of `L ∘ (1 - ℓ.smulRight u)`, the restriction of `L` to the
hyperplane `ker ℓ` when `ℓ u = 1`, together with `L u` spans the codomain: every `η` is
`(η - ℓ η • u) + ℓ η • u`. The codomain need not be normed. -/
theorem range_comp_sub_smulRight_sup_span_eq_top {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] (L : E →L[𝕜] G) (hL : Function.Surjective L) (ℓ : StrongDual 𝕜 E)
    (u : E) :
    LinearMap.range ((L.comp (1 - ℓ.smulRight u) : E →L[𝕜] G) : E →ₗ[𝕜] G) ⊔ (𝕜 ∙ L u) = ⊤ := by
  refine eq_top_iff.2 fun ξ _ ↦ ?_
  obtain ⟨η, rfl⟩ := hL ξ
  refine Submodule.mem_sup.2 ⟨_, ⟨η, rfl⟩, ℓ η • L u,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  simp [map_sub]

end ContinuousLinearMap

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Surjectivity between Banach spaces is an open condition** on continuous linear maps: an
operator within the reciprocal bound of a nonlinear right inverse of a surjection `A`
(`ContinuousLinearMap.nonlinearRightInverseOfSurjective`) is onto. No complement to the kernel
of `A` is needed. Unlike `TauCeti.isOpen_setOf_surjective`, the target need not be
finite-dimensional, but both spaces must be complete. -/
theorem isOpen_setOf_surjective_of_completeSpace :
    IsOpen {A : E →L[𝕜] F | Surjective A} := by
  refine Metric.isOpen_iff.2 fun A (hA : Surjective A) ↦ ?_
  have hR := A.nonlinearRightInverseOfSurjective_nnNorm_pos (A.range_eq_top_of_surjective hA)
  refine ⟨_, inv_pos.2 (NNReal.coe_pos.2 hR), fun B hB ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hB
  exact A.surjective_of_norm_sub_lt_inv_rightInverse B _ hB

end TauCeti
