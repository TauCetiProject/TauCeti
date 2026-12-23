/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Group.ControlledClosure
public import Mathlib.Analysis.Normed.Group.HomCompletion
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Normed.Group.BallSphere
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.Topology.Algebra.LinearMapCompletion
public import TauCeti.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.DenseEmbedding

/-!
# Operator norms, finite rank, coercivity, and linear isometries on completions

A bounded semilinear map `f : E →SL[σ₁₂] F` between seminormed spaces extends to `f.completion`
between the completions and, when `F` is complete and Hausdorff, to `f.fromCompletion` from
`Completion E` to `F`. Because `E` has dense norm-preserving image in `Completion E`, neither
extension changes the operator norm (the continuous semilinear analogues of
`NormedAddGroupHom.norm_completion`). Likewise, a linear isometric equivalence extends to
`e.completion` between the completions, and a linear isometry with dense range into a complete
normed module extends surjectively (`LinearIsometry.fromCompletion_surjective_of_denseRange`).

This makes extension to completions an isometric operation, as needed for the norm-preserving
universal properties of completed normed constructions. More generally, a linear isometry whose
range is dense extends to a linear isometric equivalence of the completions
(`LinearIsometry.completionEquivOfDenseRange`): the extension is an isometry of complete spaces,
so its range is closed as well as dense.

Completing the norm-preserving quotient map `E →ₗᵢ[𝕜] SeparationQuotient E` yields the canonical
`SMul`-equivariant linear isometric equivalence
`UniformSpace.Completion.completionSeparationQuotientₗᵢ` between `Completion (SeparationQuotient E)`
and `Completion E`, upgrading `UniformSpace.Completion.completionSeparationQuotientEquiv`.

Extension to completions also preserves metric quotient maps. If `f` lifts every vector of norm
less than `r` to a vector of norm less than `r`, so does `f.completion`; the lifts in the
completion come from Mathlib's `controlled_closure_range_of_complete`. An operator of norm at most
one with this lifting property maps each open ball about `0` onto the open ball of the same radius
(`ContinuousLinearMap.image_ball_eq_ball`), so by `ContinuousLinearMap.norm_completion` its
extension to the completions has the same property.

Over a complete scalar field `𝕜`, finite-rank bounds and finite-rank approximants also transfer
between `(E →L[𝕜] F)` and `(Completion E →L[𝕜] Completion F)`: if `R.rank ≤ n`, the image of
`LinearMap.range R` in `Completion F` is finite-dimensional and hence closed, giving
`R.completion.rank ≤ n`; conversely, applying `ContinuousLinearMap.denseRange_comp` to the
inclusion of the finite-dimensional range of `R'` approximates `R'` arbitrarily closely in operator
norm by `R.completion` with `R.rank ≤ n`.

The rank bound also passes to `T.fromCompletion` when `F` is complete and Hausdorff, since
it factors through `T.completion`. Completeness of `𝕜` cannot be omitted (`id : ℚ →L[ℚ] ℚ` has
`ℚ`-rank `1`, whereas its completion `ℝ →L[ℚ] ℝ` has infinite `ℚ`-rank).

Over `ℝ` or `ℂ`, coercivity bounds for `T.completion` on finite-dimensional domains also pull back
into the uncompleted space `E` without increasing the norm bound, at an arbitrarily small loss in
the coercivity constant: if `T.completion ∘L A'` is `s`-coercive on a finite-dimensional normed
space `V` and `c < s`, then `ContinuousLinearMap.denseRange_comp` and rescaling produce
`A : V →L[𝕜] E` with `‖A‖ ≤ ‖A'‖` such that `T ∘L A` is `c`-coercive.

## Main results

* `ContinuousLinearMap.norm_completion`: `‖f.completion‖ = ‖f‖`.
* `ContinuousLinearMap.norm_completion_apply_le`: pointwise norm bounds pass to the completions.
* `ContinuousLinearMap.norm_fromCompletion`: `‖f.fromCompletion‖ = ‖f‖`.
* `ContinuousLinearMap.norm_fromCompletion_apply_le`: pointwise norm bounds pass to the extension
  over semirings with uniformly continuous constant scalar multiplication.
* `ContinuousLinearMap.pow_completion_apply_coe`, `ContinuousLinearMap.aeval_completion_apply_coe`:
  on `E`, powers of and polynomials in `f.completion` act as those of `f`.
* `ContinuousLinearMap.kerToCompletion`: the linear isometry induced by completion coercion
  on `ker f`; it is injective when the source is separated, and has dense range when `f` has
  uniformly bounded lifts on its range.
* `ContinuousLinearMap.kerToCompletionOfEquiv`: the embedding obtained by transporting
  `kerToCompletion` along an isometric equivalence with the kernel.
* `ContinuousLinearMap.kerCompletionEquiv`: under uniformly bounded lifts, the completion of
  an isometric copy of `ker f` is isometrically equivalent to the kernel of `f.fromCompletion`.
* `ContinuousLinearEquiv.norm_completion_symm_apply_le`: pointwise bounds on the inverse of
  a continuous linear equivalence pass to the inverse of its completion.
* `ContinuousLinearMap.norm_toComplL_comp` and `ContinuousLinearMap.eNorm_toComplL_comp`:
  composing with the embedding of the codomain into its completion preserves the operator norm.
* `ContinuousLinearMap.ball_subset_image_completion_ball` and
  `ContinuousLinearMap.image_completion_ball`: the extension of a metric quotient map to the
  completions is a metric quotient map.
* `IsCompactOperator.exists_coe_eq_completion_apply`: the extension of a compact operator to the
  completions takes values in the uncompleted space.
* `ContinuousLinearMap.rank_completion_le_of_le`: over a complete scalar field,
  `R.rank ≤ n → R.completion.rank ≤ n`.
* `ContinuousLinearMap.exists_rank_le_norm_completion_sub_lt`: over a complete scalar field,
  operators `R.completion` with `R.rank ≤ n` are operator-norm dense in operators of rank at most
  `n` between the completions.
* `ContinuousLinearMap.rank_fromCompletion_le_of_le`: over a complete scalar field, for complete
  Hausdorff `F`, `R.rank ≤ n → R.fromCompletion.rank ≤ n`.
* `ContinuousLinearMap.exists_norm_le_and_mul_norm_le_norm_apply_of_completion`: over `ℝ` or `ℂ`,
  a finite-dimensional map into `Completion E` making `T.completion` strictly more than
  `c`-coercive can be pulled back to `E` with norm at most `‖A'‖` and `T` still `c`-coercive.
* `LinearIsometry.fromCompletion_surjective_of_denseRange`: extending a linear isometry with dense
  range from a completion is surjective.
* `LinearIsometryEquiv.completion`: the extension of a linear isometric equivalence to the
  completions.
* `LinearIsometryEquiv.toLinearIsometry_completion`: as a linear isometry, it is
  `LinearIsometry.completion`.
* `LinearIsometry.completionEquivOfDenseRange`: a linear isometry with dense range extends to a
  linear isometric equivalence between the completions.
* `LinearIsometryEquiv.completion_symm`, `LinearIsometryEquiv.completion_refl`,
  `LinearIsometryEquiv.completion_trans`: extension to completions is compatible with inverses,
  identities and composites.
* `UniformSpace.Completion.completionSeparationQuotientₗᵢ`: the canonical linear isometric
  equivalence `Completion (SeparationQuotient E) ≃ₗᵢ[𝕜] Completion E` for a seminormed `𝕜`-module.
-/

public section

open UniformSpace

namespace ContinuousLinearMap

/-- A pointwise norm bound for a bounded semilinear map persists on the completions of
its domain and codomain, including over trivially normed scalar fields. -/
theorem norm_completion_apply_le {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂]
    {σ : 𝕜 →+* 𝕜₂} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    (f : E →SL[σ] F) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : Completion E) :
    ‖f.completion x‖ ≤ C * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x => simpa only [completion_apply_coe, Completion.norm_coe] using h x

/-- A pointwise norm bound for a bounded semilinear map into a complete Hausdorff space
also bounds its extension to the completion over semirings with uniformly continuous
constant scalar multiplication. -/
theorem norm_fromCompletion_apply_le {S R E F : Type*} [Semiring S] [Semiring R]
    {σ : S →+* R} [SeminormedAddCommGroup E] [Module S E] [UniformContinuousConstSMul S E]
    [SeminormedAddCommGroup F] [Module R F] [UniformContinuousConstSMul R F]
    [T0Space F] [CompleteSpace F]
    (f : E →SL[σ] F) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) (x : Completion E) :
    ‖f.fromCompletion x‖ ≤ C * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x => simpa only [fromCompletion_apply_coe, Completion.norm_coe] using h x

section Semilinear

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

omit [RingHomIsometric σ₁₂] in
/-- Extending a bounded semilinear map to the completions of its domain and codomain preserves
its operator norm. -/
@[simp]
theorem norm_completion (f : E →SL[σ₁₂] F) : ‖f.completion‖ = ‖f‖ := by
  rw [norm_def, norm_def]
  congr 1
  ext c
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa only [completion_apply_coe, Completion.norm_coe] using h x
  · exact f.norm_completion_apply_le h x

omit [RingHomIsometric σ₁₂] in
/-- Extending a bounded semilinear map into a complete Hausdorff space to the completion of its
domain preserves its operator norm. -/
@[simp]
theorem norm_fromCompletion [T0Space F] [CompleteSpace F] (f : E →SL[σ₁₂] F) :
    ‖f.fromCompletion‖ = ‖f‖ := by
  rw [norm_def, norm_def]
  congr 1
  ext c
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa only [fromCompletion_apply_coe, Completion.norm_coe] using h x
  · exact f.norm_fromCompletion_apply_le h x

/-- If `f` lifts every vector of norm less than `r` to a vector of norm less than `r`, then so
does its extension `f.completion` to the completions. -/
theorem ball_subset_image_completion_ball {f : E →SL[σ₁₂] F}
    (hf : ∀ r, Metric.ball (0 : F) r ⊆ f '' Metric.ball 0 r) (r : ℝ) :
    Metric.ball (0 : Completion F) r ⊆ f.completion '' Metric.ball 0 r := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  -- Choose `δ > 0` with `(1 + δ + δ) * ‖w‖ < r`.
  obtain ⟨δ, hδ, hδw⟩ := exists_pos_mul_lt (sub_pos.2 hw) (2 * ‖w‖)
  have hδr : (1 + δ + δ) * ‖w‖ < r := by linarith
  -- Points of `F` lift with constant `1 + δ`, so points of the completion lift with `1 + δ + δ`.
  let g := f.completion.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖f.completion‖
    f.completion.le_opNorm
  have hyp (k : F) : ∃ x, g x = NormedAddCommGroup.toCompl k ∧ ‖x‖ ≤ (1 + δ) * ‖k‖ := by
    rcases (norm_nonneg k).eq_or_lt with hk | hk
    · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
      rw [map_zero, eq_comm, ← norm_eq_zero, NormedAddCommGroup.norm_toCompl, hk]
    · obtain ⟨x, hfx, hx⟩ := TauCeti.exists_apply_eq_norm_lt_add hf k (mul_pos hδ hk)
      refine ⟨x, ?_, by rw [Completion.norm_coe]; linarith⟩
      -- `g` is `f.completion` as a bundled normed group hom, so they agree by definition.
      change f.completion x = k
      rw [completion_apply_coe, hfx]
  obtain ⟨x, hx, hxw⟩ := controlled_closure_range_of_complete NormedAddCommGroup.norm_toCompl
    (by positivity) hδ hyp w (NormedAddCommGroup.denseRange_toCompl w)
  exact ⟨x, mem_ball_zero_iff.2 (hxw.trans_lt hδr), hx⟩

/-- The extension to the completions of a **metric quotient map** is a metric quotient map: if
`‖f‖ ≤ 1` and `f` lifts every vector of norm less than `r` to a vector of norm less than `r`,
then `f.completion` maps each open ball about `0` onto the open ball of the same radius. -/
theorem image_completion_ball {f : E →SL[σ₁₂] F} (hf₁ : ‖f‖ ≤ 1)
    (hf : ∀ r, Metric.ball (0 : F) r ⊆ f '' Metric.ball 0 r) (r : ℝ) :
    f.completion '' Metric.ball 0 r = Metric.ball 0 r :=
  image_ball_eq_ball (f.norm_completion.trans_le hf₁) (ball_subset_image_completion_ball hf) r

omit [RingHomIsometric σ₁₂] in
/-- Composing a bounded semilinear map with the embedding of its codomain into the completion does
not change its operator norm. -/
@[simp]
theorem norm_toComplL_comp (f : E →SL[σ₁₂] F) :
    ‖(Completion.toComplL : F →L[𝕜₂] Completion F) ∘SL f‖ = ‖f‖ := by
  simp only [norm_def, comp_apply, Completion.coe_toComplL, Completion.norm_coe]

/-- Composing a bounded semilinear map with the embedding of its codomain into the completion does
not change its operator `ℝ≥0∞`-norm. -/
@[simp]
theorem eNorm_toComplL_comp (f : E →SL[σ₁₂] F) :
    ‖(Completion.toComplL : F →L[𝕜₂] Completion F) ∘SL f‖ₑ = ‖f‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_toComplL_comp]

omit [RingHomIsometric σ₁₂] in
/-- The extension of a compact operator to the completions takes values in `F`. -/
theorem _root_.IsCompactOperator.exists_coe_eq_completion_apply {f : E →SL[σ₁₂] F}
    (hf : IsCompactOperator f) (z : Completion E) :
    ∃ y : F, (y : Completion F) = f.completion z := by
  obtain ⟨K, hK, hKf⟩ := hf
  -- The image of `K` in the completion is compact, hence closed, so the extension maps a
  -- neighborhood of zero into it.
  have hU : f.completion ⁻¹' ((↑) '' K) ∈ nhds ((0 : E) : Completion E) := by
    refine Completion.isDenseInducing_coe.preimage_mem_nhds_of_isClosed f.completion.continuous
      (hK.image (Completion.continuous_coe F)).isClosed (Filter.mem_of_superset hKf fun x hx ↦ ?_)
    exact ⟨f x, hx, (f.completion_apply_coe x).symm⟩
  rw [Completion.coe_zero] at hU
  -- The vectors mapped into `F` form a submodule, which is absorbent and hence the whole space.
  let V := (LinearMap.range (Completion.toComplL : F →L[𝕜₂] Completion F).toLinearMap).comap
    f.completion.toLinearMap
  have memV (w : Completion E) : w ∈ V ↔ ∃ y : F, (y : Completion F) = f.completion w := by
    simp only [V, Submodule.mem_comap, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Completion.coe_toComplL]
  have hV : Absorbent 𝕜 (V : Set (Completion E)) := by
    refine (absorbent_nhds_zero hU).mono fun w hw ↦ ?_
    obtain ⟨y, -, hy⟩ := hw
    exact (memV w).2 ⟨y, hy⟩
  exact (memV z).1 (Submodule.eq_top_iff'.1 hV.submodule_eq_top z)

end Semilinear

section Coercive

variable {𝕜 V E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `s * ‖u‖ ≤ ‖T.completion (A' u)‖` for all `u` in a finite-dimensional normed space `V` and
`c < s`, then there exists `A : V →L[𝕜] E` with `‖A‖ ≤ ‖A'‖` such that `c * ‖u‖ ≤ ‖T (A u)‖` for
all `u`. -/
theorem exists_norm_le_and_mul_norm_le_norm_apply_of_completion
    (T : E →L[𝕜] F) {A' : V →L[𝕜] Completion E} {c s : ℝ} (hcs : c < s)
    (hs : ∀ u : V, s * ‖u‖ ≤ ‖T.completion (A' u)‖) :
    ∃ A : V →L[𝕜] E, ‖A‖ ≤ ‖A'‖ ∧ ∀ u : V, c * ‖u‖ ≤ ‖T (A u)‖ := by
  -- Trivial case `c ≤ 0`: `A = 0` satisfies both bounds.
  rcases le_or_gt c 0 with hc | hc_pos
  · exact ⟨0, by simp, fun u ↦ (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg u)).trans
      (norm_nonneg _)⟩
  -- Trivial case `‖A'‖ = 0`: `A' = 0`, so `hs` forces `‖u‖ = 0` for every `u`.
  rcases (norm_nonneg A').eq_or_lt with hR0 | hR
  · refine ⟨0, by simp, fun u ↦ ?_⟩
    have hu : s * ‖u‖ ≤ 0 := by simpa [norm_eq_zero.mp hR0.symm] using hs u
    simp [le_antisymm (nonpos_of_mul_nonpos_right hu (hc_pos.trans hcs)) (norm_nonneg u)]
  -- Nondegenerate case `0 < c` and `0 < ‖A'‖`: approximate `A'` by `toComplL ∘L A₀` and rescale.
  set R : ℝ := ‖A'‖
  let ι : E →L[𝕜] Completion E := Completion.toComplL
  have hD : 0 < c + R * ‖T‖ + 1 := by positivity
  set δ : ℝ := R * (s - c) / (c + R * ‖T‖ + 1)
  have hδ : 0 < δ := div_pos (mul_pos hR (sub_pos.mpr hcs)) hD
  obtain ⟨A₀, hA₀_dist⟩ := Metric.denseRange_iff.mp
    (ContinuousLinearMap.denseRange_comp (g := ι) Completion.denseRange_coe) A' δ hδ
  have hA₀_err : ‖A' - ι ∘L A₀‖ ≤ δ := (dist_eq_norm A' (ι ∘L A₀)).symm.trans_le hA₀_dist.le
  have hA₀_norm : ‖A₀‖ ≤ R + δ := by
    rw [← norm_toComplL_comp (f := A₀)]
    exact (norm_le_insert A' (ι ∘L A₀)).trans (add_le_add le_rfl hA₀_err)
  have hRδ : 0 < R + δ := by positivity
  have hδ_le : (c + R * ‖T‖) * δ ≤ R * (s - c) :=
    (mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans_eq (mul_div_cancel₀ _ hD.ne')
  let A : V →L[𝕜] E := ((R / (R + δ) : ℝ) : 𝕜) • A₀
  refine ⟨A, ?_, fun u ↦ ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hR hRδ)]
    exact (mul_le_mul_of_nonneg_left hA₀_norm (by positivity)).trans_eq (div_mul_cancel₀ R hRδ.ne')
  · have herr : ‖T.completion (A' u) - T.completion (ι (A₀ u))‖ ≤ ‖T‖ * (δ * ‖u‖) := by
      calc ‖T.completion (A' u) - T.completion (ι (A₀ u))‖
          = ‖T.completion ((A' - ι ∘L A₀) u)‖ := by simp [map_sub]
        _ ≤ ‖T.completion‖ * ‖(A' - ι ∘L A₀) u‖ := T.completion.le_opNorm _
        _ ≤ ‖T‖ * (δ * ‖u‖) := by
          rw [T.norm_completion]
          exact mul_le_mul_of_nonneg_left
            (((A' - ι ∘L A₀).le_opNorm u).trans (by gcongr)) (norm_nonneg _)
    have htri : s * ‖u‖ - ‖T‖ * (δ * ‖u‖) ≤ ‖T (A₀ u)‖ := by
      have h := norm_le_insert (T.completion (ι (A₀ u))) (T.completion (A' u))
      rw [norm_sub_rev] at h
      have hnorm : ‖T.completion (ι (A₀ u))‖ = ‖T (A₀ u)‖ := by simp [ι]
      linarith [hs u]
    have hTA : ‖T (A u)‖ = R / (R + δ) * ‖T (A₀ u)‖ := by
      dsimp only [A]
      rw [smul_apply, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hR hRδ)]
    rw [hTA, div_mul_eq_mul_div, le_div_iff₀ hRδ]
    calc c * ‖u‖ * (R + δ) = c * (R + δ) * ‖u‖ := by ring
      _ ≤ R * (s - ‖T‖ * δ) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
      _ = R * (s * ‖u‖ - ‖T‖ * (δ * ‖u‖)) := by ring
      _ ≤ R * ‖T (A₀ u)‖ := by gcongr

end Coercive

section Polynomial

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On `E`, the powers of the extension of an operator to the completion act as those of the
operator. -/
@[simp]
theorem pow_completion_apply_coe (f : E →L[𝕜] E) (n : ℕ) (x : E) :
    (f.completion ^ n) (x : Completion E) = ((f ^ n) x : E) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, completion_apply_coe, pow_succ', mul_apply_eq_comp]

/-- On `E`, a polynomial in the extension of an operator to the completion acts as the same
polynomial in the operator. -/
@[simp]
theorem aeval_completion_apply_coe (f : E →L[𝕜] E) (p : Polynomial 𝕜) (x : E) :
    Polynomial.aeval f.completion p (x : Completion E) = (Polynomial.aeval f p x : E) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Completion.coe_add]
  | monomial n a => simp [Algebra.algebraMap_eq_smul_one, Completion.coe_smul]

end Polynomial

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over a complete scalar field, extending a bounded linear map of rank at most `n` to the
completions preserves the rank bound `n`: the image of its range in `Completion F` is
finite-dimensional, hence closed. -/
theorem rank_completion_le_of_le {R : E →L[𝕜] F} {n : ℕ} (hR : R.rank ≤ n) :
    R.completion.rank ≤ n := by
  let V : Submodule 𝕜 (Completion F) :=
    (LinearMap.range (R : E →ₗ[𝕜] F)).map (Completion.toComplL : F →L[𝕜] Completion F).toLinearMap
  have : FiniteDimensional 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) :=
    Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
  have hrange : LinearMap.range (R.completion : Completion E →ₗ[𝕜] Completion F) ≤ V := by
    rintro _ ⟨x, rfl⟩
    induction x using Completion.induction_on with
    | hp => exact V.isClosed_of_finiteDimensional.preimage R.completion.continuous
    | ih x =>
      rw [coe_coe, completion_apply_coe]
      exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)
  exact (Submodule.rank_mono hrange).trans ((rank_map_le _ _).trans hR)

/-- Over a complete scalar field, extending a bounded linear map of rank at most `n` into a
complete Hausdorff space to `Completion E` preserves the rank bound `n`. -/
theorem rank_fromCompletion_le_of_le [T0Space F] [CompleteSpace F] {R : E →L[𝕜] F} {n : ℕ}
    (hR : R.rank ≤ n) : R.fromCompletion.rank ≤ n := by
  rw [R.fromCompletion_unique ((ContinuousLinearMap.id 𝕜 F).fromCompletion ∘L R.completion)
    fun _ ↦ by simp]
  exact (LinearMap.rank_comp_le_right _ _).trans (rank_completion_le_of_le hR)

/-- Over a complete scalar field, every bounded linear map `R'` of rank at most `n` between the
completions can be approximated within any `ε > 0` in operator norm by the completion of a bounded
linear map `R : E →L[𝕜] F` of rank at most `n`. -/
theorem exists_rank_le_norm_completion_sub_lt
    {R' : Completion E →L[𝕜] Completion F} {n : ℕ} (hR' : R'.rank ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : E →L[𝕜] F, R.rank ≤ n ∧ ‖R.completion - R'‖ < ε := by
  let W : Submodule 𝕜 (Completion F) := LinearMap.range (R' : Completion E →ₗ[𝕜] Completion F)
  have : FiniteDimensional 𝕜 W :=
    Module.rank_lt_aleph0_iff.mp (hR'.trans_lt Cardinal.natCast_lt_aleph0)
  let R'₀ : Completion E →L[𝕜] W := R'.codRestrict W (LinearMap.mem_range_self _)
  have hdense : DenseRange (Completion.toComplL : F →L[𝕜] Completion F) :=
    Completion.denseRange_coe
  obtain ⟨L, hL⟩ := Metric.denseRange_iff.mp (denseRange_comp hdense) W.subtypeL
    (ε / (‖R'‖ + 1)) (div_pos hε (by positivity))
  let R : E →L[𝕜] F := L ∘L R'₀ ∘L (Completion.toComplL : E →L[𝕜] Completion E)
  have hR_rank : R.rank ≤ n :=
    (LinearMap.rank_comp_le_left _ _).trans ((LinearMap.rank_le_domain L.toLinearMap).trans hR')
  have hR_compl : R.completion = ((Completion.toComplL : F →L[𝕜] Completion F) ∘L L) ∘L R'₀ := by
    ext x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq R.completion.continuous (by fun_prop)
    | ih x => simp [R]
  have hR'_eq : R' = W.subtypeL ∘L R'₀ := by
    ext x
    simp [R'₀]
  have hR'₀ : ‖R'₀‖ ≤ ‖R'‖ := opNorm_le_bound _ (norm_nonneg _) fun x ↦ R'.le_opNorm x
  refine ⟨R, hR_rank, ?_⟩
  rw [hR_compl, hR'_eq, ← sub_comp]
  calc ‖((Completion.toComplL : F →L[𝕜] Completion F) ∘L L - W.subtypeL) ∘L R'₀‖
      ≤ ‖(Completion.toComplL : F →L[𝕜] Completion F) ∘L L - W.subtypeL‖ * ‖R'₀‖ :=
        opNorm_comp_le _ _
    _ ≤ (ε / (‖R'‖ + 1)) * ‖R'‖ := by
        rw [dist_comm, dist_eq_norm _ W.subtypeL] at hL
        gcongr
    _ < (ε / (‖R'‖ + 1)) * (‖R'‖ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by positivity))
    _ = ε := div_mul_cancel₀ ε (by positivity)

end ContinuousLinearMap

namespace LinearIsometry

/-- If a linear isometry `f : E →ₛₗᵢ[σ₁₂] F` into a complete normed module has dense range, then its
extension `f.fromCompletion : Completion E →ₛₗᵢ[σ₁₂] F` is surjective. -/
theorem fromCompletion_surjective_of_denseRange {R R₂ E F : Type*}
    [Semiring R] [Semiring R₂] [SeminormedAddCommGroup E] [Module R E]
    [UniformContinuousConstSMul R E] [NormedAddCommGroup F] [Module R₂ F]
    [PseudoMetricSpace R₂] [CompleteSpace F] [IsBoundedSMul R₂ F] {σ₁₂ : R →+* R₂}
    (f : E →ₛₗᵢ[σ₁₂] F) (hf : DenseRange f) : Function.Surjective f.fromCompletion := by
  rw [← Set.range_eq_univ, ← Set.univ_subset_iff, ← hf.closure_eq]
  exact closure_minimal (by rintro _ ⟨x, rfl⟩; exact ⟨x, f.fromCompletion_apply_coe x⟩)
    f.fromCompletion.isometry.isUniformInducing.isComplete_range.isClosed

end LinearIsometry

namespace LinearIsometryEquiv

variable {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂] {σ₁₂ : 𝕜 →+* 𝕜₂}
  {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- Extend a linear isometric equivalence `e : E ≃ₛₗᵢ[σ₁₂] F` to a linear isometric equivalence
between the completions of `E` and `F`. -/
noncomputable def completion (e : E ≃ₛₗᵢ[σ₁₂] F) : Completion E ≃ₛₗᵢ[σ₁₂] Completion F :=
  e.toLinearEquiv.extendOfIsometry Completion.toComplₗᵢ.toLinearMap
    Completion.toComplₗᵢ.toLinearMap Completion.denseRange_coe Completion.denseRange_coe
    fun x ↦ by simp

/-- On `E`, the extension of `e` to the completions is `e`. -/
@[simp]
theorem completion_apply_coe (e : E ≃ₛₗᵢ[σ₁₂] F) (x : E) : e.completion x = e x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

/-- On `F`, the inverse of the extension of `e` to the completions is `e.symm`. -/
theorem completion_symm_apply_coe (e : E ≃ₛₗᵢ[σ₁₂] F) (y : F) :
    e.completion.symm y = e.symm y :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ y

/-- The extension of `e` to the completions is `UniformSpace.Completion.map e`. -/
@[simp low]
theorem coe_completion (e : E ≃ₛₗᵢ[σ₁₂] F) : ⇑e.completion = Completion.map e :=
  Completion.ext e.completion.continuous Completion.continuous_map fun x ↦ by
    rw [completion_apply_coe, Completion.map_coe e.isometry.uniformContinuous]

/-- The inverse of the extension of `e` to the completions is the extension of `e.symm`. -/
@[simp]
theorem completion_symm (e : E ≃ₛₗᵢ[σ₁₂] F) : e.completion.symm = e.symm.completion := by
  ext y
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq e.completion.symm.continuous e.symm.completion.continuous
  | ih y => rw [completion_symm_apply_coe, completion_apply_coe]

variable (𝕜 E) in
/-- The extension of the identity to the completion is the identity. -/
@[simp]
theorem completion_refl :
    (LinearIsometryEquiv.refl 𝕜 E).completion = LinearIsometryEquiv.refl 𝕜 (Completion E) := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (LinearIsometryEquiv.refl 𝕜 E).completion.continuous continuous_id
  | ih x => simp

/-- Extending a composite of linear isometric equivalences to the completions is the composite
of their extensions. -/
@[simp]
theorem completion_trans {𝕜₃ G : Type*} [NormedField 𝕜₃] [SeminormedAddCommGroup G]
    [NormedSpace 𝕜₃ G] {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₃₂ : 𝕜₃ →+* 𝕜₂} {σ₁₃ : 𝕜 →+* 𝕜₃}
    {σ₃₁ : 𝕜₃ →+* 𝕜} [RingHomInvPair σ₂₃ σ₃₂] [RingHomInvPair σ₃₂ σ₂₃]
    [RingHomInvPair σ₁₃ σ₃₁] [RingHomInvPair σ₃₁ σ₁₃] [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    [RingHomCompTriple σ₃₂ σ₂₁ σ₃₁] (e : E ≃ₛₗᵢ[σ₁₂] F) (e' : F ≃ₛₗᵢ[σ₂₃] G) :
    (e.trans e').completion = e.completion.trans e'.completion := by
  ext x
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (e.trans e').completion.continuous
      (e.completion.trans e'.completion).continuous
  | ih x => simp

end SeminormedAddCommGroup

section NormedAddCommGroup

variable [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- As a linear isometry, the extension of `e` to the completions is the extension
`LinearIsometry.completion` of `e` viewed as a linear isometry. -/
@[simp]
theorem toLinearIsometry_completion (e : E ≃ₛₗᵢ[σ₁₂] F) :
    e.completion.toLinearIsometry = e.toLinearIsometry.completion := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq e.completion.continuous e.toLinearIsometry.completion.continuous
  | ih x => simp [LinearIsometry.completion_apply_coe]

end NormedAddCommGroup

end LinearIsometryEquiv

namespace LinearIsometry

variable {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂] {σ₁₂ : 𝕜 →+* 𝕜₂}
  {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- A semilinear isometry `f : E →ₛₗᵢ[σ₁₂] F` with dense range extends to a semilinear isometric
equivalence between the completions of `E` and `F`. -/
noncomputable def completionEquivOfDenseRange (f : E →ₛₗᵢ[σ₁₂] F) (hf : DenseRange f) :
    Completion E ≃ₛₗᵢ[σ₁₂] Completion F :=
  LinearIsometryEquiv.ofSurjective f.completion <| by
    have hd : DenseRange f.completion := by
      refine (Completion.denseRange_coe.comp hf (Completion.continuous_coe _)).mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨x, by simp [completion_apply_coe]⟩
    rw [← Set.range_eq_univ, ← hd.closure_range,
      (f.completion.isometry.antilipschitzWith.isClosed_range
        f.completion.isometry.uniformContinuous).closure_eq]

/-- On `E`, the extension of a linear isometry with dense range is the isometry itself. -/
@[simp]
theorem completionEquivOfDenseRange_coe (f : E →ₛₗᵢ[σ₁₂] F) (hf : DenseRange f) (x : E) :
    f.completionEquivOfDenseRange hf x = f x :=
  f.completion_apply_coe x

/-- As a linear isometry, the extension of a linear isometry with dense range is
`LinearIsometry.completion`. -/
@[simp]
theorem toLinearIsometry_completionEquivOfDenseRange (f : E →ₛₗᵢ[σ₁₂] F) (hf : DenseRange f) :
    (f.completionEquivOfDenseRange hf).toLinearIsometry = f.completion :=
  (rfl)

end LinearIsometry

namespace UniformSpace.Completion

variable (𝕜 E : Type*) [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [UniformContinuousConstSMul 𝕜 E]

/-- The canonical linear isometric equivalence between the completion of the separation quotient
of a seminormed module and the completion of the module itself, upgrading
`UniformSpace.Completion.completionSeparationQuotientEquiv`. -/
noncomputable def completionSeparationQuotientₗᵢ :
    Completion (SeparationQuotient E) ≃ₗᵢ[𝕜] Completion E :=
  -- `LinearIsometry.fromCompletion` assumes `[PseudoMetricSpace 𝕜]`; complete `mkCLM` instead.
  (LinearIsometryEquiv.ofSurjective
    (⟨(SeparationQuotient.mkCLM 𝕜 E).toLinearMap, fun x ↦ by simp [SeparationQuotient.norm_mk]⟩ :
      E →ₗᵢ[𝕜] SeparationQuotient E).completion <| by
    rw [LinearIsometry.coe_completion, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
      funext (SeparationQuotient.mkCLM_apply 𝕜 E)]
    have h := (completionSeparationQuotientEquiv E).symm.surjective
    rwa [completionSeparationQuotientEquiv, Equiv.coe_fn_symm_mk] at h).symm

variable {𝕜 E}

@[simp] theorem completionSeparationQuotientₗᵢ_symm_coe (x : E) :
    (completionSeparationQuotientₗᵢ 𝕜 E).symm (x : Completion E) =
      ((SeparationQuotient.mk x : SeparationQuotient E) : Completion (SeparationQuotient E)) := by
  rw [completionSeparationQuotientₗᵢ, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.coe_ofSurjective, LinearIsometry.completion_apply_coe,
    LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, SeparationQuotient.mkCLM_apply]

@[simp] theorem completionSeparationQuotientₗᵢ_coe_mk (x : E) :
    completionSeparationQuotientₗᵢ 𝕜 E
      ((SeparationQuotient.mk x : SeparationQuotient E) : Completion (SeparationQuotient E)) =
      (x : Completion E) :=
  (completionSeparationQuotientₗᵢ 𝕜 E).symm.injective <| by simp

@[simp] theorem toEquiv_completionSeparationQuotientₗᵢ :
    (completionSeparationQuotientₗᵢ 𝕜 E).toEquiv = completionSeparationQuotientEquiv E :=
  Equiv.ext <| congr_fun <| Completion.ext (completionSeparationQuotientₗᵢ 𝕜 E).continuous
    uniformContinuous_completionSeparationQuotientEquiv.continuous <|
    SeparationQuotient.surjective_mk.forall.2 fun _ ↦ by
      simp [completionSeparationQuotientEquiv,
        extension_coe (SeparationQuotient.uniformContinuous_lift' _),
        SeparationQuotient.lift'_mk (uniformContinuous_coe E)]

@[simp] theorem completionSeparationQuotientₗᵢ_symm_smul {A : Type*} [SMul A E]
    [UniformContinuousConstSMul A E] (a : A) (u : Completion E) :
    (completionSeparationQuotientₗᵢ 𝕜 E).symm (a • u) =
      a • (completionSeparationQuotientₗᵢ 𝕜 E).symm u := by
  rw [completionSeparationQuotientₗᵢ, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.coe_ofSurjective, ← LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.toContinuousLinearMap_completion]
  exact ContinuousLinearMap.completion_smul _ (fun x ↦ by simp [SeparationQuotient.mk_smul]) u

@[simp] theorem completionSeparationQuotientₗᵢ_smul {A : Type*} [SMul A E]
    [UniformContinuousConstSMul A E] (a : A) (u : Completion (SeparationQuotient E)) :
    completionSeparationQuotientₗᵢ 𝕜 E (a • u) = a • completionSeparationQuotientₗᵢ 𝕜 E u :=
  (completionSeparationQuotientₗᵢ 𝕜 E).symm.injective <| by simp

end UniformSpace.Completion

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ E F : Type*} [NormedField 𝕜] [NormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜₂ F] [CompleteSpace F]

/-- The canonical linear isometry from the kernel of a semilinear map into the kernel of its
extension to the completion. -/
noncomputable def kerToCompletion (f : E →SL[σ] F) :
    f.ker →ₗᵢ[𝕜] f.fromCompletion.ker := by
  exact ((Completion.toComplₗᵢ : E →ₗᵢ[𝕜] Completion E).comp f.ker.subtypeₗᵢ).codRestrict
    f.fromCompletion.ker (fun x ↦ by
      simpa only [LinearIsometry.coe_comp, Function.comp_apply, Completion.coe_toComplₗᵢ,
        Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, fromCompletion_apply_coe] using x.property)

/-- The kernel linear isometry is induced by completion coercion on underlying vectors. -/
@[simp]
theorem coe_kerToCompletion (f : E →SL[σ] F) (x : f.ker) :
    (f.kerToCompletion x : Completion E) = (x : E) := by
  simp only [kerToCompletion, LinearIsometry.coe_codRestrict_apply, LinearIsometry.coe_comp,
    Function.comp_apply, Completion.coe_toComplₗᵢ, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply]

/-- Uniformly bounded lifts on the range imply that the original kernel is dense in the
kernel of the extension to the completion. This also holds over trivially normed fields,
where a continuous semilinear map need not be Lipschitz. -/
theorem denseRange_kerToCompletion (f : E →SL[σ] F)
    (h : ∃ C : ℝ, ∀ y ∈ Set.range f, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖) :
    DenseRange f.kerToCompletion := by
  obtain ⟨C, hC⟩ := h
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε' : 0 < ε / (2 * (|C| + 1)) := by positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    f.fromCompletion.continuous.continuousAt _ hε'
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt (x : Completion E)
    (lt_min hδ (half_pos hε))
  have hx : f.fromCompletion x = 0 := LinearMap.mem_ker.mp x.property
  have hfy : ‖f y‖ < ε / (2 * (|C| + 1)) := by
    have hyδ : dist (y : Completion E) x < δ := by
      simpa only [dist_comm] using lt_of_lt_of_le hy (min_le_left _ _)
    have hfy' := hd hyδ
    rw [fromCompletion_apply_coe, hx, dist_zero_right] at hfy'
    exact hfy'
  obtain ⟨z, hz, hzn⟩ := hC (f y) ⟨y, rfl⟩
  have hzε : ‖z‖ < ε / 2 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (|C| + 1))).mp hfy
    have hzn' := hzn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (f y)))
    nlinarith [norm_nonneg (f y)]
  refine ⟨f.kerToCompletion ⟨y - z, by simp [hz]⟩, ⟨_, rfl⟩, ?_⟩
  rw [Subtype.dist_eq, coe_kerToCompletion, dist_eq_norm, Completion.coe_sub]
  calc
    ‖(x : Completion E) - ((y : Completion E) - z)‖ =
        ‖((x : Completion E) - y) + z‖ := by
          congr 1
          abel
    _ ≤ ‖(x : Completion E) - y‖ + ‖(z : Completion E)‖ := norm_add_le _ _
    _ < ε := by
      rw [Completion.norm_coe]
      have hyε : ‖(x : Completion E) - y‖ < ε / 2 := by
        simpa only [dist_eq_norm] using lt_of_lt_of_le hy (min_le_right _ _)
      linarith

section KernelEquiv

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The embedding of `X` into the kernel of `f.fromCompletion` obtained by composing `e`
with `kerToCompletion`. -/
noncomputable def kerToCompletionOfEquiv (f : E →SL[σ] F) (e : X ≃ₗᵢ[𝕜] f.ker) :
    X →ₗᵢ[𝕜] f.fromCompletion.ker := f.kerToCompletion.comp e.toLinearIsometry

/-- On underlying vectors the transported kernel embedding is completion coercion. -/
@[simp]
theorem coe_kerToCompletionOfEquiv (f : E →SL[σ] F) (e : X ≃ₗᵢ[𝕜] f.ker) (x : X) :
    (f.kerToCompletionOfEquiv e x : Completion E) = (e x : E) := by
  rw [kerToCompletionOfEquiv, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, coe_kerToCompletion]

/-- Uniformly bounded lifts make the kernel embedding dense after an isometric identification. -/
theorem denseRange_kerToCompletionOfEquiv (f : E →SL[σ] F) (e : X ≃ₗᵢ[𝕜] f.ker)
    (h : ∃ C : ℝ, ∀ y ∈ Set.range f, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖) :
    DenseRange (f.kerToCompletionOfEquiv e) := by
  rw [kerToCompletionOfEquiv, LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry]
  exact (f.denseRange_kerToCompletion h).comp e.surjective.denseRange f.kerToCompletion.continuous

/-- When lifts from the range are uniformly bounded, the completion of a space isometrically
equivalent to the kernel identifies with the kernel of the extended map. -/
noncomputable def kerCompletionEquiv (f : E →SL[σ] F) (e : X ≃ₗᵢ[𝕜] f.ker)
    (h : ∃ C : ℝ, ∀ y ∈ Set.range f, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖) :
    Completion X ≃ₗᵢ[𝕜] f.fromCompletion.ker :=
  LinearIsometryEquiv.ofSurjective (f.kerToCompletionOfEquiv e).fromCompletion
    ((f.kerToCompletionOfEquiv e).fromCompletion_surjective_of_denseRange
      (f.denseRange_kerToCompletionOfEquiv e h))

/-- On the original space the kernel completion equivalence is the transported embedding. -/
@[simp]
theorem kerCompletionEquiv_coe (f : E →SL[σ] F) (e : X ≃ₗᵢ[𝕜] f.ker)
    (h : ∃ C : ℝ, ∀ y ∈ Set.range f, ∃ x, f x = y ∧ ‖x‖ ≤ C * ‖y‖) (x : X) :
    f.kerCompletionEquiv e h (x : Completion X) = f.kerToCompletionOfEquiv e x := by
  rw [kerCompletionEquiv, LinearIsometryEquiv.coe_ofSurjective,
    LinearIsometry.fromCompletion_apply_coe]

end KernelEquiv

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A pointwise inverse norm bound survives extension of a continuous linear equivalence
to the completions. -/
theorem norm_completion_symm_apply_le (e : E ≃L[𝕜] F) {C : ℝ}
    (h : ∀ y, ‖e.symm y‖ ≤ C * ‖y‖) (y : Completion F) : ‖e.completion.symm y‖ ≤ C * ‖y‖ := by
  rw [completion_symm, coe_completion]
  exact e.symm.toContinuousLinearMap.norm_completion_apply_le h y

end ContinuousLinearEquiv
