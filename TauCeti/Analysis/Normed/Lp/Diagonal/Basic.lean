/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Bounded diagonal operators on sequence spaces

A bounded scalar family defines coordinatewise multiplication on `lp` for every exponent
`1 ≤ p ≤ ∞`. The operator norm is the supremum of the coefficient norms, and the operator is
injective exactly when no coefficient vanishes. Finite coordinate truncations have rank at most
the number of retained coordinates, the retained coefficients bound their operator norm, and
the discarded coefficients bound their error in operator norm. These estimates provide
finite-rank approximations of diagonal operators. Conversely, on the span of finitely many
coordinate vectors whose coefficients have norm at least `c > 0`, a diagonal operator has a left
inverse of norm at most `c⁻¹` (`lp.exists_comp_diagonalCLM_comp_subtypeL_eq_id`). A diagonal
operator has finite rank exactly when only finitely many of its coefficients are nonzero
(`lp.hasFiniteRange_diagonalCLM_iff`). Over a locally compact scalar field, coefficients tending
to zero along the cofinite filter give a compact diagonal operator. Over `RCLike 𝕜`, every
antitone `ℕ → ℝ≥0` sequence defines a nonnegative bounded sequence (`lp.ofAntitone`), whose
diagonal operator is injective exactly when no term vanishes.

The construction uses Mathlib's `lp.mapCLM` for uniformly bounded families of operators.
-/

public section

open scoped lp ENNReal NNReal Topology
open Filter

namespace lp

section Multiplier

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinatewise multiplication by a bounded scalar family on `lp`. -/
noncomputable def diagonalCLM (d : ℓ^∞(ι, 𝕜)) : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) :=
  mapCLM p (fun i ↦ d i • ContinuousLinearMap.id 𝕜 𝕜) (norm_nonneg d)
    (fun i ↦ by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact norm_apply_le_norm ENNReal.top_ne_zero d i)

/-- The coordinates of a diagonal operator are the coefficientwise products. -/
@[simp]
theorem diagonalCLM_apply (d : ℓ^∞(ι, 𝕜)) (x : ℓ^p(ι, 𝕜)) (i : ι) :
    diagonalCLM d x i = d i * x i := by
  simp [diagonalCLM]

/-- Subtracting a diagonal operator from a scalar multiple of the identity multiplies the `i`-th
coordinate by `c - d i`. -/
theorem algebraMap_sub_diagonalCLM_apply (d : ℓ^∞(ι, 𝕜)) (c : 𝕜) (x : ℓ^p(ι, 𝕜)) (i : ι) :
    ((algebraMap 𝕜 (ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜)) c - diagonalCLM (p := p) d) x) i =
      (c - d i) * x i := by
  simp only [sub_apply, ContinuousLinearMap.algebraMap_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, diagonalCLM_apply]
  ring

/-- Diagonal operators act diagonally on the coordinate vectors. -/
@[simp]
theorem diagonalCLM_single [DecidableEq ι] (d : ℓ^∞(ι, 𝕜)) (i : ι) (a : 𝕜) :
    diagonalCLM d (lp.single p i a) = lp.single p i (d i * a) := by
  simp [diagonalCLM]

/-- The operator norm of a diagonal multiplier equals the supremum norm of its coefficients. -/
@[simp]
theorem norm_diagonalCLM (d : ℓ^∞(ι, 𝕜)) : ‖diagonalCLM (p := p) d‖ = ‖d‖ := by
  refine le_antisymm (norm_mapCLM_le _ _ _ _) ?_
  refine norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_
  have h : _ ≤ ‖diagonalCLM (p := p) d‖ := norm_le_norm_mapCLM (p := p) _ _ _ i
  rwa [norm_smul, ContinuousLinearMap.norm_id, mul_one] at h

/-- The diagonal multiplier with all coefficients zero is zero. -/
@[simp]
theorem diagonalCLM_zero : diagonalCLM (p := p) (0 : ℓ^∞(ι, 𝕜)) = 0 := by
  ext x i
  simp

/-- Adding coefficient families adds their diagonal multipliers. -/
@[simp]
theorem diagonalCLM_add (d e : ℓ^∞(ι, 𝕜)) :
    diagonalCLM (p := p) (d + e) = diagonalCLM d + diagonalCLM e := by
  ext x i
  simp [add_mul]

/-- Scaling a coefficient family scales its diagonal multiplier. -/
@[simp]
theorem diagonalCLM_smul (a : 𝕜) (d : ℓ^∞(ι, 𝕜)) :
    diagonalCLM (p := p) (a • d) = a • diagonalCLM d := by
  ext x i
  simp [mul_assoc]

/-- The constant-one coefficient family gives the identity operator. -/
@[simp]
theorem diagonalCLM_one :
    diagonalCLM (p := p) (1 : ℓ^∞(ι, 𝕜)) = ContinuousLinearMap.id 𝕜 ℓ^p(ι, 𝕜) := by
  ext x i
  simp

/-- Multiplying coefficient families composes their diagonal multipliers. -/
theorem diagonalCLM_mul (d e : ℓ^∞(ι, 𝕜)) :
    diagonalCLM (p := p) (d * e) = (diagonalCLM d).comp (diagonalCLM e) := by
  ext x i
  simp [mul_assoc]

/-- A diagonal operator is injective exactly when none of its coefficients vanishes. -/
theorem injective_diagonalCLM_iff (d : ℓ^∞(ι, 𝕜)) :
    Function.Injective (diagonalCLM (p := p) d) ↔ ∀ i, d i ≠ 0 := by
  classical
  refine ⟨fun h i hi ↦ ?_, fun hd ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_⟩
  · -- The coordinate vector at a vanishing coefficient is sent to `0`.
    have h0 : lp.single p i (1 : 𝕜) = 0 := h (by simp [hi])
    simpa using congr_arg (· i) h0
  · ext i
    simpa [hd i] using congr_arg (· i) hx

variable [DecidableEq ι]

/-- Retain the coefficients of a diagonal operator on a finite set of coordinates. -/
noncomputable def diagonalTruncation (d : ℓ^∞(ι, 𝕜)) (s : Finset ι) :
    ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) :=
  ∑ i ∈ s, (d i • singleContinuousLinearMap 𝕜 (fun _ : ι ↦ 𝕜) p i).comp
    (evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i)

/-- A finite diagonal truncation is a sum of scalar multiples of coordinate vectors. -/
theorem diagonalTruncation_apply_eq_sum_single (d : ℓ^∞(ι, 𝕜)) (s : Finset ι)
    (x : ℓ^p(ι, 𝕜)) :
    diagonalTruncation d s x = ∑ i ∈ s, (d i * x i) • lp.single p i 1 := by
  rw [diagonalTruncation, sum_apply]
  simp [singleContinuousLinearMap_apply, ← lp.single_smul]

/-- A finite diagonal truncation is the original multiplier on the retained coordinates
and zero elsewhere. -/
@[simp]
theorem diagonalTruncation_apply (d : ℓ^∞(ι, 𝕜)) (s : Finset ι)
    (x : ℓ^p(ι, 𝕜)) (i : ι) :
    diagonalTruncation d s x i = if i ∈ s then d i * x i else 0 := by
  rw [← evalCLM_apply (𝕜 := 𝕜) i (diagonalTruncation d s x),
    diagonalTruncation_apply_eq_sum_single, map_sum]
  simp [lp.single_apply, Pi.single_apply]

/-- Retaining no coordinates gives the zero operator. -/
@[simp]
theorem diagonalTruncation_empty (d : ℓ^∞(ι, 𝕜)) :
    diagonalTruncation (p := p) d ∅ = 0 := by
  simp [diagonalTruncation]

/-- A finite diagonal truncation retains exactly the coordinate vectors in its finite set. -/
@[simp]
theorem diagonalTruncation_single (d : ℓ^∞(ι, 𝕜)) (s : Finset ι) (i : ι) (a : 𝕜) :
    diagonalTruncation d s (lp.single p i a) =
      if i ∈ s then lp.single p i (d i * a) else 0 := by
  ext j
  by_cases h : j = i
  · subst j; by_cases hi : i ∈ s <;> simp [hi]
  · by_cases hi : i ∈ s <;> simp [hi, lp.single_apply, h]

/-- A finite coordinate truncation of a diagonal operator is the diagonal operator of the finitely
supported coefficient family `∑ i ∈ s, lp.single ∞ i (d i)`. -/
theorem diagonalTruncation_eq_diagonalCLM (d : ℓ^∞(ι, 𝕜)) (s : Finset ι) :
    diagonalTruncation (p := p) d s = diagonalCLM (p := p) (∑ i ∈ s, lp.single ∞ i (d i)) := by
  ext x j
  simp only [diagonalTruncation_apply, diagonalCLM_apply, FunLike.coe_sum, lp.coeFn_single,
    Finset.sum_apply, Finset.sum_pi_single, ite_mul, zero_mul]

/-- A finite diagonal truncation has rank at most the number of retained coordinates. -/
theorem rank_diagonalTruncation_le (d : ℓ^∞(ι, 𝕜)) (s : Finset ι) :
    (diagonalTruncation (p := p) d s).rank ≤ s.card := by
  classical
  let v : ι → ℓ^p(ι, 𝕜) := fun i ↦ lp.single p i 1
  have hrange : LinearMap.range (diagonalTruncation (p := p) d s).toLinearMap ≤
      Submodule.span 𝕜 (v '' (s : Set ι)) := by
    rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [diagonalTruncation_apply_eq_sum_single]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hi, rfl⟩)
  calc
    _ ≤ Module.rank 𝕜 (Submodule.span 𝕜 (v '' (s : Set ι))) := Submodule.rank_mono hrange
    _ ≤ s.card := by
      rw [← Finset.coe_image]
      exact (rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le)

/-- Retaining the first `n` coordinates gives an operator of rank at most `n`. -/
theorem rank_diagonalTruncation_range_le (d : ℓ^∞(ℕ, 𝕜)) (n : ℕ) :
    (diagonalTruncation (p := p) d (Finset.range n)).rank ≤ n := by
  simpa using rank_diagonalTruncation_le (p := p) d (Finset.range n)

omit [DecidableEq ι] in
/-- A diagonal operator has finite rank exactly when only finitely many of its coefficients are
nonzero. -/
theorem hasFiniteRange_diagonalCLM_iff (d : ℓ^∞(ι, 𝕜)) :
    (diagonalCLM (p := p) d : ℓ^p(ι, 𝕜) →ₗ[𝕜] ℓ^p(ι, 𝕜)).HasFiniteRange ↔
      {i | d i ≠ 0}.Finite := by
  classical
  refine ⟨fun h ↦ Set.not_infinite.mp fun hinf ↦ ?_, fun h ↦ ?_⟩
  · have : Module.Finite 𝕜 (LinearMap.range
        (diagonalCLM (p := p) d : ℓ^p(ι, 𝕜) →ₗ[𝕜] ℓ^p(ι, 𝕜))) := Module.Finite.iff_fg.mpr h
    have : Infinite {i | d i ≠ 0} := hinf.to_subtype
    -- The coordinate vectors at the nonzero coefficients are linearly independent in the range.
    let v : {i | d i ≠ 0} → LinearMap.range
        (diagonalCLM (p := p) d : ℓ^p(ι, 𝕜) →ₗ[𝕜] ℓ^p(ι, 𝕜)) := fun i ↦
      ⟨lp.single p i 1, lp.single p i (d i)⁻¹, by simp [mul_inv_cancel₀ i.property]⟩
    exact Module.Finite.not_linearIndependent_of_infinite v <| LinearIndependent.of_comp
      (Submodule.subtype _) (linearIndependent_single_one.comp _ Subtype.val_injective)
  · -- The operator is its truncation to the finitely many nonzero coefficients.
    have heq : diagonalCLM (p := p) d = diagonalTruncation d h.toFinset := by
      ext x i
      by_cases hi : d i = 0 <;> simp [hi]
    rw [heq]
    exact Module.Finite.iff_fg.mp <| Module.rank_lt_aleph0_iff.mp <|
      (rank_diagonalTruncation_le d h.toFinset).trans_lt Cardinal.natCast_lt_aleph0

/-- For finite exponent `1 ≤ p < ∞`, the finite coordinate truncations of any bounded diagonal
operator converge to it pointwise along the filter of finite sets. -/
theorem tendsto_diagonalTruncation_apply (hp : p ≠ ∞) (d : ℓ^∞(ι, 𝕜)) (x : ℓ^p(ι, 𝕜)) :
    Tendsto (fun s ↦ diagonalTruncation (p := p) d s x) atTop (𝓝 (diagonalCLM (p := p) d x)) := by
  refine Tendsto.congr (fun s ↦ ?_) (lp.hasSum_single hp (diagonalCLM (p := p) d x))
  rw [diagonalTruncation_apply_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [← lp.single_smul]

/-- A bound on the discarded coefficients bounds the operator-norm truncation error. -/
theorem norm_diagonalCLM_sub_diagonalTruncation_le (d : ℓ^∞(ι, 𝕜)) (s : Finset ι)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i ∉ s, ‖d i‖ ≤ C) :
    ‖diagonalCLM (p := p) d - diagonalTruncation d s‖ ≤ C := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  calc
    ‖(diagonalCLM (p := p) d - diagonalTruncation (p := p) d s) x‖ ≤
        ‖(C : ℝ) • lp.toNorm x‖ := by
      refine norm_mono hp fun i ↦ ?_
      by_cases hi : i ∈ s
      · simpa [hi] using norm_nonneg (((C : ℝ) • lp.toNorm x) i)
      · simpa [hi, norm_mul, abs_of_nonneg hC] using
          mul_le_mul_of_nonneg_right (hd i hi) (norm_nonneg (x i))
    _ = C * ‖x‖ := by simp [norm_smul, abs_of_nonneg hC, norm_toNorm]

/-- For decreasing coefficient magnitudes, the first discarded coefficient bounds the error. -/
theorem nnnorm_diagonalCLM_sub_diagonalTruncation_range_le (d : ℓ^∞(ℕ, 𝕜))
    (hd : Antitone fun i ↦ ‖d i‖) (n : ℕ) :
    ‖diagonalCLM (p := p) d - diagonalTruncation d (Finset.range n)‖₊ ≤ ‖d n‖₊ := by
  exact_mod_cast norm_diagonalCLM_sub_diagonalTruncation_le (p := p) d (Finset.range n)
    (norm_nonneg _) (fun i hi ↦ hd (by simpa using hi))

/-- A finite diagonal truncation is bounded by any bound on its retained coefficients. -/
theorem norm_diagonalTruncation_le (d : ℓ^∞(ι, 𝕜)) (s : Finset ι) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i ∈ s, ‖d i‖ ≤ C) : ‖diagonalTruncation (p := p) d s‖ ≤ C := by
  rw [diagonalTruncation_eq_diagonalCLM, norm_diagonalCLM]
  refine norm_le_of_forall_le hC fun i ↦ ?_
  rw [← evalCLM_apply (𝕜 := 𝕜) i, map_sum]
  by_cases hi : i ∈ s <;> simp [lp.single_apply, Pi.single_apply, hi, hd i, hC]

omit [DecidableEq ι] in
/-- **Left inverse on a coordinate subspace.** If the coefficients of a diagonal operator have
norm at least `c > 0` on a finite set `s` of coordinates, then on the span `M` of the coordinate
vectors indexed by `s`, a subspace of rank `#s`, the diagonal operator has a left inverse
`B : ℓᵖ → M` with `c ‖B‖ ≤ 1`. -/
theorem exists_comp_diagonalCLM_comp_subtypeL_eq_id (d : ℓ^∞(ι, 𝕜)) (s : Finset ι) {c : ℝ≥0}
    (hc : 0 < c) (hd : ∀ i ∈ s, c ≤ ‖d i‖₊) :
    ∃ (M : Submodule 𝕜 ℓ^p(ι, 𝕜)) (B : ℓ^p(ι, 𝕜) →L[𝕜] M), Module.rank 𝕜 M = s.card ∧
      c * ‖B‖₊ ≤ 1 ∧ B ∘L diagonalCLM d ∘L M.subtypeL = ContinuousLinearMap.id 𝕜 M := by
  classical
  let v : s → ℓ^p(ι, 𝕜) := fun i ↦ lp.single p (i : ι) 1
  have hv : LinearIndependent 𝕜 v :=
    (linearIndependent_single_one (p := p) (𝕜 := 𝕜)).comp _ Subtype.val_injective
  let M := Submodule.span 𝕜 (Set.range v)
  -- The coefficients `e` invert those of `d` on `s`, and truncating to `s` lands in `M`.
  let e : ℓ^∞(ι, 𝕜) := ∑ i ∈ s, lp.single ∞ i (d i)⁻¹
  have he (i : ι) (hi : i ∈ s) : e i = (d i)⁻¹ := by
    rw [← evalCLM_apply (𝕜 := 𝕜) i e, map_sum]
    simp [lp.single_apply, Pi.single_apply, hi]
  have hrange (x : ℓ^p(ι, 𝕜)) : diagonalTruncation e s x ∈ M := by
    rw [diagonalTruncation_apply_eq_sum_single]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  let B : ℓ^p(ι, 𝕜) →L[𝕜] M := (diagonalTruncation e s).codRestrict M hrange
  have : FiniteDimensional 𝕜 M := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  refine ⟨M, B, ?_, ?_, ?_⟩
  · rw [← Module.finrank_eq_rank, finrank_span_eq_card hv, Fintype.card_coe]
  · have hc' : (0 : ℝ) < c := hc
    have he_le : ‖diagonalTruncation (p := p) e s‖ ≤ (c : ℝ)⁻¹ :=
      norm_diagonalTruncation_le e s (by positivity) fun i hi ↦ by
        rw [he i hi, norm_inv]
        exact inv_anti₀ hc' (by exact_mod_cast hd i hi)
    have hB : ‖B‖ ≤ (c : ℝ)⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
        rw [← Submodule.norm_coe, ContinuousLinearMap.coe_codRestrict_apply]
        exact ((diagonalTruncation (p := p) e s).le_opNorm x).trans (by gcongr)
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
    calc
      (c : ℝ) * ‖B‖ ≤ c * (c : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hc'.ne'
  · ext x i
    obtain ⟨x, hx⟩ := x
    by_cases hi : i ∈ s
    · have hdi : d i ≠ 0 := fun h ↦ by simpa [h] using hc.trans_le (hd i hi)
      simp [B, hi, he i hi, inv_mul_cancel_left₀ hdi]
    · have hx0 : x i = 0 := apply_eq_zero_of_mem_span_single (fun j : s ↦ (j : ι)) hx
        (by simpa using hi)
      simp [B, hi, hx0]

/-- When the coefficient norms of a bounded diagonal multiplier tend to zero along the cofinite
filter, its finite coordinate truncations converge to it in operator norm. -/
theorem tendsto_diagonalTruncation (d : ℓ^∞(ι, 𝕜))
    (hd : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0)) :
    Tendsto (diagonalTruncation (p := p) d) atTop (𝓝 (diagonalCLM (p := p) d)) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hs : {i | ¬‖d i‖ < ε / 2}.Finite :=
    eventually_cofinite.mp (hd.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨hs.toFinset, fun s hsub ↦ ?_⟩
  rw [dist_eq_norm']
  refine (norm_diagonalCLM_sub_diagonalTruncation_le d s (half_pos hε).le fun i hi ↦ ?_).trans_lt
    (half_lt_self hε)
  exact le_of_lt (by by_contra h; exact hi (hsub (hs.mem_toFinset.2 h)))

/-- When the coefficient norms of a sequence-space diagonal multiplier tend to zero, its finite
coordinate truncations along `Finset.range n` converge to it in operator norm. -/
theorem tendsto_diagonalTruncation_range (d : ℓ^∞(ℕ, 𝕜))
    (hd : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ diagonalTruncation (p := p) d (Finset.range n)) atTop
      (𝓝 (diagonalCLM (p := p) d)) :=
  (tendsto_diagonalTruncation d (Nat.cofinite_eq_atTop ▸ hd)).comp tendsto_finset_range

omit [DecidableEq ι] in
/-- A diagonal multiplier is compact if its coefficient norms tend to zero along cofinite. -/
theorem isCompactOperator_diagonalCLM [LocallyCompactSpace 𝕜]
    (d : ℓ^∞(ι, 𝕜)) (hd : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0)) :
    IsCompactOperator (diagonalCLM (p := p) d) := by
  classical
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  exact isCompactOperator_of_tendsto (tendsto_diagonalTruncation d hd)
    (Eventually.of_forall fun s ↦
      ContinuousLinearMap.isCompactOperator_of_rank_le (rank_diagonalTruncation_le (p := p) d s))

end Multiplier

/-- An antitone `ℝ≥0`-valued sequence defines a bounded scalar sequence in `ℓ^∞(ℕ, 𝕜)`, bounded
above by `c 0`. -/
noncomputable def ofAntitone (𝕜 : Type*) [RCLike 𝕜] {c : ℕ → ℝ≥0} (hc : Antitone c) : ℓ^∞(ℕ, 𝕜) :=
  ⟨fun n ↦ ((c n : ℝ) : 𝕜), memℓp_infty ⟨c 0, by rintro _ ⟨n, rfl⟩; simpa using hc n.zero_le⟩⟩

/-- Applying `lp.ofAntitone` casts the `n`-th nonnegative real entry into `𝕜`. -/
@[simp]
theorem ofAntitone_apply (𝕜 : Type*) [RCLike 𝕜] {c : ℕ → ℝ≥0} (hc : Antitone c) (n : ℕ) :
    ofAntitone 𝕜 hc n = ((c n : ℝ) : 𝕜) := (rfl)

/-- The norm of the `n`-th entry of `lp.ofAntitone 𝕜 hc` is `c n`. -/
theorem norm_ofAntitone_apply (𝕜 : Type*) [RCLike 𝕜] {c : ℕ → ℝ≥0} (hc : Antitone c) (n : ℕ) :
    ‖ofAntitone 𝕜 hc n‖ = c n := by
  rw [ofAntitone_apply, RCLike.norm_ofReal, abs_of_nonneg (NNReal.coe_nonneg _)]

/-- The diagonal operator of `lp.ofAntitone 𝕜 hc` is injective exactly when no `c n` vanishes. -/
theorem injective_diagonalCLM_ofAntitone_iff (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ℕ → ℝ≥0} (hc : Antitone c) :
    Function.Injective (diagonalCLM (p := p) (ofAntitone 𝕜 hc)) ↔ ∀ n, c n ≠ 0 := by
  simp [injective_diagonalCLM_iff]

open scoped ComplexOrder in
/-- Every entry of `lp.ofAntitone 𝕜 hc` is nonnegative in the `RCLike` order. -/
theorem ofAntitone_apply_nonneg (𝕜 : Type*) [RCLike 𝕜] {c : ℕ → ℝ≥0} (hc : Antitone c) (n : ℕ) :
    0 ≤ ofAntitone 𝕜 hc n := by simp

end lp

namespace TauCeti

/-- The coefficients `1 / (n + 1)` decrease, so they define the diagonal sequence
`lp.ofAntitone 𝕜 TauCeti.antitone_one_div_add_one`. -/
theorem antitone_one_div_add_one : Antitone fun n : ℕ ↦ (1 / (n + 1) : ℝ≥0) := fun _ _ h ↦ by
  dsimp only
  gcongr

end TauCeti
