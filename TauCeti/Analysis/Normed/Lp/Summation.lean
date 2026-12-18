/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Summation operators out of scalar `ℓ¹` and `ℓ^q` spaces

Given a complete normed space `E` and any family `v : ι → E` whose norms are bounded above,
`TauCeti.lpOneSummation 𝕜 v hv : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E` sums `α ↦ ∑' i, α i • v i`
by composing `lp.tsumCLM` with `lp.mapCLM` of `ContinuousLinearMap.toSpanSingleton 𝕜 (v i)`. By
the coordinate extensionality and `ℓ¹` operator-norm formulas in `TauCeti.Analysis.Normed.Lp.Basic`,
it is the unique bounded linear map sending each unit coordinate vector `lp.single 1 i 1` to `v i`
(`ContinuousLinearMap.eq_lpOneSummation_iff`), and its operator norm is `⨆ i, ‖v i‖`
(`TauCeti.norm_lpOneSummation`).

Specializing `v` to the inclusion of the closed unit ball `Metric.closedBall (0 : E) 1` of a
complete normed space `E` produces the canonical summation surjection
`TauCeti.unitBallSummation 𝕜 E : lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1 →L[𝕜] E`,
characterized by its values on unit coordinate vectors
(`ContinuousLinearMap.eq_unitBallSummation_iff`). Over a densely normed field `𝕜`, its underlying
bounded additive homomorphism is a normed quotient map
(`TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation`).

On scalar `ℓ^q`, `1 ≤ q < ∞`, summation is isometric for families that behave like the unit
vector basis of `ℓ^q`: if every finite combination `∑ i ∈ s, a i • v i` in a complete normed
space has norm `(∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)`, then `TauCeti.lpSummation 𝕜 q v hv` is a linear
isometry `ℓ^q(ι, 𝕜) →ₗᵢ[𝕜] E` sending `α` to `∑' i, α i • v i`, and over a complete scalar field
its range is the closed linear span of `v` (`TauCeti.range_lpSummation`). After normalization,
independent standard Gaussians in an `Lᵖ` space form such a family for `q = 2`, and, for
`1 ≤ p < q < 2`, independent symmetric `q`-stable variables form one in `Lᵖ`.

## Main definitions and results

* `TauCeti.lpOneSummation`: bounded summation operator `α ↦ ∑' i, α i • v i` on `ℓ¹(ι, 𝕜)`.
* `ContinuousLinearMap.eq_lpOneSummation_iff` and `TauCeti.norm_lpOneSummation`: universal property
  and exact operator norm of `TauCeti.lpOneSummation`.
* `TauCeti.unitBallSummation` and `ContinuousLinearMap.eq_unitBallSummation_iff`: canonical
  summation map from `ℓ¹` on the closed unit ball of `E` and its universal property.
* `TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation`: `TauCeti.unitBallSummation 𝕜 E` is a
  normed quotient map (`NormedAddGroupHom.IsQuotient`) over any densely normed field `𝕜`.
* `TauCeti.lpSummation`, `LinearIsometry.eq_lpSummation_iff` and
  `TauCeti.range_lpSummation`: isometric summation on scalar `ℓ^q`, its universal property and
  its range, with `TauCeti.lpSummation_inj` and `LinearIsometry.comp_lpSummation`;
  `TauCeti.exists_linearIsometry_lp_of_norm_sum_smul` normalizes a family whose finite
  combinations have norm `c * (∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)`.

## References

* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. 51 (1974), §4.
* A. Pietsch, *Operator Ideals*, North-Holland (1980), §C.3.2.
* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press (1987), §2.2 and §2.4.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

section LpOneSummation

/-- **Bounded summation on scalar `ℓ¹`.** For any norm-bounded family `v : ι → E` in a complete
normed space, `lpOneSummation 𝕜 v hv : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E` sends `α` to
`∑' i, α i • v i`. It depends on the bound only through the proposition `hv`. -/
noncomputable def lpOneSummation (𝕜 : Type*) {ι E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E :=
  lp.tsumCLM 𝕜 ι E ∘L
    lp.mapCLM 1 (fun i ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (v i))
      (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ (ContinuousLinearMap.norm_toSpanSingleton (v i)).trans_le (le_ciSup hv i))

variable {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Evaluating `lpOneSummation 𝕜 v hv` at `α` computes the series `∑' i, α i • v i`. -/
@[simp]
theorem lpOneSummation_apply (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (α : lp (fun _ : ι ↦ 𝕜) 1) :
    lpOneSummation 𝕜 v hv α = ∑' i : ι, α i • v i := by
  simp [lpOneSummation]

/-- On a coordinate vector `lp.single 1 i c`, `lpOneSummation 𝕜 v hv` evaluates to `c • v i`. -/
@[simp high] -- Apply before `lpOneSummation_apply` expands the evaluation into a `tsum`.
theorem lpOneSummation_single [DecidableEq ι] (v : ι → E)
    (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) (i : ι) (c : 𝕜) :
    lpOneSummation 𝕜 v hv (lp.single 1 i c) = c • v i := by
  simp only [lpOneSummation, ContinuousLinearMap.comp_apply, lp.mapCLM_single,
    ContinuousLinearMap.toSpanSingleton_apply, lp.tsumCLM_apply]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

/-- For every `α : lp (fun _ : ι ↦ 𝕜) 1`, the family `i ↦ α i • v i` is unconditionally summable to
`lpOneSummation 𝕜 v hv α`. -/
theorem hasSum_lpOneSummation (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (α : lp (fun _ : ι ↦ 𝕜) 1) :
    HasSum (fun i ↦ α i • v i) (lpOneSummation 𝕜 v hv α) := by
  classical
  have h := (lpOneSummation 𝕜 v hv).hasSum_smul_lp_single ENNReal.one_ne_top α
  simpa only [lpOneSummation_single, one_smul] using h

/-- **Universal property of `TauCeti.lpOneSummation`.** A bounded linear map out of scalar `ℓ¹`
equals `TauCeti.lpOneSummation 𝕜 v hv` if and only if it maps each unit coordinate vector
`lp.single 1 i 1` to `v i`. -/
theorem _root_.ContinuousLinearMap.eq_lpOneSummation_iff [DecidableEq ι]
    (U : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E) (v : ι → E)
    (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    U = lpOneSummation 𝕜 v hv ↔ ∀ i : ι, U (lp.single 1 i 1) = v i := by
  refine ⟨fun h i ↦ by simp [h], fun h ↦ U.ext_lp_of_ne_top ENNReal.one_ne_top fun i ↦ ?_⟩
  simp [h i]

/-- Two summation operators on scalar `ℓ¹` agree if and only if their underlying families agree. -/
theorem lpOneSummation_inj {v w : ι → E} (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (hw : BddAbove (Set.range fun i ↦ ‖w i‖)) :
    lpOneSummation 𝕜 v hv = lpOneSummation 𝕜 w hw ↔ v = w := by
  classical
  rw [(lpOneSummation 𝕜 v hv).eq_lpOneSummation_iff, funext_iff]
  simp

/-- Postcomposing `TauCeti.lpOneSummation 𝕜 v hv` with a bounded linear operator `T` into a
complete normed space gives `TauCeti.lpOneSummation 𝕜 (fun i ↦ T (v i)) _`. -/
theorem _root_.ContinuousLinearMap.comp_lpOneSummation
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (hTv : BddAbove (Set.range fun i ↦ ‖T (v i)‖)) :
    T ∘L lpOneSummation 𝕜 v hv = lpOneSummation 𝕜 (fun i ↦ T (v i)) hTv := by
  classical
  rw [(T ∘L lpOneSummation 𝕜 v hv).eq_lpOneSummation_iff]
  intro i
  simp

variable (𝕜) in
/-- The operator norm of `lpOneSummation 𝕜 v hv` is the supremum `⨆ i, ‖v i‖`. -/
theorem norm_lpOneSummation (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    ‖lpOneSummation 𝕜 v hv‖ = ⨆ i : ι, ‖v i‖ := by
  classical
  simpa using (lpOneSummation 𝕜 v hv).norm_eq_ciSup_norm_lp_single

variable (𝕜) in
/-- The nonnegative operator norm of `lpOneSummation 𝕜 v hv` is `⨆ i, ‖v i‖₊`. -/
theorem nnnorm_lpOneSummation (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    ‖lpOneSummation 𝕜 v hv‖₊ = ⨆ i : ι, ‖v i‖₊ := by
  classical
  simpa using (lpOneSummation 𝕜 v hv).nnnorm_eq_ciSup_nnnorm_lp_single

variable (𝕜) in
/-- A uniform bound `0 ≤ C` on `‖v i‖` bounds `‖lpOneSummation 𝕜 v hv‖` by `C`. -/
theorem norm_lpOneSummation_le (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) {C : ℝ}
    (hC : 0 ≤ C) (hvC : ∀ i : ι, ‖v i‖ ≤ C) :
    ‖lpOneSummation 𝕜 v hv‖ ≤ C := by
  rw [norm_lpOneSummation]
  exact Real.iSup_le hvC hC

end LpOneSummation

section LpSummation

variable {𝕜 ι E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {q : ℝ≥0∞}

omit [CompleteSpace E] in
/-- The hypothesis of `TauCeti.lpSummation` forces a finite exponent: for `q = ∞` it would give
the empty combination norm `0 ^ 0 = 1`. -/
private theorem toReal_pos_of_norm_sum_smul_eq [Fact (1 ≤ q)] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    0 < q.toReal := by
  refine ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' fun hq ↦ ?_
  simpa [hq] using hv ∅ 0

/-- If every finite combination `∑ i ∈ s, a i • v i` has norm `(∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)`,
then `i ↦ α i • v i` is summable for every `α : ℓ^q(ι, 𝕜)`. -/
theorem summable_smul_of_norm_sum_smul_eq [Fact (1 ≤ q)] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (α : lp (fun _ : ι ↦ 𝕜) q) : Summable fun i ↦ α i • v i := by
  have hq := toReal_pos_of_norm_sum_smul_eq v hv
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 ((lp.memℓp α).summable hq) (ε ^ q.toReal)
    (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  have h := hs t ht
  have h0 : 0 ≤ ∑ i ∈ t, ‖α i‖ ^ q.toReal := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.norm_of_nonneg h0] at h
  rw [hv t α, ← Real.rpow_rpow_inv hε.le hq.ne', one_div]
  exact Real.rpow_lt_rpow h0 h (inv_pos.2 hq)

/-- **Isometric summation on scalar `ℓ^q`.** If every finite combination `∑ i ∈ s, a i • v i`
of a family `v` in a complete normed space has norm `(∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)`, then
`α ↦ ∑' i, α i • v i` is a linear isometry from `ℓ^q(ι, 𝕜)` into `E`. The hypothesis forces
`q < ∞`. The family `v` need not be the unit vector basis of a sequence space: for `q = 2` it
can consist of normalized independent standard Gaussians in an `Lᵖ` space, and, for
`1 ≤ p < q < 2`, of normalized independent symmetric `q`-stable variables in `Lᵖ`. -/
noncomputable def lpSummation (𝕜 : Type*) {ι E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    lp (fun _ : ι ↦ 𝕜) q →ₗᵢ[𝕜] E where
  toFun α := ∑' i, α i • v i
  map_add' α β := by
    simp only [FunLike.coe_add, Pi.add_apply, add_smul]
    exact (summable_smul_of_norm_sum_smul_eq v hv α).tsum_add
      (summable_smul_of_norm_sum_smul_eq v hv β)
  map_smul' c α := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (summable_smul_of_norm_sum_smul_eq v hv α).tsum_const_smul c
  norm_map' α := by
    have hq := toReal_pos_of_norm_sum_smul_eq v hv
    -- The norms of the partial sums converge both to `‖∑' i, α i • v i‖` and to `‖α‖`.
    have h₁ := ((summable_smul_of_norm_sum_smul_eq v hv α).hasSum).norm
    have h₂ := (lp.hasSum_norm hq α).rpow_const (Or.inr (one_div_nonneg.2 hq.le))
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg α) hq.ne', ← one_div] at h₂
    simp only [hv] at h₁
    exact tendsto_nhds_unique h₁ h₂

variable [Fact (1 ≤ q)]

/-- For every `α : ℓ^q(ι, 𝕜)`, the family `i ↦ α i • v i` sums unconditionally to
`lpSummation 𝕜 q v hv α`. -/
theorem hasSum_lpSummation (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (α : lp (fun _ : ι ↦ 𝕜) q) :
    HasSum (fun i ↦ α i • v i) (lpSummation 𝕜 q v hv α) :=
  (summable_smul_of_norm_sum_smul_eq v hv α).hasSum

/-- Evaluating `lpSummation 𝕜 q v hv` at `α` computes the series `∑' i, α i • v i`. -/
@[simp]
theorem lpSummation_apply (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (α : lp (fun _ : ι ↦ 𝕜) q) :
    lpSummation 𝕜 q v hv α = ∑' i, α i • v i :=
  (rfl)

/-- On a coordinate vector `lp.single q i c`, `lpSummation 𝕜 q v hv` evaluates to `c • v i`. -/
@[simp high] -- Apply before `lpSummation_apply` expands the evaluation into a `tsum`.
theorem lpSummation_single [DecidableEq ι] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (i : ι) (c : 𝕜) :
    lpSummation 𝕜 q v hv (lp.single q i c) = c • v i := by
  rw [lpSummation_apply, tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

/-- **Universal property of `TauCeti.lpSummation`.** A linear isometry out of scalar `ℓ^q`
equals `TauCeti.lpSummation 𝕜 q v hv` if and only if it maps each unit coordinate vector
`lp.single q i 1` to `v i`. -/
theorem _root_.LinearIsometry.eq_lpSummation_iff [DecidableEq ι]
    (U : lp (fun _ : ι ↦ 𝕜) q →ₗᵢ[𝕜] E) (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    U = lpSummation 𝕜 q v hv ↔ ∀ i : ι, U (lp.single q i 1) = v i := by
  refine ⟨fun h i ↦ by simp [h], fun h ↦ LinearIsometry.toContinuousLinearMap_injective ?_⟩
  have hq := (ENNReal.toReal_pos_iff.1 (toReal_pos_of_norm_sum_smul_eq v hv)).2.ne
  exact ContinuousLinearMap.ext_lp_of_ne_top hq fun i ↦ by simp [h i]

/-- `TauCeti.lpSummation` determines its family: two summation maps agree if and only if
their families agree. -/
theorem lpSummation_inj {v w : ι → E}
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (hw : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • w i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    lpSummation 𝕜 q v hv = lpSummation 𝕜 q w hw ↔ v = w := by
  classical
  rw [(lpSummation 𝕜 q v hv).eq_lpSummation_iff, funext_iff]
  simp

/-- Postcomposing `TauCeti.lpSummation 𝕜 q v hv` with a linear isometry `T` into a complete
normed space gives `TauCeti.lpSummation 𝕜 q (fun i ↦ T (v i)) _`; the hypothesis on finite
combinations transports along `T` because `T` preserves norms. -/
theorem _root_.LinearIsometry.comp_lpSummation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →ₗᵢ[𝕜] F) (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    T.comp (lpSummation 𝕜 q v hv) = lpSummation 𝕜 q (fun i ↦ T (v i)) fun s a ↦ by
      rw [← hv s a, ← T.norm_map (∑ i ∈ s, a i • v i), map_sum]
      simp only [map_smul] := by
  classical
  rw [(T.comp (lpSummation 𝕜 q v hv)).eq_lpSummation_iff]
  intro i
  simp

/-- Over a complete scalar field, the range of `lpSummation 𝕜 q v hv` is the closed linear span
of `v`. -/
theorem range_lpSummation [CompleteSpace 𝕜] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    Set.range (lpSummation 𝕜 q v hv) = closure (Submodule.span 𝕜 (Set.range v)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨α, rfl⟩
    refine mem_closure_of_tendsto (hasSum_lpSummation v hv α) (Filter.Eventually.of_forall
      fun s ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Set.mem_range_self i)
  · refine closure_minimal ?_ (lpSummation 𝕜 q v hv).isometry.isClosedEmbedding.isClosed_range
    intro x hx
    have hrange : x ∈ LinearMap.range (lpSummation 𝕜 q v hv).toLinearMap := by
      refine Submodule.span_le.2 ?_ hx
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_range.2 ⟨lp.single q i 1, by simp⟩
    obtain ⟨α, rfl⟩ := LinearMap.mem_range.1 hrange
    exact ⟨α, rfl⟩

end LpSummation

section RCLike

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Scaled `ℓ^q` families span `ℓ^q`.** Over `ℝ` or `ℂ`, if every finite combination
`∑ i ∈ s, a i • v i` has norm `c * (∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q)` with `0 < c`, then sending the
unit vector `lp.single q i 1` to `c⁻¹ • v i` extends to a linear isometry from `ℓ^q(ι, 𝕜)` onto
the closed linear span of `v`. The isometry is `lpSummation` applied to `c⁻¹ • v`. -/
theorem exists_linearIsometry_lp_of_norm_sum_smul [DecidableEq ι] (v : ι → E) {c : ℝ}
    (hc : 0 < c)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = c * (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    ∃ J : lp (fun _ : ι ↦ 𝕜) q →ₗᵢ[𝕜] E,
      (∀ i, J (lp.single q i 1) = (c⁻¹ : 𝕜) • v i) ∧
        Set.range J = closure (Submodule.span 𝕜 (Set.range v)) := by
  have hc' : (c⁻¹ : 𝕜) ≠ 0 := by simpa using hc.ne'
  have hw (s : Finset ι) (a : ι → 𝕜) : ‖∑ i ∈ s, a i • (c⁻¹ : 𝕜) • v i‖ =
      (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal) := by
    simp_rw [smul_comm _ (c⁻¹ : 𝕜), ← Finset.smul_sum, norm_smul, hv, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hc, inv_mul_cancel_left₀ hc.ne']
  refine ⟨lpSummation 𝕜 q _ hw, fun i ↦ by simp, ?_⟩
  rw [range_lpSummation, ← Set.smul_set_range, Submodule.span_smul_eq_of_isUnit _ _
    hc'.isUnit]

end RCLike

section UnitBallSummation

/-- **Canonical unit-ball summation.** For a complete normed space `E` over `𝕜`,
`unitBallSummation 𝕜 E` sums `ℓ¹` families indexed by the closed unit ball `Metric.closedBall 0 1`
in `E` via `α ↦ ∑' x, α x • (x : E)`. -/
noncomputable def unitBallSummation (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1 →L[𝕜] E :=
  lpOneSummation 𝕜 (Subtype.val : Metric.closedBall (0 : E) 1 → E)
    ⟨1, mem_upperBounds.mpr (Set.forall_mem_range.mpr fun x ↦ mem_closedBall_zero_iff.mp
        x.property)⟩

section NontriviallyNormedField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Evaluating `unitBallSummation 𝕜 E` at `α` computes `∑' x, α x • (x : E)`. -/
@[simp]
theorem unitBallSummation_apply (α : lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1) :
    unitBallSummation 𝕜 E α = ∑' x : Metric.closedBall (0 : E) 1, α x • (x : E) :=
  lpOneSummation_apply _ _ α

/-- Evaluating `unitBallSummation 𝕜 E` on a coordinate vector `lp.single 1 x c` gives `c • x`. -/
@[simp high] -- Apply before `unitBallSummation_apply` expands the evaluation into a `tsum`.
theorem unitBallSummation_single [DecidableEq (Metric.closedBall (0 : E) 1)]
    (x : Metric.closedBall (0 : E) 1) (c : 𝕜) :
    unitBallSummation 𝕜 E (lp.single 1 x c) = c • (x : E) :=
  lpOneSummation_single _ _ x c

/-- **Universal property of `TauCeti.unitBallSummation`.** A bounded linear map from `ℓ¹` on the
closed unit ball of `E` into `E` equals `TauCeti.unitBallSummation 𝕜 E` if and only if it maps each
unit coordinate vector `lp.single 1 x 1` to `(x : E)`. -/
theorem _root_.ContinuousLinearMap.eq_unitBallSummation_iff
    [DecidableEq (Metric.closedBall (0 : E) 1)]
    (U : lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1 →L[𝕜] E) :
    U = unitBallSummation 𝕜 E ↔
      ∀ x : Metric.closedBall (0 : E) 1, U (lp.single 1 x 1) = (x : E) :=
  U.eq_lpOneSummation_iff _ _

variable (𝕜 E) in
/-- `unitBallSummation 𝕜 E` has operator norm at most `1` over every nontrivially normed field. -/
theorem norm_unitBallSummation_le : ‖unitBallSummation 𝕜 E‖ ≤ 1 :=
  norm_lpOneSummation_le 𝕜 (Subtype.val : Metric.closedBall (0 : E) 1 → E) _ zero_le_one
    fun x ↦ mem_closedBall_zero_iff.mp x.property

variable (𝕜 E) in
/-- `unitBallSummation 𝕜 E` is surjective over every nontrivially normed field. -/
theorem surjective_unitBallSummation : Function.Surjective (unitBallSummation 𝕜 E) := fun y ↦ by
  classical
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 ‖y‖
  have hc0 : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg y).trans_lt hc)
  have hz : c⁻¹ • y ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
    exact inv_mul_le_one_of_le₀ hc.le (norm_nonneg c)
  exact ⟨lp.single 1 ⟨c⁻¹ • y, hz⟩ c, by simp [smul_inv_smul₀ hc0]⟩

end NontriviallyNormedField

section DenselyNormedField

variable (𝕜 E : Type*) [DenselyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Over a densely normed field, the bounded additive homomorphism underlying
`unitBallSummation 𝕜 E` is a normed quotient map. -/
theorem isQuotient_toNormedAddGroupHom_unitBallSummation :
    (unitBallSummation 𝕜 E).toNormedAddGroupHom.IsQuotient := by
  refine .of_norm_lift (by simpa using norm_unitBallSummation_le 𝕜 E) fun {ε} hε y ↦ ?_
  classical
  obtain ⟨c, hcy, hclt⟩ := DenselyNormedField.lt_norm_lt (α := 𝕜) ‖y‖ (‖y‖ + ε)
    (norm_nonneg y) (lt_add_of_pos_right ‖y‖ hε)
  have hc0 : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg y).trans_lt hcy)
  have hz : c⁻¹ • y ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
    exact inv_mul_le_one_of_le₀ hcy.le (norm_nonneg c)
  refine ⟨lp.single 1 ⟨c⁻¹ • y, hz⟩ c, by simp [smul_inv_smul₀ hc0], ?_⟩
  simpa [lp.norm_single zero_lt_one] using hclt

/-- Over a densely normed field and on a nontrivial space, `unitBallSummation 𝕜 E` has norm `1`. -/
@[simp]
theorem norm_unitBallSummation [Nontrivial E] : ‖unitBallSummation 𝕜 E‖ = 1 := by
  simpa using (isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E).norm_eq_one

/-- Over a densely normed field and on a nontrivial space, `unitBallSummation 𝕜 E` has nonnegative
operator norm `1`. -/
@[simp]
theorem nnnorm_unitBallSummation [Nontrivial E] : ‖unitBallSummation 𝕜 E‖₊ = 1 := by
  simpa using (isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E).nnnorm_eq_one

end DenselyNormedField

end UnitBallSummation

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [DenselyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Precomposing with `TauCeti.unitBallSummation 𝕜 E` preserves the operator norm. -/
@[simp]
theorem opNorm_comp_unitBallSummation (T : E →L[𝕜] F) :
    ‖T ∘L TauCeti.unitBallSummation 𝕜 E‖ = ‖T‖ :=
  T.opNorm_comp_of_isQuotient (TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E)

/-- Precomposing with `TauCeti.unitBallSummation 𝕜 E` preserves the nonnegative operator norm. -/
@[simp]
theorem opNNNorm_comp_unitBallSummation (T : E →L[𝕜] F) :
    ‖T ∘L TauCeti.unitBallSummation 𝕜 E‖₊ = ‖T‖₊ :=
  T.opNNNorm_comp_of_isQuotient (TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E)

end ContinuousLinearMap
