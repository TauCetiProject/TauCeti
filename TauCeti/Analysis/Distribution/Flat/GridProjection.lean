/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.SingularPushforward
public import TauCeti.Geometry.Euclidean.CubicalGrid.Averaging
public import TauCeti.Geometry.Euclidean.CubicalGrid.TruncatedRetraction

/-!
# Projecting normal currents onto the skeleton of a cubical grid

Let `T` be a normal `k`-current on `ℝⁿ` with compact support, `k < n`. The retraction of `ℝⁿ` onto
the `k`-skeleton of the cubical grid of side `ε` (`TauCeti.gridRetraction ε k`) is locally Lipschitz
off the dual skeleton, with constants at most `√n ε / ρ`, where `ρ` is the sup-norm distance to the
dual skeleton. We translate the grid by `a ∈ (0, ε]ⁿ`, and call the pushforward of `T` along the
translated retraction the *grid projection* of `T` (`Distribution.gridProjection`). It is the limit
in mass of the pushforwards along the Lipschitz truncations `TauCeti.gridRetractionTrunc ε k m` as
`m → 0`.

By averaging over the translations there is an `a` for which the integrals of `(√n ε / ρ) ^ k` for
the mass measures of `T` and `∂T` are at most `C M(T)` and `C M(∂T)`, where
`C = Distribution.gridProjectionConst n k` depends only on `n` and `k`. For this `a`, the projection
`P` is a normal current supported in the `k`-skeleton of the translated grid, and

`P - T = R + ∂ S`

with `M(P) ≤ C M(T)`, `M(∂P) ≤ C M(∂T)`, `M(R) ≤ (√n ε / 2) C M(∂T)` and
`M(S) ≤ (√n ε / 2) C M(T)`, and with all supports within `√n ε / 2` of that of `T`
(`Distribution.IsNormal.exists_gridProjection`). This is the first step of the deformation theorem
of Federer and Fleming, for normal currents with coefficients in any complete real normed space. The
boundary of `P` lies in the `k`-skeleton; the second step of the deformation theorem moves it to the
`(k - 1)`-skeleton.

In degree zero there is no `R`, and the constants are `1`
(`Distribution.IsNormal.exists_gridProjection_finZero`).

The estimates hold for every translation `a` for which the mass measures of `T` and `∂T` do not
charge the translated dual skeleton and the integrals of the powers of `√n ε / ρ`
(`TauCeti.gridLipschitzBound`) are finite, with these integrals as bounds. The first condition
follows from the second for positive powers.

* `Distribution.dsupport_gridProjection_subset`,
  `Distribution.dsupport_gridProjection_subset_cthickening`: the support of the projection;
* `Distribution.mass_gridProjection_le`, `Distribution.mass_gridProjection_comp_extDerivCLM_le`: its
  mass and the mass of its boundary;
* `Distribution.isNormal_gridProjection`, `Distribution.isNormal_gridProjection_finZero`: the
  projection is normal;
* `Distribution.gridProjection_comp_extDerivCLM`: it commutes with the boundary;
* `Distribution.gridProjection_eq_self`: it fixes the currents supported in the skeleton;
* `Distribution.gridProjection_zero`, `Distribution.gridProjection_smul`,
  `Distribution.gridProjection_add`: linearity in the current;
* `Distribution.IsNormal.exists_gridProjection_sub_eq_add_comp_extDerivCLM`,
  `Distribution.IsNormal.exists_gridProjection_sub_finZero_eq_comp_extDerivCLM`: the decomposition
  of `P - T`.

`Distribution.exists_gridTranslations_lintegral_gridLipschitzBound_pow_le` finds translations with
these properties. All other results on singular pushforwards apply through
`Distribution.gridProjection_def` and `TauCeti.isLipschitzTruncation_gridRetractionTrunc`.

## References

* H. Federer, *Geometric Measure Theory*, 4.2.6–4.2.9 (the deformation theorem).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §5 (the deformation theorem).
-/

public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TestFunction TauCeti
open scoped Distributions Topology NNReal ENNReal

namespace Distribution

variable {n k : ℕ} {ε : ℝ} {a : EuclideanSpace ℝ (Fin n)}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

/-- The **projection of a current onto the skeleton of a cubical grid**: the pushforward of `T`
along the retraction of `ℝⁿ` onto the `j`-skeleton of the cubical grid of side `ε`, translated by
`a`. The retraction is discontinuous along the translated dual skeleton; the pushforward is the
limit in mass of the pushforwards along the Lipschitz maps `x ↦ gridRetractionTrunc ε j m (x - a) +
a` as `m → 0`, see `Distribution.singularPushforward`. If there is no limit, it is `0`. -/
def gridProjection (ε : ℝ) (j : Fin n) (a : ℝ^n)
    (T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) :
    𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ :=
  singularPushforward T fun m x ↦ gridRetractionTrunc ε j m (x - a) + a

theorem gridProjection_def (ε : ℝ) (j : Fin n) (a : ℝ^n)
    (T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) :
    gridProjection ε j a T =
      singularPushforward T fun m x ↦ gridRetractionTrunc ε j m (x - a) + a := (rfl)

/-- The constant `√n ^ k * (2 * TauCeti.gridAverageConst n k k)` in the mass bounds for the
projection of a `k`-current in `ℝⁿ` onto the `k`-skeleton of a cubical grid. It does not depend on
the side of the grid. -/
def gridProjectionConst (n k : ℕ) : ℝ := √n ^ k * (2 * gridAverageConst n k k)

theorem gridProjectionConst_def (n k : ℕ) :
    gridProjectionConst n k = √n ^ k * (2 * gridAverageConst n k k) := (rfl)

section Support

variable {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} {j : Fin n}

/-- The projection of the zero current is zero. -/
@[simp]
theorem gridProjection_zero :
    gridProjection ε j a (0 : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) = 0 := by
  rw [gridProjection_def, singularPushforward_zero]

/-- The projection commutes with scalar multiplication. -/
@[simp]
theorem gridProjection_smul (c : ℝ) :
    gridProjection ε j a (c • T) = c • gridProjection ε j a T := by
  simp only [gridProjection_def, singularPushforward_smul]

/-- **The projection fixes the currents supported in the skeleton**: a normal current with compact
support in the `j`-skeleton of the translated grid is its own projection. -/
theorem gridProjection_eq_self (hε : 0 < ε) (hT : IsNormal T) (hKc : IsCompact (dsupport T))
    (hsupp : dsupport T ⊆ {y | y - a ∈ gridSkeleton ε j}) : gridProjection ε j a T = T := by
  have h (m : ℝ) : lipschitzPushforward T (fun x ↦ gridRetractionTrunc ε j m (x - a) + a) = T := by
    rw [lipschitzPushforward_congr (f' := id) fun x hx ↦ by
      simp [gridRetractionTrunc_of_mem_gridSkeleton hε m (hsupp hx)]]
    exact lipschitzPushforward_id hT hKc (subset_univ _)
  rw [gridProjection_def]
  exact singularPushforward_eq_of_tendsto (by simp [h])

/-- The projection is additive, for normal currents with compact supports whose mass measures do not
charge the translated dual skeleton and have finite integrals of the `k`-th power of
`TauCeti.gridLipschitzBound`. -/
theorem gridProjection_add (hε : 0 < ε)
    {S : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hS : IsNormal S) (hTc : IsCompact (dsupport T)) (hSc : IsCompact (dsupport S))
    (hT0 : ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε j (x - a))
    (hTσ : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure T ≠ ⊤)
    (hS0 : ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure S, 0 < gridDualDist ε j (x - a))
    (hSσ : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure S ≠ ⊤) :
    gridProjection ε j a (T + S) = gridProjection ε j a T + gridProjection ε j a S := by
  simp only [gridProjection_def]
  exact (isLipschitzTruncation_gridRetractionTrunc hε j a).singularPushforward_add hT hS hTc hSc
    (subset_univ _) (subset_univ _) hT0 hTσ hS0 hSσ

/-- **The mass of the projection** is at most the integral of the `k`-th power of the bound
`TauCeti.gridLipschitzBound` for the local Lipschitz constants of the retraction. -/
theorem mass_gridProjection_le (hε : 0 < ε) :
    mass (gridProjection ε j a T) ≤ ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure T := by
  rw [gridProjection_def]
  exact (isLipschitzTruncation_gridRetractionTrunc hε j a).mass_singularPushforward_le

/-- **The projection is supported in the skeleton** of the translated grid, if the mass measure of
`T` does not charge the translated dual skeleton and the `k`-th power of the bound
`TauCeti.gridLipschitzBound` for the local Lipschitz constants of the retraction has finite
integral. -/
theorem dsupport_gridProjection_subset (hε : 0 < ε)
    (h0 : ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε j (x - a))
    (hσ : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure T ≠ ⊤) :
    dsupport (gridProjection ε j a T) ⊆ {y | y - a ∈ gridSkeleton ε j} := by
  rw [gridProjection_def]
  refine ((isLipschitzTruncation_gridRetractionTrunc hε j a).dsupport_singularPushforward_subset
    h0 hσ).trans (closure_minimal ?_ ((isClosed_gridSkeleton ε j).preimage
      (continuous_id.sub continuous_const)))
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  simpa using gridRetraction_mem_gridSkeleton hx

/-- The support of the projection is within `√n ε / 2` of the support of `T`, under the same
conditions as in `Distribution.dsupport_gridProjection_subset`. -/
theorem dsupport_gridProjection_subset_cthickening (hε : 0 < ε)
    (h0 : ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε j (x - a))
    (hσ : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure T ≠ ⊤) :
    dsupport (gridProjection ε j a T) ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) := by
  rw [gridProjection_def]
  refine ((isLipschitzTruncation_gridRetractionTrunc hε j a).dsupport_singularPushforward_subset
    h0 hσ).trans (closure_minimal ?_ Metric.isClosed_cthickening)
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  refine Metric.closedBall_subset_cthickening hx _ ?_
  rw [mem_closedBall_iff_norm, ← sub_sub_eq_add_sub]
  exact norm_gridRetraction_sub_self_le hε j (x - a)

/-- The straight-line homotopy from the identity to the truncated retractions moves points by at
most `√n ε / 2`. -/
private theorem segment_subset_cthickening (hε : 0 < ε) {K : Set (ℝ^n)} (m : ℝ) {x : ℝ^n}
    (hx : x ∈ K) :
    segment ℝ (id x) (gridRetractionTrunc ε j m (x - a) + a) ⊆
      Metric.cthickening (√n * (ε / 2)) K := by
  refine Subset.trans ((convex_closedBall x _).segment_subset
    (Metric.mem_closedBall_self (by positivity)) ?_) (Metric.closedBall_subset_cthickening hx _)
  rw [mem_closedBall_iff_norm, ← sub_sub_eq_add_sub]
  exact norm_gridRetractionTrunc_sub_self_le hε m j (x - a)

private theorem enorm_sub_le (hε : 0 < ε) (m : ℝ) (x : ℝ^n) :
    ‖gridRetractionTrunc ε j m (x - a) + a - id x‖ₑ ≤ (√n * (ε / 2)).toNNReal := by
  rw [id, ← sub_sub_eq_add_sub, ← ofReal_norm, ENNReal.ofNNReal_toNNReal]
  exact ENNReal.ofReal_le_ofReal (norm_gridRetractionTrunc_sub_self_le hε m j (x - a))

private theorem exists_lipschitzOnWith_id (hε : 0 < ε) (x : ℝ^n) :
    ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ gridLipschitzBound ε j (x - a) ∧
      ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L (id : (ℝ^n) → ℝ^n) V :=
  ⟨1, by simpa using one_le_gridLipschitzBound hε j (x - a), fun _ hL ↦
    ⟨univ, univ_mem, (LipschitzWith.id.lipschitzOnWith (s := univ)).weaken hL.le⟩⟩

end Support

omit [CompleteSpace F] in
/-- **A good translation of the grid for two currents** `T` and `T'` of finite mass, of any degrees:
for some `a ∈ (0, ε]ⁿ` the mass measures of both do not charge the dual skeleton of the grid of side
`ε` translated by `a`, and the integrals of the `k`-th power of the bound
`TauCeti.gridLipschitzBound` for the local Lipschitz constants of the retraction onto the
`k`-skeleton are at most `Distribution.gridProjectionConst n k` times the masses. For `T' = ∂T` this
gives the hypotheses of the results on `Distribution.gridProjection`; the lower power for `∂T` is
bounded by `TauCeti.one_le_gridLipschitzBound`. -/
theorem exists_gridTranslations_lintegral_gridLipschitzBound_pow_le {i i' : ℕ} (hε : 0 < ε)
    (hk : k < n)
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin i]→L[ℝ] F) →L[ℝ] ℝ}
    {T' : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin i']→L[ℝ] F) →L[ℝ] ℝ} (hT : mass T ≠ ⊤)
    (hT' : mass T' ≠ ⊤) :
    ∃ a ∈ gridTranslations ε n,
      ((∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε ⟨k, hk⟩ (x - a)) ∧
        ∫⁻ x, gridLipschitzBound ε ⟨k, hk⟩ (x - a) ^ k ∂massMeasure T ≤
          ENNReal.ofReal (gridProjectionConst n k) * mass T) ∧
      (∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T', 0 < gridDualDist ε ⟨k, hk⟩ (x - a)) ∧
        ∫⁻ x, gridLipschitzBound ε ⟨k, hk⟩ (x - a) ^ k ∂massMeasure T' ≤
          ENNReal.ofReal (gridProjectionConst n k) * mass T' := by
  have hTf := hasLocallyFiniteMass_of_mass_ne_top T hT
  have hTf' := hasLocallyFiniteMass_of_mass_ne_top T' hT'
  have := (isFiniteMeasure_massMeasure_iff hTf).2 hT
  have := (isFiniteMeasure_massMeasure_iff hTf').2 hT'
  -- The mass measures as measures on `ℝⁿ`.
  let μ (b : Bool) : Measure (ℝ^n) :=
    cond b ((massMeasure T).map Subtype.val) ((massMeasure T').map Subtype.val)
  have hμ (b : Bool) : IsFiniteMeasure (μ b) := by
    cases b <;> dsimp only [μ, cond] <;> infer_instance
  obtain ⟨a, ha, h⟩ := exists_translate_lintegral_div_gridDualDist_rpow_le (j := ⟨k, hk⟩) (p := k)
    hε k.cast_nonneg (lt_add_one _) μ
  have key {ν : Measure (⊤ : Opens (ℝ^n))}
      (h : (∀ᵐ x : ℝ^n ∂ν.map Subtype.val, 0 < gridDualDist ε ⟨k, hk⟩ (x - a)) ∧
        ∫⁻ x : ℝ^n, (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε ⟨k, hk⟩ (x - a))) ^ (k : ℝ)
          ∂ν.map Subtype.val ≤ Fintype.card Bool * ENNReal.ofReal (gridAverageConst n k k) *
            ν.map Subtype.val univ) :
      (∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂ν, 0 < gridDualDist ε ⟨k, hk⟩ (x - a)) ∧
        ∫⁻ x, gridLipschitzBound ε ⟨k, hk⟩ (x - a) ^ k ∂ν ≤
          ENNReal.ofReal (gridProjectionConst n k) * ν univ := by
    refine ⟨ae_of_ae_map measurable_subtypeVal.aemeasurable h.1, ?_⟩
    have h2 := h.2
    rw [lintegral_map (by fun_prop) measurable_subtypeVal,
      Measure.map_apply measurable_subtypeVal .univ, preimage_univ] at h2
    simp only [gridLipschitzBound_def, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness), gridProjectionConst_def,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_pow (by positivity), mul_assoc]
    gcongr
    simpa using h2
  refine ⟨a, ha, ?_, ?_⟩
  · simpa only [massMeasure_univ hTf] using key (h true)
  · simpa only [massMeasure_univ hTf'] using key (h false)

section Decomposition

variable {j : Fin n}

omit [CompleteSpace F] in
/-- In positive degree, finiteness of the integral of the power of `TauCeti.gridLipschitzBound`
implies that the mass measure does not charge the translated dual skeleton. -/
private theorem ae_gridDualDist_pos (hε : 0 < ε)
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hσ : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ (k + 1) ∂massMeasure T ≠ ⊤) :
    ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε j (x - a) := by
  filter_upwards [ae_lt_top (by fun_prop) hσ] with x hx
  exact (gridLipschitzBound_lt_top_iff hε).1 ((ENNReal.pow_lt_top_iff.1 hx).resolve_right (by simp))

/-- **The projection commutes with the boundary**: `∂ (gridProjection ε j a T)` is the projection of
`∂T`, for a normal current `T` with compact support, if the integrals of the powers of
`TauCeti.gridLipschitzBound` for the mass measures of `T` and `∂T` are finite, and the mass measure
of `∂T` does not charge the translated dual skeleton. For that of `T` this follows. -/
theorem gridProjection_comp_extDerivCLM (hε : 0 < ε)
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T))
    (hσ : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ (k + 1) ∂massMeasure T ≠ ⊤)
    (h0' : ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure (T ∘L extDerivCLM),
      0 < gridDualDist ε j (x - a))
    (hσ' : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤) :
    gridProjection ε j a T ∘L extDerivCLM = gridProjection ε j a (T ∘L extDerivCLM) := by
  simp only [gridProjection_def]
  exact (isLipschitzTruncation_gridRetractionTrunc hε j a).singularPushforward_comp_extDerivCLM hT
    hKc (subset_univ _) (ae_gridDualDist_pos hε hσ) hσ h0' hσ'

/-- **The mass of the boundary of the projection** of a `(k + 1)`-current is at most the integral of
the `k`-th power of `TauCeti.gridLipschitzBound` for the mass measure of the boundary. -/
theorem mass_gridProjection_comp_extDerivCLM_le (hε : 0 < ε)
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} :
    mass (gridProjection ε j a T ∘L extDerivCLM) ≤
      ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure (T ∘L extDerivCLM) := by
  rw [gridProjection_def]
  exact (isLipschitzTruncation_gridRetractionTrunc hε
    j a).mass_singularPushforward_comp_extDerivCLM_le

/-- The projection of a `(k + 1)`-current is normal if the integral of the `k`-th power of
`TauCeti.gridLipschitzBound` for the mass measure of the boundary is finite. -/
theorem isNormal_gridProjection (hε : 0 < ε)
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ}
    (hσ' : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤) :
    IsNormal (gridProjection ε j a T) := by
  rw [gridProjection_def]
  exact (isLipschitzTruncation_gridRetractionTrunc hε j a).isNormal_singularPushforward hσ'

/-- The projection of a `0`-current of finite mass is normal. -/
theorem isNormal_gridProjection_finZero (hε : 0 < ε)
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ} (hT : mass T ≠ ⊤) :
    IsNormal (gridProjection ε j a T) := by
  rw [gridProjection_def]
  exact (isLipschitzTruncation_gridRetractionTrunc hε j a).isNormal_singularPushforward_finZero hT

/-- **The homotopy decomposition for the projection**: let `T` be a normal `(k + 1)`-current with
compact support, and let the integrals of the powers of `TauCeti.gridLipschitzBound` for the mass
measures of `T` and `∂T` be finite. Then the projection `P` of `T` satisfies `P - T = R + ∂ S` for
normal currents `R` and `S` supported within `√n ε / 2` of the support of `T`, with masses at most
`√n ε / 2` times these integrals. -/
theorem IsNormal.exists_gridProjection_sub_eq_add_comp_extDerivCLM
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hε : 0 < ε)
    (hσ : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ (k + 1) ∂massMeasure T ≠ ⊤)
    (hσ' : ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure (T ∘L extDerivCLM) ≠ ⊤) :
    ∃ (R : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)
      (S : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ),
      IsNormal R ∧ IsNormal S ∧
      dsupport R ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
      dsupport S ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
      gridProjection ε j a T - T = R + S ∘L extDerivCLM ∧
      mass R ≤ ENNReal.ofReal (√n * (ε / 2)) *
        ∫⁻ x, gridLipschitzBound ε j (x - a) ^ k ∂massMeasure (T ∘L extDerivCLM) ∧
      mass S ≤ ENNReal.ofReal (√n * (ε / 2)) *
        ∫⁻ x, gridLipschitzBound ε j (x - a) ^ (k + 1) ∂massMeasure T := by
  have h := (isLipschitzTruncation_gridRetractionTrunc hε j
    a).exists_singularPushforward_sub_eq_add_comp_extDerivCLM (Ω' := ⊤)
      (ae_gridDualDist_pos hε hσ) hσ hσ' (f₀ := id) (fun x _ ↦ exists_lipschitzOnWith_id hε x)
      (fun m _ x _ ↦ enorm_sub_le hε m x)
      Metric.isClosed_cthickening fun m _ x hx ↦ segment_subset_cthickening hε m hx
  rwa [lipschitzPushforward_id hT hKc (subset_univ _), ← gridProjection_def,
    ENNReal.ofNNReal_toNNReal] at h

/-- **The homotopy decomposition for the projection of a `0`-current**: let `T` be a `0`-current of
finite mass with compact support whose mass measure does not charge the dual skeleton of the grid
translated by `a`. Then the projection `P` of `T` satisfies `P - T = ∂ S` for a normal current `S`
supported within `√n ε / 2` of the support of `T`, with `M(S) ≤ (√n ε / 2) M(T)`. -/
theorem IsNormal.exists_gridProjection_sub_finZero_eq_comp_extDerivCLM
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hε : 0 < ε)
    (h0 : ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε j (x - a)) :
    ∃ S : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ, IsNormal S ∧
      dsupport S ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
      gridProjection ε j a T - T = S ∘L extDerivCLM ∧
      mass S ≤ ENNReal.ofReal (√n * (ε / 2)) * mass T := by
  have h := (isLipschitzTruncation_gridRetractionTrunc hε j
    a).exists_singularPushforward_sub_finZero_eq_comp_extDerivCLM (Ω' := ⊤) h0
      (f₀ := id) (fun x _ ↦ ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩)
      (fun m _ x _ ↦ enorm_sub_le hε m x)
      Metric.isClosed_cthickening fun m _ x hx ↦ segment_subset_cthickening hε m hx
  rwa [lipschitzPushforward_id hT hKc (subset_univ _), ← gridProjection_def,
    ENNReal.ofNNReal_toNNReal] at h

end Decomposition

/-- **The projection of a normal current onto the skeleton of a cubical grid**: let `T` be a normal
`(k + 1)`-current on `ℝⁿ` with compact support, `k + 1 < n`, and `ε > 0`. For some translation
`a ∈ (0, ε]ⁿ` of the cubical grid of side `ε`, the projection `P` of `T` onto its
`(k + 1)`-skeleton is a normal current supported in the skeleton, and `P - T = R + ∂ S` with `R` and
`S` normal. With the constant `C = Distribution.gridProjectionConst n (k + 1)`, which only depends
on `n` and `k`, the masses satisfy

* `M(P) ≤ C M(T)` and `M(∂P) ≤ C M(∂T)`;
* `M(R) ≤ (√n ε / 2) C M(∂T)` and `M(S) ≤ (√n ε / 2) C M(T)`,

and the supports of `P`, `R` and `S` are within `√n ε / 2` of the support of `T`. -/
theorem IsNormal.exists_gridProjection
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hk : k + 1 < n) (hε : 0 < ε) :
    ∃ a ∈ gridTranslations ε n,
      IsNormal (gridProjection ε ⟨k + 1, hk⟩ a T) ∧
      dsupport (gridProjection ε ⟨k + 1, hk⟩ a T) ⊆ {y | y - a ∈ gridSkeleton ε (k + 1)} ∧
      dsupport (gridProjection ε ⟨k + 1, hk⟩ a T) ⊆
        Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
      mass (gridProjection ε ⟨k + 1, hk⟩ a T) ≤
        ENNReal.ofReal (gridProjectionConst n (k + 1)) * mass T ∧
      mass (gridProjection ε ⟨k + 1, hk⟩ a T ∘L extDerivCLM) ≤
        ENNReal.ofReal (gridProjectionConst n (k + 1)) * mass (T ∘L extDerivCLM) ∧
      ∃ (R : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] ℝ)
        (S : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] ℝ),
        IsNormal R ∧ IsNormal S ∧
        dsupport R ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
        dsupport S ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
        gridProjection ε ⟨k + 1, hk⟩ a T - T = R + S ∘L extDerivCLM ∧
        mass R ≤ ENNReal.ofReal (√n * (ε / 2)) *
          (ENNReal.ofReal (gridProjectionConst n (k + 1)) * mass (T ∘L extDerivCLM)) ∧
        mass S ≤ ENNReal.ofReal (√n * (ε / 2)) *
          (ENNReal.ofReal (gridProjectionConst n (k + 1)) * mass T) := by
  have hT' := hT.comp_extDerivCLM
  obtain ⟨a, ha, ⟨h0, hσ⟩, -, hσ'⟩ :=
    exists_gridTranslations_lintegral_gridLipschitzBound_pow_le hε hk hT.mass_ne_top
      hT'.mass_ne_top
  -- The Lipschitz bound is at least one, so its lower power against `∂T` is bounded too.
  replace hσ' :
      ∫⁻ x, gridLipschitzBound ε ⟨k + 1, hk⟩ (x - a) ^ k ∂massMeasure (T ∘L extDerivCLM) ≤
        ENNReal.ofReal (gridProjectionConst n (k + 1)) * mass (T ∘L extDerivCLM) :=
    (lintegral_mono fun x : (⊤ : Opens (ℝ^n)) ↦ pow_le_pow_right₀
      (one_le_gridLipschitzBound hε _ ((x : ℝ^n) - a)) k.le_succ).trans hσ'
  have hσfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.mass_ne_top) hσ
  have hσfin' :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT'.mass_ne_top) hσ'
  obtain ⟨R, S, hR, hS, hRs, hSs, heq, hRm, hSm⟩ :=
    hT.exists_gridProjection_sub_eq_add_comp_extDerivCLM hKc hε hσfin hσfin'
  exact ⟨a, ha, isNormal_gridProjection hε hσfin', dsupport_gridProjection_subset hε h0 hσfin,
    dsupport_gridProjection_subset_cthickening hε h0 hσfin, (mass_gridProjection_le hε).trans hσ,
    (mass_gridProjection_comp_extDerivCLM_le hε).trans hσ', R, S, hR, hS, hRs, hSs, heq,
    hRm.trans (mul_le_mul_right hσ' _), hSm.trans (mul_le_mul_right hσ _)⟩

/-- **The projection of a `0`-current onto the vertices of a cubical grid**: let `T` be a
`0`-current of finite mass on `ℝⁿ` with compact support, `0 < n`, and `ε > 0`. For some translation
`a ∈ (0, ε]ⁿ` of the cubical grid of side `ε`, the projection `P` of `T` onto its vertices is
normal and supported in the vertices, `M(P) ≤ M(T)`, and `P - T = ∂ S` for a normal current `S` with
`M(S) ≤ (√n ε / 2) M(T)`. The supports of `P` and `S` are within `√n ε / 2` of the support of `T`.
-/
theorem IsNormal.exists_gridProjection_finZero
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hn : 0 < n) (hε : 0 < ε) :
    ∃ a ∈ gridTranslations ε n, IsNormal (gridProjection ε ⟨0, hn⟩ a T) ∧
      dsupport (gridProjection ε ⟨0, hn⟩ a T) ⊆ {y | y - a ∈ gridSkeleton ε 0} ∧
      dsupport (gridProjection ε ⟨0, hn⟩ a T) ⊆
        Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
      mass (gridProjection ε ⟨0, hn⟩ a T) ≤ mass T ∧
      ∃ S : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ, IsNormal S ∧
        dsupport S ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
        gridProjection ε ⟨0, hn⟩ a T - T = S ∘L extDerivCLM ∧
        mass S ≤ ENNReal.ofReal (√n * (ε / 2)) * mass T := by
  obtain ⟨a, ha, ⟨h0, -⟩, -⟩ := exists_gridTranslations_lintegral_gridLipschitzBound_pow_le hε hn
    hT.mass_ne_top hT.mass_ne_top
  have hσ : ∫⁻ x, gridLipschitzBound ε ⟨0, hn⟩ (x - a) ^ 0 ∂massMeasure T = mass T := by
    simp [massMeasure_univ hT.isLocallyNormal.hasLocallyFiniteMass]
  have hσfin := hσ.trans_ne hT.mass_ne_top
  exact ⟨a, ha, isNormal_gridProjection_finZero hε hT.mass_ne_top,
    dsupport_gridProjection_subset hε h0 hσfin,
    dsupport_gridProjection_subset_cthickening hε h0 hσfin, (mass_gridProjection_le hε).trans_eq hσ,
    hT.exists_gridProjection_sub_finZero_eq_comp_extDerivCLM hKc hε h0⟩

end Distribution
