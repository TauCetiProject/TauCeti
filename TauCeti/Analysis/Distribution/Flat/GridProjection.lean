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

For any other translation `a`, the results on singular pushforwards apply to the projection
(`Distribution.gridProjection_def`) through
`Distribution.isLipschitzTruncation_gridRetractionTrunc`, and
`Distribution.dsupport_gridProjection_subset` gives its support.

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

/-- The bound `√n ε / ρ(x - a)` for the local Lipschitz constants of the retraction onto the
skeleton of the grid translated by `a`, where `ρ` is the sup-norm distance to the dual skeleton
(`TauCeti.gridDualDist`). For `ε > 0` it is infinite on the translated dual skeleton. -/
def gridLipschitzBound (ε : ℝ) (j : Fin n) (a x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal √n * (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (x - a)))

theorem gridLipschitzBound_def (ε : ℝ) (j : Fin n) (a x : EuclideanSpace ℝ (Fin n)) :
    gridLipschitzBound ε j a x =
      ENNReal.ofReal √n * (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (x - a))) := (rfl)

/-- The maps `x ↦ gridRetractionTrunc ε j m (x - a) + a` are Lipschitz truncations of the retraction
onto the skeleton of the grid translated by `a`, with the bound `Distribution.gridLipschitzBound`
for the local Lipschitz constants. So the results on `Distribution.singularPushforward` apply to
`Distribution.gridProjection`. -/
theorem isLipschitzTruncation_gridRetractionTrunc (hε : 0 < ε) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    IsLipschitzTruncation (fun x ↦ gridDualDist ε j (x - a)) (gridLipschitzBound ε j a)
      (fun x ↦ gridRetraction ε j (x - a) + a) fun m x ↦ gridRetractionTrunc ε j m (x - a) + a where
  continuous := (continuous_gridDualDist ε j).comp (continuous_id.sub continuous_const)
  eqOn m _ x hx := by
    dsimp only
    rw [gridRetractionTrunc_of_le hx]
  exists_lipschitzOnWith m hm x := by
    obtain ⟨r, hr, h⟩ := exists_lipschitzOnWith_gridRetractionTrunc hε hm j (x - a)
    refine ⟨r, hr, fun L hL ↦ ?_⟩
    obtain ⟨V, hV, hLV⟩ := h L hL
    refine ⟨(· - a) ⁻¹' V, (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds hV,
      fun x hx y hy ↦ ?_⟩
    simpa using hLV hx hy

/-- The bound for the local Lipschitz constants is at least one. -/
theorem one_le_gridLipschitzBound (hε : 0 < ε) (j : Fin n)
    (a x : EuclideanSpace ℝ (Fin n)) : 1 ≤ gridLipschitzBound ε j a x := by
  have hn : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (mod_cast j.pos)
  refine one_le_mul (ENNReal.one_le_ofReal.2 hn) ?_
  rw [← ENNReal.div_self (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top]
  gcongr
  exact (gridDualDist_le hε j _).trans (half_le_self hε.le)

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

/-- **The projection is supported in the skeleton** of the translated grid, if the mass measure of
`T` does not charge the translated dual skeleton and the `k`-th power of the bound
`Distribution.gridLipschitzBound` for the local Lipschitz constants of the retraction has finite
integral. -/
theorem dsupport_gridProjection_subset (hε : 0 < ε)
    (h0 : ∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε j (x - a))
    (hσ : ∫⁻ x, gridLipschitzBound ε j a x ^ k ∂massMeasure T ≠ ⊤) :
    dsupport (gridProjection ε j a T) ⊆ {y | y - a ∈ gridSkeleton ε j} := by
  refine ((isLipschitzTruncation_gridRetractionTrunc hε j a).dsupport_singularPushforward_subset
    h0 hσ).trans (closure_minimal ?_ ((isClosed_gridSkeleton ε j).preimage
      (continuous_id.sub continuous_const)))
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  simpa using gridRetraction_mem_gridSkeleton hx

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
    ∃ r : ℝ≥0, (r : ℝ≥0∞) ≤ gridLipschitzBound ε j a x ∧
      ∀ L : ℝ≥0, r < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L (id : (ℝ^n) → ℝ^n) V :=
  ⟨1, by simpa using one_le_gridLipschitzBound hε j a x, fun _ hL ↦
    ⟨univ, univ_mem, (LipschitzWith.id.lipschitzOnWith (s := univ)).weaken hL.le⟩⟩

end Support

omit [CompleteSpace F] in
/-- A translation of the grid which is good for a current and its boundary. -/
private theorem exists_translate {i i' : ℕ} (hε : 0 < ε) (hk : k < n)
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin i]→L[ℝ] F) →L[ℝ] ℝ}
    {T' : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin i']→L[ℝ] F) →L[ℝ] ℝ} (hT : mass T ≠ ⊤)
    (hT' : mass T' ≠ ⊤) :
    ∃ a ∈ gridTranslations ε n,
      ((∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T, 0 < gridDualDist ε ⟨k, hk⟩ (x - a)) ∧
        ∫⁻ x, gridLipschitzBound ε ⟨k, hk⟩ a x ^ k ∂massMeasure T ≤
          ENNReal.ofReal (gridProjectionConst n k) * mass T) ∧
      (∀ᵐ x : (⊤ : Opens (ℝ^n)) ∂massMeasure T', 0 < gridDualDist ε ⟨k, hk⟩ (x - a)) ∧
        ∫⁻ x, gridLipschitzBound ε ⟨k, hk⟩ a x ^ k ∂massMeasure T' ≤
          ENNReal.ofReal (gridProjectionConst n k) * mass T' := by
  have hTf := hasLocallyFiniteMass_of_mass_ne_top T hT
  have hTf' := hasLocallyFiniteMass_of_mass_ne_top T' hT'
  have : IsFiniteMeasure (massMeasure T) := ⟨by rw [massMeasure_univ hTf]; exact hT.lt_top⟩
  have : IsFiniteMeasure (massMeasure T') := ⟨by rw [massMeasure_univ hTf']; exact hT'.lt_top⟩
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
        ∫⁻ x, gridLipschitzBound ε ⟨k, hk⟩ a x ^ k ∂ν ≤
          ENNReal.ofReal (gridProjectionConst n k) * ν univ := by
    refine ⟨ae_of_ae_map measurable_subtypeVal.aemeasurable h.1, ?_⟩
    have h2 := h.2
    rw [lintegral_map (by fun_prop) measurable_subtypeVal,
      Measure.map_apply measurable_subtypeVal .univ, preimage_univ] at h2
    simp only [gridLipschitzBound, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness), gridProjectionConst_def,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_pow (by positivity), mul_assoc]
    gcongr
    simpa using h2
  refine ⟨a, ha, ?_, ?_⟩
  · simpa only [massMeasure_univ hTf] using key (h true)
  · simpa only [massMeasure_univ hTf'] using key (h false)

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
  have hKΩ : dsupport T ⊆ (⊤ : Opens (ℝ^n)) := subset_univ _
  have hT' := hT.comp_extDerivCLM
  obtain ⟨a, ha, ⟨h0, hσ⟩, -, hσ'⟩ :=
    exists_translate hε hk hT.mass_ne_top hT'.mass_ne_top
  -- The Lipschitz bound is at least one, so its lower power against `∂T` is bounded too.
  replace hσ' : ∫⁻ x, gridLipschitzBound ε ⟨k + 1, hk⟩ a x ^ k ∂massMeasure (T ∘L extDerivCLM) ≤
      ENNReal.ofReal (gridProjectionConst n (k + 1)) * mass (T ∘L extDerivCLM) :=
    (lintegral_mono fun x : (⊤ : Opens (ℝ^n)) ↦ pow_le_pow_right₀
      (one_le_gridLipschitzBound hε _ a x) k.le_succ).trans hσ'
  have hσfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.mass_ne_top) hσ
  have hσfin' :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT'.mass_ne_top) hσ'
  have h := isLipschitzTruncation_gridRetractionTrunc hε ⟨k + 1, hk⟩ a
  obtain ⟨R, S, hR, hS, hRs, hSs, heq, hRm, hSm⟩ :=
    h.exists_singularPushforward_sub_eq_add_comp_extDerivCLM (Ω' := ⊤) h0 hσfin hσfin'
      (f₀ := id) (fun x _ ↦ exists_lipschitzOnWith_id hε x) (fun m _ x _ ↦ enorm_sub_le hε m x)
      Metric.isClosed_cthickening fun m _ x hx ↦ segment_subset_cthickening hε m hx
  rw [lipschitzPushforward_id hT hKc hKΩ] at heq
  rw [ENNReal.ofNNReal_toNNReal] at hRm hSm
  refine ⟨a, ha, h.isNormal_singularPushforward hσfin',
    dsupport_gridProjection_subset hε h0 hσfin, ?_,
    h.mass_singularPushforward_le.trans hσ,
    h.mass_singularPushforward_comp_extDerivCLM_le.trans hσ', R, S, hR, hS, hRs, hSs, heq,
    hRm.trans (mul_le_mul_right hσ' _), hSm.trans (mul_le_mul_right hσ _)⟩
  rw [show gridProjection ε ⟨k + 1, hk⟩ a T = (R + S ∘L extDerivCLM) + T from
    sub_eq_iff_eq_add.1 heq]
  exact (dsupport_add_subset _ _).trans (union_subset ((dsupport_add_subset _ _).trans
    (union_subset hRs ((dsupport_comp_extDerivCLM_subset S).trans hSs)))
      (Metric.self_subset_cthickening _))

/-- **The projection of a `0`-current onto the vertices of a cubical grid**: let `T` be a
`0`-current of finite mass on `ℝⁿ` with compact support, `0 < n`, and `ε > 0`. For some translation
`a ∈ (0, ε]ⁿ` of the cubical grid of side `ε`, the projection `P` of `T` onto its vertices has
`M(P) ≤ M(T)`, is supported in the vertices, and `P - T = ∂ S` for a normal current `S` with
`M(S) ≤ (√n ε / 2) M(T)`. The supports of `P` and `S` are within `√n ε / 2` of the support of `T`.
-/
theorem IsNormal.exists_gridProjection_finZero
    {T : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin 0]→L[ℝ] F) →L[ℝ] ℝ} (hT : IsNormal T)
    (hKc : IsCompact (dsupport T)) (hn : 0 < n) (hε : 0 < ε) :
    ∃ a ∈ gridTranslations ε n,
      dsupport (gridProjection ε ⟨0, hn⟩ a T) ⊆ {y | y - a ∈ gridSkeleton ε 0} ∧
      dsupport (gridProjection ε ⟨0, hn⟩ a T) ⊆
        Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
      mass (gridProjection ε ⟨0, hn⟩ a T) ≤ mass T ∧
      ∃ S : 𝓓((⊤ : Opens (ℝ^n)), (ℝ^n) [⋀^Fin 1]→L[ℝ] F) →L[ℝ] ℝ, IsNormal S ∧
        dsupport S ⊆ Metric.cthickening (√n * (ε / 2)) (dsupport T) ∧
        gridProjection ε ⟨0, hn⟩ a T - T = S ∘L extDerivCLM ∧
        mass S ≤ ENNReal.ofReal (√n * (ε / 2)) * mass T := by
  have hKΩ : dsupport T ⊆ (⊤ : Opens (ℝ^n)) := subset_univ _
  obtain ⟨a, ha, ⟨h0, -⟩, -⟩ := exists_translate hε hn hT.mass_ne_top hT.mass_ne_top
  have hσ : ∫⁻ x, gridLipschitzBound ε ⟨0, hn⟩ a x ^ 0 ∂massMeasure T = mass T := by
    simp [massMeasure_univ hT.isLocallyNormal.hasLocallyFiniteMass]
  have hσfin := hσ.trans_ne hT.mass_ne_top
  have h := isLipschitzTruncation_gridRetractionTrunc hε ⟨0, hn⟩ a
  obtain ⟨S, hS, hSs, heq, hSm⟩ :=
    h.exists_singularPushforward_sub_finZero_eq_comp_extDerivCLM (Ω' := ⊤) h0
      (f₀ := id) (fun x _ ↦ ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩)
      (fun m _ x _ ↦ enorm_sub_le hε m x)
      Metric.isClosed_cthickening fun m _ x hx ↦ segment_subset_cthickening hε m hx
  rw [lipschitzPushforward_id hT hKc hKΩ] at heq
  rw [ENNReal.ofNNReal_toNNReal] at hSm
  refine ⟨a, ha, dsupport_gridProjection_subset hε h0 hσfin, ?_,
    h.mass_singularPushforward_le.trans_eq hσ, S, hS, hSs, heq, hSm⟩
  rw [show gridProjection ε ⟨0, hn⟩ a T = S ∘L extDerivCLM + T from sub_eq_iff_eq_add.1 heq]
  exact (dsupport_add_subset _ _).trans (union_subset ((dsupport_comp_extDerivCLM_subset S).trans
    hSs) (Metric.self_subset_cthickening _))

end Distribution
