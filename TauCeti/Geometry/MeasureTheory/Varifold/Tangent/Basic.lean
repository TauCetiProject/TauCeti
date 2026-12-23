/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.BlowUp
import TauCeti.Geometry.MeasureTheory.Varifold.Cone
import TauCeti.Geometry.MeasureTheory.Varifold.Density

/-!
# Varifold tangents in a Euclidean space

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open and `V` a `k`-varifold on
`W`. For `x ∈ W` and `r > 0` let `V_{x,r}` be the dilation of `V` that blows up the ball of radius
`r` about `x` to the unit ball (`Euclidean.blowUp`). A **varifold tangent** of `V` at `x` is a
varifold `C` on `E` that is the limit of `V_{x,r_n}` for some sequence `r_n ↓ 0`
(`Euclidean.IsVarifoldTangent`). There may be several.

* **Existence** (`Euclidean.exists_isVarifoldTangent`). If the upper density `Θ^{*k}(‖V‖, x)` is
  finite, every sequence `r_n ↓ 0` has a subsequence along which `V_{x,r_n}` converges to a varifold
  tangent. Nothing is assumed of the first variation.
* **Ball masses** (`Euclidean.IsVarifoldTangent.weight_ball_eq`). If the density `θ = Θ^k(‖V‖, x)`
  exists, then `‖C‖(B_ρ(0)) = θ ω_k ρᵏ` for every `ρ > 0`, so `Θ^k(‖C‖, 0) = Θ^k(‖V‖, x)`
  (`Euclidean.IsVarifoldTangent.hasDensity_weight_zero`).
* **Stationarity** (`Euclidean.IsVarifoldTangent.isStationary`). If `ρ^{1-k} ‖δV‖(B_ρ(x)) → 0` as
  `ρ ↓ 0`, then `C` is stationary. This holds when `‖δV‖(B_ρ(x)) ≤ Λ ‖V‖(B_ρ(x))` for small `ρ`
  (`Euclidean.tendsto_ofReal_zpow_mul_firstVariationMass_ball`), in particular for stationary `V`.
* **Dilation invariance** (`Euclidean.IsVarifoldTangent.weight_smul_set`). If both the density
  exists and the decay of `‖δV‖` holds, then `‖C‖(s A) = sᵏ ‖C‖(A)` for `s > 0`, and the plane `P`
  contains `y` for `C`-almost every `(y, P)` (`Euclidean.IsVarifoldTangent.ae_apply_fst_eq`).

Varifold tangents at `x` depend only on `V` near `x`
(`Euclidean.isVarifoldTangent_restrict_iff`), and the set of them is invariant under dilations about
`0` (`Euclidean.IsVarifoldTangent.blowUp`). Only the weight of a varifold tangent is shown to be
dilation invariant here, not the varifold with its planes.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972).
* L. Simon, *Lectures on Geometric Measure Theory*, 19.3 and §42.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology Metric TauCeti
open scoped ENNReal NNReal Pointwise

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {k : ℕ} {W : Opens E} {x : E} {r : ℕ → ℝ}

/-- A **varifold tangent** of `V` at `x`: a varifold `C` on `E`, finite on compact sets, that is
the varifold limit of the dilations `V_{x,r_n}` along some sequence of radii `r_n > 0` tending to
`0` (Simon, *Lectures on Geometric Measure Theory*, §42). It is meant for a varifold `V` on `W`
and a point `x ∈ W`. -/
def IsVarifoldTangent (V : Measure (W × grassmannian ℝ E k)) (x : E)
    (C : Measure ((⊤ : Opens E) × grassmannian ℝ E k)) : Prop :=
  IsFiniteMeasureOnCompacts C ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ VarifoldTendsto (fun n ↦ blowUp V x (r n)) C

variable {V : Measure (W × grassmannian ℝ E k)}
  {C : Measure ((⊤ : Opens E) × grassmannian ℝ E k)}

/-- Unfolding lemma for `Euclidean.IsVarifoldTangent`. -/
theorem isVarifoldTangent_iff : IsVarifoldTangent V x C ↔ IsFiniteMeasureOnCompacts C ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧ VarifoldTendsto (fun n ↦ blowUp V x (r n)) C :=
  Iff.rfl

/-- A varifold tangent is finite on compact sets. -/
theorem IsVarifoldTangent.isFiniteMeasureOnCompacts (h : IsVarifoldTangent V x C) :
    IsFiniteMeasureOnCompacts C :=
  h.1

/-- The radii in the definition of a varifold tangent can be taken positive and strictly
decreasing. -/
theorem IsVarifoldTangent.exists_strictAnti (h : IsVarifoldTangent V x C) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      VarifoldTendsto (fun n ↦ blowUp V x (r n)) C := by
  obtain ⟨-, r, hr, hC⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually self_mem_nhdsWithin)
  have hs : Tendsto (fun n ↦ r (n + N)) atTop (𝓝[>] 0) := (tendsto_add_atTop_iff_nat N).2 hr
  have hpos (n : ℕ) : 0 < r (n + N) := hN _ (Nat.le_add_left _ _)
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_inv_nhdsGT_zero.comp hs)
  refine ⟨fun n ↦ r (φ n + N), fun m n hmn ↦ ?_, fun n ↦ hpos _,
    (hs.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop,
    hC.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)⟩
  exact (inv_lt_inv₀ (hpos _) (hpos _)).1 (hmono hmn)

/-- If all sufficiently small dilations of `V` at `x` agree with one varifold `V'`, then `V'` is
the only varifold tangent of `V` at `x`. -/
theorem isVarifoldTangent_iff_eq_of_eventually_blowUp_eq [BorelSpace E]
    {V' : Measure ((⊤ : Opens E) × grassmannian ℝ E k)} [IsFiniteMeasureOnCompacts V']
    (h : ∀ᶠ r in 𝓝[>] 0, blowUp V x r = V') : IsVarifoldTangent V x C ↔ C = V' := by
  have hconst {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
      VarifoldTendsto (fun n ↦ blowUp V x (r n)) V' :=
    varifoldTendsto_iff.2 fun f ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [hr.eventually h] with n hn
      rw [hn]
  refine ⟨fun ⟨_, r, hr, hC⟩ ↦ hC.unique (hconst hr), ?_⟩
  rintro rfl
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  exact ⟨inferInstance, _, hr, hconst hr⟩

/-- The zero varifold has only the varifold tangent `0`. -/
@[simp]
theorem isVarifoldTangent_zero_iff [BorelSpace E] :
    IsVarifoldTangent (0 : Measure (W × grassmannian ℝ E k)) x C ↔ C = 0 :=
  isVarifoldTangent_iff_eq_of_eventually_blowUp_eq (by simp)

/-- The product of a sequence tending to `0` from the right with a positive number. -/
private theorem tendsto_mul_const_nhdsGT_zero (hr : Tendsto r atTop (𝓝[>] 0)) {ρ : ℝ}
    (hρ : 0 < ρ) : Tendsto (fun n ↦ r n * ρ) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using
    (hr.mono_right nhdsWithin_le_nhds).mul_const ρ, ?_⟩
  filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn using mul_pos hn hρ

variable [BorelSpace E]

/-- Multiples of varifold tangents are varifold tangents of the multiples. -/
theorem IsVarifoldTangent.smul (h : IsVarifoldTangent V x C) (c : ℝ≥0) :
    IsVarifoldTangent (c • V) x (c • C) := by
  obtain ⟨_, r, hr, hC⟩ := h
  refine ⟨inferInstance, r, hr, varifoldTendsto_iff.2 fun f ↦ ?_⟩
  simpa only [blowUp_smul, integral_smul_nnreal_measure] using (hC.tendsto_integral f).const_smul c

/-- **The set of varifold tangents is invariant under dilations about `0`.** -/
theorem IsVarifoldTangent.blowUp (h : IsVarifoldTangent V x C) {s : ℝ} (hs : 0 < s) :
    IsVarifoldTangent V x (blowUp C 0 s) := by
  obtain ⟨_, r, hr, hC⟩ := h
  refine ⟨isFiniteMeasureOnCompacts_blowUp C 0 hs, _, tendsto_mul_const_nhdsGT_zero hr hs,
    varifoldTendsto_iff.2 fun f ↦ ?_⟩
  refine ((varifoldTendsto_blowUp hC 0 hs).tendsto_integral f).congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
  rw [blowUp_blowUp V x (le_of_lt hn) s]

/-! ### Varifold tangents are local -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A compact set of pairs lies over a ball about `0`. -/
private theorem exists_forall_norm_fst_lt {K : Set ((⊤ : Opens E) × grassmannian ℝ E k)}
    (hK : IsCompact K) : ∃ R > 0, ∀ q ∈ K, ‖(q.1 : E)‖ < R := by
  obtain ⟨R, hR, hsub⟩ := ((hK.image continuous_fst).image
    continuous_subtypeVal).isBounded.subset_ball_lt 0 0
  exact ⟨R, hR, fun q hq ↦ mem_ball_zero_iff.1
    (hsub (mem_image_of_mem _ (mem_image_of_mem _ hq)))⟩

/-- **Dilations at a point are local.** Restricting `V` to the pairs over a neighbourhood of `x`
does not change the limit of its dilations at `x`. -/
theorem varifoldTendsto_blowUp_restrict_iff {U : Set E} (hU : U ∈ 𝓝 x)
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    VarifoldTendsto (fun n ↦ blowUp (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' U))) x (r n)) C ↔
      VarifoldTendsto (fun n ↦ blowUp V x (r n)) C := by
  simp only [varifoldTendsto_iff]
  refine forall_congr' fun f ↦ tendsto_congr' ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨R, hR, hfR⟩ := exists_forall_norm_fst_lt f.hasCompactSupport.isCompact
  filter_upwards [hr.eventually self_mem_nhdsWithin,
    (tendsto_mul_const_nhdsGT_zero hr hR).eventually (Ioo_mem_nhdsGT hε)] with n hn hnε
  rw [blowUp_restrict V x (ne_of_gt hn)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
  refine image_eq_zero_of_notMem_tsupport fun hqf ↦ hq (hεU ?_)
  rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hn)]
  exact (mul_lt_mul_of_pos_left (hfR q hqf) hn).trans hnε.2

/-- **Varifold tangents at a point are local**: they are not changed by restricting the varifold to
the pairs over a neighbourhood of `x`. -/
theorem isVarifoldTangent_restrict_iff {U : Set E} (hU : U ∈ 𝓝 x) :
    IsVarifoldTangent (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' U))) x C ↔
      IsVarifoldTangent V x C :=
  and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun hr ↦
    varifoldTendsto_blowUp_restrict_iff hU hr

/-- The varifold tangents at `x` of the restriction of `V` to an open set `W' ∋ x` are those of
`V`. -/
theorem isVarifoldTangent_restrictOpens_iff {W' : Opens E} (h : W' ≤ W) (hx : x ∈ W') :
    IsVarifoldTangent (restrictOpens V h) x C ↔ IsVarifoldTangent V x C := by
  have hblow (s : ℝ) : Euclidean.blowUp (restrictOpens V h) x s =
      Euclidean.blowUp (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' (W' : Set E)))) x s := by
    rw [blowUp_def, blowUp_def, ← map_restrictOpens h, Measure.map_map (by fun_prop)
      (measurableEmbedding_inclusion_prodMap h).measurable]
    rfl
  rw [← isVarifoldTangent_restrict_iff (V := V) (W'.isOpen.mem_nhds hx)]
  simp only [isVarifoldTangent_iff, hblow]

/-! ### Masses of balls -/

/-- The mass of a ball about `0` for a dilation, through the density ratio of the varifold. -/
private theorem blowUp_preimage_ball (V : Measure (W × grassmannian ℝ E k)) (x : E) {s ρ : ℝ}
    (hs : 0 < s) :
    Euclidean.blowUp V x s (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball (0 : E) ρ)) =
      (weight V).densityRatio k x (s * ρ) * (unitBallVolume k * ENNReal.ofReal ρ ^ k) := by
  rw [← weight_apply measurableSet_ball, weight_blowUp, ← Measure.densityRatio_blowUp hs,
    Measure.densityRatio_mul_unitBallVolume_mul_pow]

/-- **The masses of a varifold tangent are bounded by the upper density**: `‖C‖(B_ρ(0))` is at most
`Θ^{*k}(‖V‖, x) ω_k ρᵏ`. -/
theorem IsVarifoldTangent.weight_ball_le (h : IsVarifoldTangent V x C) (ρ : ℝ) :
    weight C (ball 0 ρ) ≤
      (weight V).upperDensity k x * (unitBallVolume k * ENNReal.ofReal ρ ^ k) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [ball_eq_empty.2 hρ]
  obtain ⟨_, r, hr, hC⟩ := h
  have hr' := tendsto_mul_const_nhdsGT_zero hr hρ
  rw [weight_apply measurableSet_ball]
  calc C (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball (0 : E) ρ))
      ≤ liminf (fun n ↦ Euclidean.blowUp V x (r n)
          (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball (0 : E) ρ))) atTop :=
        hC.le_liminf_measure
          (isOpen_ball.preimage (continuous_subtypeVal.comp continuous_fst))
    _ = liminf (fun n ↦ (unitBallVolume k * ENNReal.ofReal ρ ^ k) *
          (weight V).densityRatio k x (r n * ρ)) atTop := by
        refine liminf_congr ?_
        filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
        rw [blowUp_preimage_ball V x hn, mul_comm]
    _ ≤ limsup (fun n ↦ (unitBallVolume k * ENNReal.ofReal ρ ^ k) *
          (weight V).densityRatio k x (r n * ρ)) atTop := liminf_le_limsup
    _ = (unitBallVolume k * ENNReal.ofReal ρ ^ k) *
          limsup (fun n ↦ (weight V).densityRatio k x (r n * ρ)) atTop :=
        ENNReal.limsup_const_mul_of_ne_top (unitBallVolume_mul_ofReal_pow_ne_top k ρ)
    _ ≤ (weight V).upperDensity k x * (unitBallVolume k * ENNReal.ofReal ρ ^ k) := by
        rw [mul_comm, Measure.upperDensity_def]
        gcongr
        exact limsup_le_limsup_of_le hr'

/-- When the density ratios of `V` at `x` are bounded over all radii, so are the masses of its
dilations over each compact set. -/
private theorem exists_forall_blowUp_le_of_densityRatio_le {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ ρ, (weight V).densityRatio k x ρ ≤ c) {K : Set ((⊤ : Opens E) × grassmannian ℝ E k)}
    (hK : IsCompact K) : ∃ a ≠ ∞, ∀ s > 0, Euclidean.blowUp V x s K ≤ a := by
  obtain ⟨R, -, hKR⟩ := exists_forall_norm_fst_lt hK
  refine ⟨c * (unitBallVolume k * ENNReal.ofReal R ^ k),
    ENNReal.mul_ne_top hc (unitBallVolume_mul_ofReal_pow_ne_top k R), fun s hs ↦ ?_⟩
  calc Euclidean.blowUp V x s K
      ≤ Euclidean.blowUp V x s (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball (0 : E) R)) :=
        measure_mono fun q hq ↦ mem_ball_zero_iff.2 (hKR q hq)
    _ ≤ _ := by
        rw [blowUp_preimage_ball V x hs]
        gcongr
        exact h _

/-- **Existence of varifold tangents.** If the upper density `Θ^{*k}(‖V‖, x)` is finite, then every
sequence of radii `r_n > 0` tending to `0` has a subsequence along which the dilations `V_{x,r_n}`
converge to a varifold tangent of `V` at `x`. No assumption is made on the first variation of `V`
(Simon, *Lectures on Geometric Measure Theory*, §42). -/
theorem exists_isVarifoldTangent (hfin : (weight V).upperDensity k x ≠ ∞)
    (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∃ (C : Measure ((⊤ : Opens E) × grassmannian ℝ E k)) (φ : ℕ → ℕ), StrictMono φ ∧
      VarifoldTendsto (fun n ↦ Euclidean.blowUp V x (r (φ n))) C ∧ IsVarifoldTangent V x C := by
  -- Replace `V` by its restriction to a small ball, whose density ratios are bounded.
  obtain ⟨δ, hδ, c, hc, hle⟩ := Measure.exists_forall_densityRatio_restrict_ball_le hfin
  rw [← weight_restrict measurableSet_ball] at hle
  set V' := V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball x δ))
  obtain ⟨C, φ, hC, hφ, -, hlim⟩ := exists_subseq_varifoldTendsto
    (fun n ↦ Euclidean.blowUp V' x (r n)) (S := Euclidean.blowUp V' x '' Ioi 0)
    (fun K hK ↦ by
      obtain ⟨a, ha, hKa⟩ := exists_forall_blowUp_le_of_densityRatio_le hc hle hK
      exact ne_top_of_le_ne_top ha (iSup₂_le (forall_mem_image.2 hKa)))
    (Eventually.frequently <| by
      filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn using mem_image_of_mem _ hn)
  have hrφ := hr.comp hφ.tendsto_atTop
  have := (varifoldTendsto_blowUp_restrict_iff (ball_mem_nhds x hδ) hrφ).1 hlim
  exact ⟨C, φ, hφ, this, hC, _, hrφ, this⟩

/-- The dilations at a point of `W` of a varifold on `W` can be replaced by those of its restriction
to a small ball, which are finite measures. -/
private theorem exists_ball_forall_isFiniteMeasure_blowUp_restrict [IsFiniteMeasureOnCompacts V]
    (hx : x ∈ W) : ∃ δ > 0, ∀ s > 0, IsFiniteMeasure
      (Euclidean.blowUp (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball x δ))) x s) := by
  obtain ⟨δ, hδ, hδW⟩ := nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hx)
  refine ⟨δ, hδ, fun s hs ↦ ⟨?_⟩⟩
  rw [blowUp_apply_univ, Measure.restrict_apply_univ, ← weight_apply measurableSet_ball]
  exact ENNReal.mul_lt_top (by simp [hs]) (weight_ball_ne_top hδW).lt_top

/-- Half of the formula for the ball masses of a varifold tangent. The density `θ` may be `∞`. -/
private theorem IsVarifoldTangent.le_weight_ball [IsFiniteMeasureOnCompacts V]
    (h : IsVarifoldTangent V x C) (hx : x ∈ W) {θ : ℝ≥0∞} (hθ : (weight V).HasDensity k x θ)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) :
    θ * (unitBallVolume k * ENNReal.ofReal σ ^ k) ≤ weight C (ball 0 ρ) := by
  obtain ⟨_, r, hr, hC⟩ := h
  -- Restrict `V` to a small ball, so that its dilations are finite.
  obtain ⟨δ, hδ, hfinite⟩ := exists_ball_forall_isFiniteMeasure_blowUp_restrict (V := V) hx
  set V' := V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball x δ)) with hV'
  have hθ' : (weight V').HasDensity k x θ := by
    rwa [hV', weight_restrict measurableSet_ball,
      Measure.hasDensity_restrict_iff (ball_mem_nhds x hδ)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually self_mem_nhdsWithin)
  set s : ℕ → ℝ := fun n ↦ r (n + N)
  have hs : Tendsto s atTop (𝓝[>] 0) := (tendsto_add_atTop_iff_nat N).2 hr
  have hpos (n : ℕ) : 0 < s n := hN _ (Nat.le_add_left _ _)
  have (n : ℕ) : IsFiniteMeasure (Euclidean.blowUp V' x (s n)) := hfinite _ (hpos n)
  have hC' : VarifoldTendsto (fun n ↦ Euclidean.blowUp V' x (s n)) C :=
    (varifoldTendsto_blowUp_restrict_iff (ball_mem_nhds x hδ) hs).2
      (hC.comp (tendsto_add_atTop_nat N))
  -- The mass of the closed ball of radius `σ` is at least the limit of the masses of the dilations.
  have hK : IsCompact {q : (⊤ : Opens E) × grassmannian ℝ E k | (q.1 : E) ∈ closedBall 0 σ} :=
    isCompact_setOf_coe_fst_mem (isCompact_closedBall 0 σ) (by simp)
  have hlim : Tendsto (fun n ↦ Euclidean.blowUp V' x (s n)
      (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball (0 : E) σ))) atTop
      (𝓝 (θ * (unitBallVolume k * ENNReal.ofReal σ ^ k))) := by
    simp_rw [blowUp_preimage_ball V' x (hpos _)]
    exact ENNReal.Tendsto.mul_const
      ((Measure.hasDensity_iff.1 hθ').comp (tendsto_mul_const_nhdsGT_zero hs hσ))
      (.inr (unitBallVolume_mul_ofReal_pow_ne_top k σ))
  calc θ * (unitBallVolume k * ENNReal.ofReal σ ^ k)
      ≤ limsup (fun n ↦ Euclidean.blowUp V' x (s n) {q | (q.1 : E) ∈ closedBall 0 σ}) atTop :=
        hlim.limsup_eq.symm.trans_le (limsup_le_limsup (.of_forall fun n ↦
          measure_mono fun q hq ↦ ball_subset_closedBall hq))
    _ ≤ C {q | (q.1 : E) ∈ closedBall 0 σ} := hC'.limsup_measure_le hK
    _ ≤ weight C (ball 0 ρ) := by
        rw [weight_apply measurableSet_ball]
        exact measure_mono fun q hq ↦ closedBall_subset_ball hσρ hq

section HasDensity

variable [IsFiniteMeasureOnCompacts V] {θ : ℝ≥0∞}

/-- If `V` has a varifold tangent at a point `x ∈ W` where its density exists, then this density is
finite. -/
theorem IsVarifoldTangent.density_ne_top (h : IsVarifoldTangent V x C) (hx : x ∈ W)
    (hθ : (weight V).HasDensity k x θ) : θ ≠ ∞ := by
  rintro rfl
  have := h.isFiniteMeasureOnCompacts
  have hle := h.le_weight_ball hx hθ one_pos one_lt_two
  rw [ENNReal.top_mul (unitBallVolume_mul_ofReal_pow_ne_zero k one_pos), top_le_iff] at hle
  exact weight_ball_ne_top (by simp) hle

/-- **The ball masses of a varifold tangent.** If the density `θ = Θ^k(‖V‖, x)` exists at `x ∈ W`,
then every varifold tangent `C` of `V` at `x` has `‖C‖(B_ρ(0)) = θ ω_k ρᵏ` for every `ρ > 0`. -/
theorem IsVarifoldTangent.weight_ball_eq (h : IsVarifoldTangent V x C) (hx : x ∈ W)
    (hθ : (weight V).HasDensity k x θ) {ρ : ℝ} (hρ : 0 < ρ) :
    weight C (ball 0 ρ) = θ * (unitBallVolume k * ENNReal.ofReal ρ ^ k) := by
  refine le_antisymm (hθ.upperDensity_eq ▸ h.weight_ball_le ρ) ?_
  have hcont : Continuous fun σ : ℝ ↦ θ * (unitBallVolume k * ENNReal.ofReal σ ^ k) :=
    (ENNReal.continuous_const_mul (h.density_ne_top hx hθ)).comp <|
      (ENNReal.continuous_const_mul (unitBallVolume_ne_top k)).comp <|
        (ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal
  refine le_of_tendsto ((hcont.tendsto ρ).mono_left (nhdsWithin_le_nhds (s := Iio ρ))) ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with σ hσ using h.le_weight_ball hx hθ hσ.1 hσ.2

/-- The density ratios at `0` of a varifold tangent are constant, equal to the density of `V` at
`x`. -/
theorem IsVarifoldTangent.densityRatio_weight_zero (h : IsVarifoldTangent V x C) (hx : x ∈ W)
    (hθ : (weight V).HasDensity k x θ) {ρ : ℝ} (hρ : 0 < ρ) :
    (weight C).densityRatio k 0 ρ = θ := by
  rw [Measure.densityRatio_eq_measure_ball_div, h.weight_ball_eq hx hθ hρ,
    ENNReal.mul_div_cancel_right (unitBallVolume_mul_ofReal_pow_ne_zero k hρ)
      (unitBallVolume_mul_ofReal_pow_ne_top k ρ)]

/-- **A varifold tangent has the density of the varifold**: `Θ^k(‖C‖, 0) = Θ^k(‖V‖, x)`. -/
theorem IsVarifoldTangent.hasDensity_weight_zero (h : IsVarifoldTangent V x C) (hx : x ∈ W)
    (hθ : (weight V).HasDensity k x θ) : (weight C).HasDensity k 0 θ :=
  Measure.hasDensity_iff.2 <| tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (h.densityRatio_weight_zero hx hθ (mem_Ioi.1 hρ)).symm

end HasDensity

/-- At a point of density `0` the only varifold tangent is `0`. -/
theorem isVarifoldTangent_iff_eq_zero_of_hasDensity_zero (hθ : (weight V).HasDensity k x 0) :
    IsVarifoldTangent V x C ↔ C = 0 := by
  have hzero {C : Measure ((⊤ : Opens E) × grassmannian ℝ E k)} (h : IsVarifoldTangent V x C) :
      C = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← weight_univ, ← iUnion_ball_nat_succ (0 : E),
      measure_iUnion_null_iff]
    intro n
    exact nonpos_iff_eq_zero.1 <| (h.weight_ball_le _).trans_eq (by
      rw [hθ.upperDensity_eq, zero_mul])
  refine ⟨hzero, ?_⟩
  rintro rfl
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨C, -, -, -, hC⟩ := exists_isVarifoldTangent
    (hθ.upperDensity_eq ▸ ENNReal.zero_ne_top) hr
  exact hzero hC ▸ hC

/-! ### Stationarity and dilation invariance -/

/-- **Varifold tangents are stationary** at a point where `ρ^{1-k} ‖δV‖(B_ρ(x)) → 0` as `ρ ↓ 0`.
Nothing is assumed of `δV` away from `x`. -/
theorem IsVarifoldTangent.isStationary [IsFiniteMeasureOnCompacts V] (h : IsVarifoldTangent V x C)
    (hx : x ∈ W)
    (hδ : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ))
      (𝓝[>] 0) (𝓝 0)) : IsStationary C := by
  obtain ⟨_, r, hr, hC⟩ := h
  refine isStationary_iff.2 fun Y ↦ ?_
  obtain ⟨c, hc⟩ := Y.contDiff.continuous.bounded_above_of_compact_support Y.hasCompactSupport
  obtain ⟨R, hR, hYR⟩ := Y.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  have hlim := hC.tendsto_integral (tangentialDivergenceCc Y)
  simp only [coe_tangentialDivergenceCc] at hlim
  rw [firstVariation_apply]
  refine tendsto_nhds_unique hlim ?_
  have hrR := tendsto_mul_const_nhdsGT_zero hr hR
  have hδ' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hδ.comp hrR)
  have hbound : Tendsto (fun n ↦ c * R ^ (k - 1 : ℤ) * (ENNReal.ofReal ((r n * R) ^ (1 - k : ℤ)) *
      firstVariationMass V (ball x (r n * R))).toReal) atTop (𝓝 0) := by
    simpa using hδ'.const_mul (c * R ^ (k - 1 : ℤ))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hr.eventually self_mem_nhdsWithin, hrR.eventually (Ioo_mem_nhdsGT hε),
    (hδ.comp hrR).eventually_lt_const ENNReal.zero_lt_top] with n (hn : 0 < r n) hnε hfin
  have hpos : 0 < (r n * R) ^ (1 - k : ℤ) := zpow_pos (mul_pos hn hR) _
  have hne : firstVariationMass V (ball x (r n * R)) ≠ ∞ := fun htop ↦ by
    simp [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne'] at hfin
  refine (abs_integral_tangentialDivergence_blowUp_le hn ((ball_subset_ball hnε.2.le).trans hεW)
    hne Y.contDiff Y.hasCompactSupport hYR hc).trans_eq ?_
  have hRR : R ^ (k - 1 : ℤ) * R ^ (1 - k : ℤ) = 1 := by
    rw [← zpow_add₀ hR.ne']
    simp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le, mul_zpow]
  linear_combination (-(c * r n ^ (1 - k : ℤ) *
    (firstVariationMass V (ball x (r n * R))).toReal)) * hRR

/-- The decay `ρ^{1-k} ‖δV‖(B_ρ(x)) → 0` holds at every point of `W` near which the total first
variation is bounded by a multiple of the weight, as it is when the generalized mean curvature is
bounded and there is no boundary part. -/
theorem tendsto_ofReal_zpow_mul_firstVariationMass_ball [IsFiniteMeasureOnCompacts V] {Λ : ℝ≥0}
    (hx : x ∈ W) (hδ : ∀ᶠ ρ in 𝓝[>] 0, firstVariationMass V (ball x ρ) ≤ Λ * weight V (ball x ρ)) :
    Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc, hc'⟩ := exists_between (upperDensity_lt_top hx hδ)
  rw [Measure.upperDensity_def] at hc
  have hlim : Tendsto (fun ρ : ℝ ↦ Λ * (c * unitBallVolume k) * ENNReal.ofReal ρ) (𝓝[>] 0)
      (𝓝 0) := by
    have : Λ * (c * unitBallVolume k) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hc'.ne (unitBallVolume_ne_top k))
    simpa [Function.comp_def] using
      (((ENNReal.continuous_const_mul this).comp ENNReal.continuous_ofReal).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hδ, eventually_lt_of_limsup_lt hc, self_mem_nhdsWithin] with ρ hρδ hρc
    (hρ : 0 < ρ)
  calc ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ)
      ≤ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) *
          (Λ * (c * (unitBallVolume k * ENNReal.ofReal ρ ^ k))) := by
        gcongr
        refine hρδ.trans ?_
        rw [← Measure.densityRatio_mul_unitBallVolume_mul_pow _ k x ρ]
        gcongr
    _ = Λ * (c * unitBallVolume k) *
          (ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * ENNReal.ofReal ρ ^ k) := by ring
    _ = Λ * (c * unitBallVolume k) * ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (zpow_nonneg hρ.le _), ← zpow_natCast,
          ← zpow_add₀ hρ.ne']
        simp

/-- **Varifold tangents of a stationary varifold are stationary.** -/
theorem IsStationary.isStationary_of_isVarifoldTangent [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hx : x ∈ W) (h : IsVarifoldTangent V x C) : IsStationary C :=
  h.isStationary hx (by simp [hV.firstVariationMass_eq_zero])

section Cone

variable [IsFiniteMeasureOnCompacts V] {θ : ℝ≥0∞}

/-- **Varifold tangents are radial.** If the density `Θ^k(‖V‖, x)` exists and
`ρ^{1-k} ‖δV‖(B_ρ(x)) → 0`, then for almost every `(y, P)` of a varifold tangent the plane `P`
contains the position vector `y`. -/
theorem IsVarifoldTangent.ae_apply_fst_eq (h : IsVarifoldTangent V x C) (hx : x ∈ W)
    (hθ : (weight V).HasDensity k x θ)
    (hδ : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ p ∂C, (p.2 : E →L[ℝ] E) p.1 = p.1 := by
  have := h.isFiniteMeasureOnCompacts
  have hC := h.isStationary hx hδ
  have hratio (σ : ℝ) (hσ : 0 < σ) : σ ^ (-(k : ℤ)) * (weight C).real (ball 0 σ) =
      θ.toReal * (unitBallVolume k).toReal := by
    rw [measureReal_def, h.weight_ball_eq hx hθ hσ, zpow_neg, zpow_natCast]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hσ.le]
    field_simp
  have hball (n : ℕ) : ∀ᵐ p ∂C, ‖(p.1 : E)‖ < n + 1 → (p.2 : E →L[ℝ] E) p.1 = p.1 := by
    have := hC.ae_apply_sub_eq_sub_of_forall_zpow_mul_weight_real_ball_eq (x := 0) (ρ := n + 1)
      (by simp) fun σ hσ ↦ (hratio σ hσ.1).trans (hratio _ (by positivity)).symm
    simpa using this
  filter_upwards [ae_all_iff.2 hball] with p hp
  exact hp _ (Nat.lt_floor_add_one _)

/-- **The weight of a varifold tangent is dilation invariant**: if the density `Θ^k(‖V‖, x)` exists
and `ρ^{1-k} ‖δV‖(B_ρ(x)) → 0`, then every blow-up of `‖C‖` at `0` is `‖C‖`. -/
theorem IsVarifoldTangent.blowUp_weight_zero (h : IsVarifoldTangent V x C) (hx : x ∈ W)
    (hθ : (weight V).HasDensity k x θ)
    (hδ : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ))
      (𝓝[>] 0) (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    (weight C).blowUp k 0 s = weight C := by
  have := h.isFiniteMeasureOnCompacts
  simpa using (h.isStationary hx hδ).blowUp_weight_eq_map_sub (x := 0)
    (by simpa using h.ae_apply_fst_eq hx hθ hδ) hs

/-- **The weight of a varifold tangent is dilation invariant**, on sets:
`‖C‖(s A) = sᵏ ‖C‖(A)` for `s > 0` and every set `A`. -/
theorem IsVarifoldTangent.weight_smul_set (h : IsVarifoldTangent V x C) (hx : x ∈ W)
    (hθ : (weight V).HasDensity k x θ)
    (hδ : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ (1 - k : ℤ)) * firstVariationMass V (ball x ρ))
      (𝓝[>] 0) (𝓝 0)) {s : ℝ} (hs : 0 < s) (A : Set E) :
    weight C (s • A) = ENNReal.ofReal s ^ k * weight C A := by
  have hs₀ : ENNReal.ofReal s ^ k ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hs).ne'
  have hemb : MeasurableEmbedding fun y : E ↦ s⁻¹ • (y - 0) := by
    simpa using (Measure.blowUpDilation (0 : E) hs.ne').measurableEmbedding
  have hpre : (fun y : E ↦ s⁻¹ • (y - 0)) ⁻¹' A = s • A := by
    simpa using preimage_smul_inv₀ hs.ne' A
  have := congrArg (· A) (h.blowUp_weight_zero hx hθ hδ hs)
  simp only [Measure.blowUp_def, smul_apply, hemb.map_apply, hpre, smul_eq_mul] at this
  rw [← this, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel hs₀
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]

end Cone

end Euclidean
