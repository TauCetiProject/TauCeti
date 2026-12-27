/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.Subspace

/-!
# Tangent spaces with multiplicity of Euclidean varifolds

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open and `V` a `k`-varifold on
`W`. For a `k`-plane `T ∈ G(E, k)` and `θ ∈ (0, ∞)`, the varifold `V` has **tangent space `T` with
multiplicity `θ`** at `x` when the dilations `V_{x,r}` (`Euclidean.blowUp`) converge to
`θ v(T, 1)` as `r → 0⁺` (`Euclidean.HasTangentSpace`). Here `v(T, 1)` is the rectifiable varifold of
the plane `T` with multiplicity one, on all of `E` (`Euclidean.rectifiableVarifold`): its weight is
`μHE[k]⌞T` and its plane is `T` at every point.

This is a statement about the varifold, not only about its weight: by
`Euclidean.HasTangentSpace.hasApproxTangentSpace_weight` the weight `‖V‖` then has approximate
tangent space `T` with multiplicity `θ` at `x`, but not conversely. A line `ℝu` through `0` that
carries at each of its points a fixed line orthogonal to `u` has weight `μHE[1]⌞ℝu`, which has
approximate tangent space `ℝu` at `0`, while the varifold has no tangent space at `0`.

## Main results

* `Euclidean.hasTangentSpace_iff_forall_varifoldTendsto`: the convergence of the dilations along
  every sequence of radii `r_n → 0⁺`.
* `Euclidean.HasTangentSpace.hasApproxTangentSpace_weight`: the weight has approximate tangent space
  `T` with multiplicity `θ`, and so `Θ^k(‖V‖, x) = θ`
  (`Euclidean.HasTangentSpace.hasDensity_weight`).
* `Euclidean.HasTangentSpace.unique`: the tangent space and the multiplicity are unique; underlying
  it, `θ v(T, 1)` determines `T` and `θ` (`Euclidean.smul_rectifiableVarifold_range_inj`).
* `Euclidean.HasTangentSpace.isVarifoldTangent_iff`: if `V` has tangent space `T` with
  multiplicity `θ` at `x`, then `θ v(T, 1)` is its only varifold tangent at `x`.
* `Euclidean.hasTangentSpace_of_forall_isVarifoldTangent`: conversely, at a point of finite upper
  density, if every varifold tangent of `V` is `θ v(T, 1)`, then `V` has tangent space `T` with
  multiplicity `θ`; `Euclidean.hasTangentSpace_iff_forall_isVarifoldTangent` combines the two.
  This is how tangent spaces are found in the proof of Allard's rectifiability theorem.
* `Euclidean.hasTangentSpace_restrict_iff` (locality) and `Euclidean.HasTangentSpace.smul`.
* `Euclidean.hasTangentSpace_smul_rectifiableVarifold_range`: `θ v(T, 1)` has tangent space `T`
  with multiplicity `θ` at every point of `T`; it is its own dilation there
  (`Euclidean.blowUp_rectifiableVarifold_range`).

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972).
* L. Simon, *Lectures on Geometric Measure Theory*, 38.1–38.2 and §42.
-/

public section

open MeasureTheory Set TopologicalSpace Filter Topology Metric TauCeti Module
open scoped ENNReal NNReal CompactlySupported

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {x : E}
  {V : Measure (W × grassmannian ℝ E k)} {C : Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
  {T T₁ T₂ : grassmannian ℝ E k} {θ θ₁ θ₂ : ℝ≥0}

/-! ### The varifold of a plane -/

private theorem countablyRectifiable_range (T : grassmannian ℝ E k) :
    CountablyRectifiable k ((T : E →L[ℝ] E).range : Set E) := by
  simpa [grassmannian.finrank_range T.property] using (T : E →L[ℝ] E).range.countablyRectifiable

private theorem nullMeasurableSet_range (T : grassmannian ℝ E k) :
    NullMeasurableSet ((T : E →L[ℝ] E).range : Set E) μHE[k] :=
  (T : E →L[ℝ] E).range.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet

private theorem isTangentPlaneField_range (T : grassmannian ℝ E k) :
    IsTangentPlaneField k ((T : E →L[ℝ] E).range : Set E)
      fun _ ↦ (T : E →L[ℝ] E).range := by
  simpa [grassmannian.finrank_range T.property] using (T : E →L[ℝ] E).range.isTangentPlaneField

private theorem isLocallyFiniteMeasure_restrict_range (T : grassmannian ℝ E k) :
    IsLocallyFiniteMeasure (μHE[k].restrict ((T : E →L[ℝ] E).range : Set E)) := by
  have h : IsLocallyFiniteMeasure (μHE[finrank ℝ (T : E →L[ℝ] E).range].restrict
    ((T : E →L[ℝ] E).range : Set E)) := inferInstance
  rwa [grassmannian.finrank_range T.property] at h

/-- The weight of the varifold `v(T, 1)` of a `k`-plane `T` on `W` is `μHE[k]⌞(T ∩ W)`. -/
theorem weight_rectifiableVarifold_range (T : grassmannian ℝ E k) :
    weight (rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1) =
      μHE[k].restrict ((T : E →L[ℝ] E).range ∩ W) := by
  rw [weight_rectifiableVarifold (countablyRectifiable_range T) (nullMeasurableSet_range T),
    withDensity_one]

/-- The varifold `v(T, 1)` of a `k`-plane `T` is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_rectifiableVarifold_range (T : grassmannian ℝ E k) :
    IsFiniteMeasureOnCompacts (rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1) := by
  have := isLocallyFiniteMeasure_restrict_range T
  refine (isFiniteMeasureOnCompacts_rectifiableVarifold_iff (countablyRectifiable_range T)
    (nullMeasurableSet_range T)).2 fun K hK _ ↦ ?_
  rw [Pi.one_def, setLIntegral_one, inter_comm, ← Measure.restrict_apply hK.measurableSet]
  exact hK.measure_lt_top.ne

/-- Almost every plane of `v(T, 1)` is `T`. -/
theorem ae_snd_eq_rectifiableVarifold_range (T : grassmannian ℝ E k) :
    ∀ᵐ p ∂rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1, p.2 = T :=
  ((eq_rectifiableVarifold_iff (countablyRectifiable_range T) (nullMeasurableSet_range T)
    (P := fun _ ↦ T) measurable_const (isTangentPlaneField_range T)).1 rfl).2

/-- **A plane is its own dilation**: at a point `x` of the `k`-plane `T`, every dilation of
`v(T, 1)` with `r > 0` is `v(T, 1)`. -/
theorem blowUp_rectifiableVarifold_range (hx : x ∈ (T : E →L[ℝ] E).range) {r : ℝ} (hr : 0 < r) :
    blowUp (rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) x r =
      rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1 := by
  refine (eq_rectifiableVarifold_iff (countablyRectifiable_range T) (nullMeasurableSet_range T)
    (P := fun _ ↦ T) measurable_const (isTangentPlaneField_range T)).2 ⟨?_, ?_⟩
  · have h := (T : E →L[ℝ] E).range.toAffineSubspace.blowUp_euclideanHausdorffMeasure_restrict
      (k := k) (by simpa using hx) hr
    rw [Submodule.toAffineSubspace_direction, Submodule.coe_toAffineSubspace] at h
    rw [weight_blowUp, weight_rectifiableVarifold_range, Opens.coe_top, inter_univ, h,
      withDensity_one]
  · rw [blowUp_def]
    refine Measure.ae_smul_measure ((ae_map_iff (by fun_prop)
      (isClosed_eq continuous_snd continuous_const).measurableSet).2 ?_) _
    exact ae_snd_eq_rectifiableVarifold_range T

/-- The weight of `θ v(T, 1)` on `E` is `θ μHE[k]⌞T`. -/
private theorem weight_smul_rectifiableVarifold_range (T : grassmannian ℝ E k) (θ : ℝ≥0) :
    weight (θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) =
      θ • μHE[k].restrict ((T : E →L[ℝ] E).range : Set E) := by
  rw [ENNReal.smul_def, weight_smul, weight_rectifiableVarifold_range, Opens.coe_top, inter_univ,
    ← ENNReal.smul_def]

/-- For `θ ≠ 0`, the weight `θ μHE[k]⌞T` of `θ v(T, 1)` has approximate tangent space `T` with
multiplicity `θ` at `0`. -/
private theorem hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (hθ : θ ≠ 0) :
    (weight (θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1)).HasApproxTangentSpace
      0 (T : E →L[ℝ] E).range θ := by
  have h := AffineSubspace.hasApproxTangentSpace_smul_euclideanHausdorffMeasure_restrict
    (A := (T : E →L[ℝ] E).range.toAffineSubspace) (x := 0) (by simp) hθ
  rwa [Submodule.toAffineSubspace_direction, Submodule.coe_toAffineSubspace,
    grassmannian.finrank_range T.property, ← weight_smul_rectifiableVarifold_range] at h

/-- The varifold `θ v(T, 1)` of a `k`-plane with multiplicity `θ ≠ 0` is not zero. -/
theorem smul_rectifiableVarifold_range_ne_zero (hθ : θ ≠ 0) :
    θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1 ≠ 0 := by
  intro h
  -- Otherwise the zero measure would have density `θ` at `0`.
  have hd := hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (T := T) hθ
  rw [h, weight_zero] at hd
  replace hd := hd.hasDensity
  exact hθ (by exact_mod_cast hd.unique (Measure.hasDensity_zero _ 0))

/-- **A plane varifold determines its plane and multiplicity**: for `θ₁ ≠ 0`,
`θ₁ v(T₁, 1) = θ₂ v(T₂, 1)` exactly when `T₁ = T₂` and `θ₁ = θ₂`. -/
theorem smul_rectifiableVarifold_range_inj (hθ₁ : θ₁ ≠ 0) :
    θ₁ • rectifiableVarifold k ⊤ ((T₁ : E →L[ℝ] E).range : Set E) 1 =
        θ₂ • rectifiableVarifold k ⊤ ((T₂ : E →L[ℝ] E).range : Set E) 1 ↔
      T₁ = T₂ ∧ θ₁ = θ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  have hθ₂ : θ₂ ≠ 0 := by
    rintro rfl
    exact smul_rectifiableVarifold_range_ne_zero hθ₁ (h.trans (zero_smul _ _))
  -- The weights of both sides have approximate tangent spaces `Tᵢ` with multiplicities `θᵢ` at `0`.
  have h₁ := hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (T := T₁) hθ₁
  have h₂ := hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (T := T₂) hθ₂
  rw [← h] at h₂
  have := isLocallyFiniteMeasure_restrict_range T₁
  rw [weight_smul_rectifiableVarifold_range] at h₁ h₂
  obtain ⟨hT, hθ⟩ := h₁.unique h₂
  exact ⟨grassmannian.ext_range hT, hθ⟩

/-! ### Tangent spaces -/

/-- A `k`-varifold `V` on `W` has **tangent space** the `k`-plane `T` **with multiplicity**
`θ ∈ (0, ∞)` at `x` when its dilations `V_{x,r}` converge to `θ v(T, 1)` as `r → 0⁺`, against every
compactly supported continuous function on `E × G(E, k)` (Simon, *Lectures on Geometric Measure
Theory*, 38.1). Here `v(T, 1)` is the varifold on `E` of the plane `T` with multiplicity one. It is
meant for a point `x ∈ W`. -/
@[mk_iff]
structure HasTangentSpace (V : Measure (W × grassmannian ℝ E k)) (x : E)
    (T : grassmannian ℝ E k) (θ : ℝ≥0) : Prop where
  /-- The multiplicity is positive. -/
  ne_zero : θ ≠ 0
  /-- The dilations converge to `θ v(T, 1)` against compactly supported continuous functions. -/
  tendsto_integral (f : C_c((⊤ : Opens E) × grassmannian ℝ E k, ℝ)) :
    Tendsto (fun r ↦ ∫ q, f q ∂blowUp V x r) (𝓝[>] 0)
      (𝓝 (∫ q, f q ∂(θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1)))

/-- **Tangent spaces through sequences.** `V` has tangent space `T` with multiplicity `θ ≠ 0` at
`x` exactly when `V_{x,r_n} → θ v(T, 1)` along every sequence of radii `r_n → 0⁺`. -/
theorem hasTangentSpace_iff_forall_varifoldTendsto : HasTangentSpace V x T θ ↔ θ ≠ 0 ∧
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) → VarifoldTendsto (fun n ↦ blowUp V x (r n))
      (θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) := by
  rw [hasTangentSpace_iff]
  exact and_congr_right fun _ ↦ ⟨fun h r hr ↦ varifoldTendsto_iff.2 fun f ↦ (h f).comp hr,
    fun h f ↦ tendsto_iff_seq_tendsto.2 fun r hr ↦ (h r hr).tendsto_integral f⟩

/-- Along every sequence of radii `r_n → 0⁺`, the dilations converge to `θ v(T, 1)`. -/
theorem HasTangentSpace.varifoldTendsto (h : HasTangentSpace V x T θ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[>] 0)) : VarifoldTendsto (fun n ↦ blowUp V x (r n))
      (θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) :=
  (hasTangentSpace_iff_forall_varifoldTendsto.1 h).2 r hr

/-- **The weight has an approximate tangent space** (Simon, *Lectures on Geometric Measure Theory*,
38.2). If `V` has tangent space `T` with multiplicity `θ` at `x`, then the weight `‖V‖` has
approximate tangent space `T` with multiplicity `θ` at `x`. -/
theorem HasTangentSpace.hasApproxTangentSpace_weight (h : HasTangentSpace V x T θ) :
    (weight V).HasApproxTangentSpace x (T : E →L[ℝ] E).range θ := by
  refine ⟨h.ne_zero, fun f ↦ ?_⟩
  -- Test the dilations of `V` with `f` composed with the projection to `E`.
  let g : C_c((⊤ : Opens E) × grassmannian ℝ E k, ℝ) :=
    { toFun q := f q.1
      continuous_toFun := by fun_prop
      hasCompactSupport' := HasCompactSupport.intro
        (isCompact_setOf_coe_fst_mem f.hasCompactSupport (by simp))
        fun _ hq ↦ image_eq_zero_of_notMem_tsupport hq }
  have hg (B : Measure ((⊤ : Opens E) × grassmannian ℝ E k)) :
      ∫ q, g q ∂B = ∫ y, f y ∂weight B :=
    (integral_weight f.continuous.aestronglyMeasurable).symm
  have hlim := h.tendsto_integral g
  simp only [hg, weight_blowUp, weight_smul_rectifiableVarifold_range,
    integral_smul_nnreal_measure] at hlim
  rwa [grassmannian.finrank_range T.property]

/-- **The multiplicity is the density.** If `V` is finite on compact sets and has tangent space `T`
with multiplicity `θ` at `x ∈ W`, then `Θ^k(‖V‖, x) = θ`. -/
theorem HasTangentSpace.hasDensity_weight [IsFiniteMeasureOnCompacts V]
    (h : HasTangentSpace V x T θ) (hx : x ∈ W) : (weight V).HasDensity k x θ := by
  -- Near `x` the weight is finite, and has the same approximate tangent space.
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hx)
  have hU : ball x δ ∈ 𝓝 x := ball_mem_nhds x hδ
  have : IsFiniteMeasure ((weight V).restrict (ball x δ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (weight_ball_ne_top hδW).lt_top⟩
  have h' := (h.hasApproxTangentSpace_weight.congr_restrict hU
    (by rw [Measure.restrict_restrict measurableSet_ball, inter_self])).hasDensity
  rw [grassmannian.finrank_range T.property] at h'
  exact (Measure.hasDensity_restrict_iff hU).1 h'

/-- A varifold with a tangent space at `x ∈ W` has finite upper density there. -/
theorem HasTangentSpace.upperDensity_ne_top [IsFiniteMeasureOnCompacts V]
    (h : HasTangentSpace V x T θ) (hx : x ∈ W) : (weight V).upperDensity k x ≠ ∞ := by
  rw [(h.hasDensity_weight hx).upperDensity_eq]
  exact ENNReal.coe_ne_top

/-- **Uniqueness of tangent spaces.** A varifold has at most one tangent space at a point, with at
most one multiplicity. -/
theorem HasTangentSpace.unique (h₁ : HasTangentSpace V x T₁ θ₁) (h₂ : HasTangentSpace V x T₂ θ₂) :
    T₁ = T₂ ∧ θ₁ = θ₂ := by
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  exact (smul_rectifiableVarifold_range_inj h₁.ne_zero).1
    ((h₁.varifoldTendsto hr).unique (h₂.varifoldTendsto hr))

/-- **Tangent spaces are local**: they are not changed by restricting the varifold to the pairs
over a neighbourhood of `x`. -/
theorem hasTangentSpace_restrict_iff {U : Set E} (hU : U ∈ 𝓝 x) :
    HasTangentSpace (V.restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' U))) x T θ ↔
      HasTangentSpace V x T θ := by
  simp only [hasTangentSpace_iff_forall_varifoldTendsto]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun hr ↦
    varifoldTendsto_blowUp_restrict_iff hU hr

/-- Multiplying a varifold by `c ≠ 0` multiplies the multiplicities of its tangent spaces by
`c`. -/
theorem HasTangentSpace.smul (h : HasTangentSpace V x T θ) {c : ℝ≥0} (hc : c ≠ 0) :
    HasTangentSpace (c • V) x T (c * θ) := by
  refine ⟨mul_ne_zero hc h.ne_zero, fun f ↦ ?_⟩
  simpa only [blowUp_smul, integral_smul_nnreal_measure, mul_smul] using
    (h.tendsto_integral f).const_smul c

/-- **The plane is its own tangent space**: `θ v(T, 1)` has tangent space `T` with multiplicity
`θ ≠ 0` at every point of `T`. -/
theorem hasTangentSpace_smul_rectifiableVarifold_range (hx : x ∈ (T : E →L[ℝ] E).range)
    (hθ : θ ≠ 0) :
    HasTangentSpace (θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) x T θ := by
  refine ⟨hθ, fun f ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [blowUp_smul, blowUp_rectifiableVarifold_range hx hr]

/-! ### Tangent spaces and varifold tangents -/

/-- If `V` has tangent space `T` with multiplicity `θ` at `x`, then `θ v(T, 1)` is the only
varifold tangent of `V` at `x`. -/
theorem HasTangentSpace.isVarifoldTangent_iff (h : HasTangentSpace V x T θ) :
    IsVarifoldTangent V x C ↔
      C = θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1 := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · obtain ⟨_, r, hr, hlim⟩ := Euclidean.isVarifoldTangent_iff.1 hC
    exact hlim.unique (h.varifoldTendsto hr)
  · rintro rfl
    obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
    exact Euclidean.isVarifoldTangent_iff.2 ⟨inferInstance, r, hr, h.varifoldTendsto hr⟩

/-- **Tangent spaces from varifold tangents.** At a point of finite upper density, if every varifold
tangent of `V` is `θ v(T, 1)` with `θ ≠ 0`, then `V` has tangent space `T` with multiplicity `θ`:
every sequence of dilations has a subsequence converging to `θ v(T, 1)`. -/
theorem hasTangentSpace_of_forall_isVarifoldTangent (hθ : θ ≠ 0)
    (hfin : (weight V).upperDensity k x ≠ ∞)
    (h : ∀ C, IsVarifoldTangent V x C →
      C = θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) :
    HasTangentSpace V x T θ := by
  refine ⟨hθ, fun f ↦ tendsto_of_subseq_tendsto fun r hr ↦ ?_⟩
  obtain ⟨C, φ, -, hlim, hC⟩ := exists_isVarifoldTangent hfin hr
  exact ⟨φ, h C hC ▸ hlim.tendsto_integral f⟩

/-- **Tangent spaces are unique varifold tangents.** For a varifold finite on compact sets and
`x ∈ W`, `V` has tangent space `T` with multiplicity `θ` at `x` exactly when `θ ≠ 0`, the upper
density `Θ^{*k}(‖V‖, x)` is finite, and every varifold tangent of `V` at `x` is `θ v(T, 1)`. -/
theorem hasTangentSpace_iff_forall_isVarifoldTangent [IsFiniteMeasureOnCompacts V] (hx : x ∈ W) :
    HasTangentSpace V x T θ ↔ θ ≠ 0 ∧ (weight V).upperDensity k x ≠ ∞ ∧
      ∀ C, IsVarifoldTangent V x C →
        C = θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1 :=
  ⟨fun h ↦ ⟨h.ne_zero, h.upperDensity_ne_top hx, fun _ ↦ h.isVarifoldTangent_iff.1⟩,
    fun ⟨hθ, hfin, h⟩ ↦ hasTangentSpace_of_forall_isVarifoldTangent hθ hfin h⟩

end Euclidean
