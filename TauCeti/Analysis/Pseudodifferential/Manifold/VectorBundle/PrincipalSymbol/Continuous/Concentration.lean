/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency
import Mathlib.Topology.UniformSpace.Dini

/-!
# Homogeneous symbols concentrating on a ray of covectors

Let `E` and `F` be complex vector bundles with finite-dimensional fibres over a manifold `M`
modelled on `ℝⁿ`, let `ξ₀` be a nonzero covector at `x₀ ∈ M` and `L : E_{x₀} → F_{x₀}` a linear map.
This file constructs smooth homogeneous symbols `a₀, a₁, …` of degree `0` from `E` to `F` that equal
`L` on the ray of `ξ₀` and decay geometrically off this ray:
`a_k(x, ξ) = q(x, ξ) ^ k a₀(x, ξ)` with `0 ≤ q(x, ξ) < 1`. In a chart and frames near `x₀`,

`a_k(y, η) = β(y)² exp(-k (|y - y₀|² + |η/|η| - η₀/|η₀||²)) L`

for a cutoff `β` with `β(y₀) = 1`, where `L` is read in the frames.

If a symbol `s` of degree `m` annihilates `L`, that is `s(x₀, ξ₀) ∘ L = 0`, then the symbols
`s ∘ a_k` decay geometrically at every covector, the ray of `ξ₀` included, and likewise for
`a_k ∘ s` when `L ∘ s(x₀, ξ₀) = 0`
(`TauCeti.exists_forall_apply_eq_smul_of_concentrating`). By Dini's theorem such a
sequence tends to `0` uniformly over compact sets of positions and nonzero frequencies. So a
homogeneous symbol that is not injective, or not surjective, at a nonzero covector is almost a zero
divisor, uniformly on the unit covectors.

Two of these symbols already give interpolation at two covectors `ξ₀`, `ξ₁` at `x₀` on distinct
rays: since `a₁ = q a₀` at `ξ₁` for some `q < 1`, the symbol `(1 - q)⁻¹ (a₁ - q a₀)` equals `L` at
`ξ₀` and vanishes at `ξ₁`. Sums of such symbols take prescribed values at `ξ₀` and `ξ₁`
(`TauCeti.exists_mem_sectionHomogeneousCotangentSymbols_apply_eq_and_apply_eq`).

## Main results

* `TauCeti.exists_concentrating_mem_sectionHomogeneousCotangentSymbols`: the symbols `a_k`.
* `TauCeti.exists_mem_sectionHomogeneousCotangentSymbols_apply_eq_and_apply_eq`: a smooth
  homogeneous symbol of any degree can take prescribed values at two covectors on distinct rays.
* `TauCeti.exists_forall_apply_eq_smul_of_concentrating`: the images of the `a_k` under linear maps
  that annihilate `L` along the ray decay geometrically everywhere.
* `TauCeti.eventually_forall_norm_chartFrameReading_lt_of_geometric`: a sequence of continuous
  homogeneous symbols decaying geometrically at every covector tends to `0` uniformly over compact
  sets of positions and nonzero frequencies.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 and §19.5.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ}

open Bundle.Trivialization (chartFrameDomain chartFrameReading chartFrameReading_apply)

/-- **Geometric decay is uniform on compact sets.** Let `s₀, s₁, …` be continuous homogeneous
symbols such that at every covector `s_k(x, ξ) = q ^ k s₀(x, ξ)` for a number `0 ≤ q < 1` depending
on `(x, ξ)`. Then the readings of `s_k` in a chart and frames tend to `0` uniformly over every
compact set of positions and nonzero frequencies. -/
theorem eventually_forall_norm_chartFrameReading_lt_of_geometric
    {s : ℕ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : ∀ k, s k ∈ continuousSectionHomogeneousCotangentSymbols n V E W F m)
    (hgeo : ∀ x ξ, ∃ q ∈ Ico (0 : ℝ) 1, ∀ k, s k x ξ = ((q ^ k : ℝ) : ℂ) • s 0 x ξ)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {Q : Set (CoordinateSpace n × CoordinateSpace n)} (hQ : IsCompact Q)
    (hQt : Q ⊆ chartFrameDomain t t' c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z ∈ Q, ‖chartFrameReading t t' c (s k) z‖ < ε := by
  have hread (z : CoordinateSpace n × CoordinateSpace n) : ∃ q ∈ Ico (0 : ℝ) 1, ∀ k,
      ‖chartFrameReading t t' c (s k) z‖ = q ^ k * ‖chartFrameReading t t' c (s 0) z‖ := by
    obtain ⟨q, hq, h⟩ := hgeo (c.symm z.1)
      ((innerSL ℝ z.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm z.1)))
    refine ⟨q, hq, fun k ↦ ?_⟩
    rw [chartFrameReading_apply, h, map_smul, ← chartFrameReading_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq.1 k)]
  have hunif := Antitone.tendstoUniformlyOn_of_forall_tendsto (f := fun _ ↦ (0 : ℝ))
    (F := fun k z ↦ ‖chartFrameReading t t' c (s k) z‖) hQ
    (fun k ↦ (((mem_continuousSectionHomogeneousCotangentSymbols_iff.1 (hs k)).2.2 c hc t t').mono
      hQt).norm)
    (fun z _ k l hkl ↦ by
      obtain ⟨q, hq, h⟩ := hread z
      dsimp only
      rw [h k, h l]
      gcongr ?_ * _
      exact pow_le_pow_of_le_one hq.1 hq.2.le hkl)
    continuousOn_const fun z _ ↦ by
      obtain ⟨q, hq, h⟩ := hread z
      have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const
        ‖chartFrameReading t t' c (s 0) z‖
      rw [zero_mul] at hlim
      exact hlim.congr fun k ↦ (h k).symm
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε] with k hk z hz
  simpa using hk z hz

/-! ### Geometric decay of annihilated concentrating families -/

section Geometric

variable {M' : Type*} {C : M' → Type*} [∀ x, SMul ℝ (C x)] {E' Q : M' → Type*}
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)] [∀ x, AddCommGroup (Q x)]
  [∀ x, Module ℂ (Q x)]

/-- **Annihilated concentrating families decay geometrically.** Let `a_k(x, ξ)` equal `L` on the
ray of `ξ₀` at `x₀` and decay geometrically off this ray, and let `f(x, ξ)` be linear maps with
`f(x₀, r ξ₀) L = 0` for every `r > 0`. Then `f(x, ξ) a_k(x, ξ)` decays geometrically at every
`(x, ξ)`. Taking `f(x, ξ) a = s(x, ξ) ∘ a` or `a ∘ s(x, ξ)` for a homogeneous symbol `s`, the
symbols `s ∘ a_k` decay geometrically if `s(x₀, ξ₀) ∘ L = 0`, and the symbols `a_k ∘ s` do if
`L ∘ s(x₀, ξ₀) = 0`. -/
theorem exists_forall_apply_eq_smul_of_concentrating {f : (x : M') → C x → E' x →ₗ[ℂ] Q x}
    {x₀ : M'} {ξ₀ : C x₀} {L : E' x₀} (hL : ∀ r : ℝ, 0 < r → f x₀ (r • ξ₀) L = 0)
    {a : ℕ → (x : M') → C x → E' x}
    (haL : ∀ k (r : ℝ), 0 < r → a k x₀ (r • ξ₀) = L)
    (hgeo : ∀ x ξ, (∃ r : ℝ, 0 < r ∧ (⟨x, ξ⟩ : Σ x, C x) = ⟨x₀, r • ξ₀⟩) ∨
      ∃ q ∈ Ico (0 : ℝ) 1, ∀ k, a k x ξ = ((q ^ k : ℝ) : ℂ) • a 0 x ξ) (x : M') (ξ : C x) :
    ∃ q ∈ Ico (0 : ℝ) 1, ∀ k, f x ξ (a k x ξ) = ((q ^ k : ℝ) : ℂ) • f x ξ (a 0 x ξ) := by
  obtain ⟨r, hr, h⟩ | ⟨q, hq, h⟩ := hgeo x ξ
  · cases h
    refine ⟨0, ⟨le_rfl, one_pos⟩, fun k ↦ ?_⟩
    rw [haL k r hr, haL 0 r hr, hL r hr, smul_zero]
  · exact ⟨q, hq, fun k ↦ by rw [h k, map_smul]⟩

end Geometric

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ W]
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- The homogeneous symbol of degree `0` on `ℝⁿ` with value `exp(-(|y - y₀|² + |ω - ω₀|²)) ^ k A`
at the position `y` and the unit frequency `ω`. -/
private def concentratingSymbol (y₀ ω₀ : CoordinateSpace n) (A : V →L[ℂ] W) (k : ℕ) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W 0 :=
  .ofSphere 0 (fun p ↦ (Real.exp (-(‖p.1 - y₀‖ ^ 2 + ‖p.2 - ω₀‖ ^ 2)) ^ k) • A) <| by
    refine ContDiff.contDiffOn ?_
    have h₁ : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦ ‖p.1 - y₀‖ ^ 2 :=
      (contDiff_fst.sub contDiff_const).norm_sq ℝ
    have h₂ : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n ↦ ‖p.2 - ω₀‖ ^ 2 :=
      (contDiff_snd.sub contDiff_const).norm_sq ℝ
    exact ((Real.contDiff_exp.comp (h₁.add h₂).neg).pow k).smul contDiff_const

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem coefficient_concentratingSymbol (y₀ ω₀ : CoordinateSpace n) (A : V →L[ℂ] W) (k : ℕ)
    (y : CoordinateSpace n) {η : CoordinateSpace n} (hη : η ≠ 0) :
    (concentratingSymbol y₀ ω₀ A k).coefficient (y, η) =
      (Real.exp (-(‖y - y₀‖ ^ 2 + ‖‖η‖⁻¹ • η - ω₀‖ ^ 2)) ^ k) • A := by
  rw [concentratingSymbol, HomogeneousSymbol.coefficient_ofSphere_of_ne_zero _ _ hη,
    Real.rpow_zero, one_smul]

/-- The frequency in a chart `c` of a covector at `x`. -/
private def chartFreq (c : OpenPartialHomeomorph M (CoordinateSpace n)) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) : CoordinateSpace n :=
  (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x).inverse)

section Chart

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-- The principal symbol of the chart quantization, localized by a cutoff `β`, of the symbols
concentrating at the position `y₀` and the unit frequency `ω₀`. -/
private theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_concentratingSymbol
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {β : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hβ : c.symm '' tsupport β ⊆ t'.baseSet)
    (hβ' : c.symm '' tsupport β ⊆ t.baseSet) (y₀ ω₀ : CoordinateSpace n) (A : V →L[ℂ] W) (k : ℕ)
    {x : M} (hx : x ∈ c.source) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (u : E x) :
    sectionClassicalPrincipalSymbol 0 (c.sectionChartQuantization hc t t' β β hβ hβ'
        (ClassicalSymbol.ofHomogeneous default (concentratingSymbol y₀ ω₀ A k))) x ξ u =
      ((β (c x) * β (c x) : ℝ) : ℂ) •
        ((Real.exp (-(‖c x - y₀‖ ^ 2 + ‖‖chartFreq c x ξ‖⁻¹ • chartFreq c x ξ - ω₀‖ ^ 2)) ^ k : ℝ) :
          ℂ) • t'.symmL ℂ x (A (t.continuousLinearMapAt ℂ x u)) := by
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization hc t t' β β
    _ _ _ hx, ClassicalSymbol.principal_ofHomogeneous, coefficient_concentratingSymbol _ _ _ _ _
      (toDual_symm_comp_inverse_mvfderiv_ne_zero hc₁ hx hξ), _root_.smul_apply]
  by_cases hβx : β (c x) = 0
  · simp [hβx]
  have hxt' : x ∈ t'.baseSet := hβ ⟨c x, subset_tsupport _ hβx, c.left_inv hx⟩
  rw [← t'.symmL_apply (R := ℂ) hxt', ← Complex.coe_smul, map_smul, chartFreq]

end Chart

/-- **Symbols concentrating on a ray.** For a nonzero covector `ξ₀` at `x₀` and a linear map
`L : E_{x₀} → F_{x₀}` there are smooth homogeneous symbols `a₀, a₁, …` of degree `0` with
`a_k(x₀, r ξ₀) = L` for `r > 0`, and, at every covector `(x, ξ)` which is not on this ray,
`a_k(x, ξ) = q ^ k a₀(x, ξ)` for a number `0 ≤ q < 1`. -/
theorem exists_concentrating_mem_sectionHomogeneousCotangentSymbols (x₀ : M)
    {ξ₀ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x₀ →L[ℝ] ℝ} (hξ₀ : ξ₀ ≠ 0)
    (L : E x₀ →ₗ[ℂ] F x₀) :
    ∃ a : ℕ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x,
      (∀ k, a k ∈ sectionHomogeneousCotangentSymbols n V E W F 0) ∧
      (∀ k (r : ℝ), 0 < r → a k x₀ (r • ξ₀) = L) ∧
      ∀ x ξ, (∃ r : ℝ, 0 < r ∧
          (⟨x, ξ⟩ : Σ x : M, TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) = ⟨x₀, r • ξ₀⟩) ∨
        ∃ q ∈ Ico (0 : ℝ) 1, ∀ k, a k x ξ = ((q ^ k : ℝ) : ℂ) • a 0 x ξ := by
  set c := chartAt (CoordinateSpace n) x₀
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x₀
  have hc₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n)) (n := 1) x₀
  have hx₀ : x₀ ∈ c.source := mem_chart_source _ x₀
  set t := trivializationAt V E x₀
  set t' := trivializationAt W F x₀
  have ht : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt V E x₀
  have ht' : x₀ ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x₀
  obtain ⟨β, hβ, hβ1⟩ := TestFunction.exists_tsupport_subset_apply_eq (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (c.tendsto_symm hx₀
      ((t.open_baseSet.inter t'.open_baseSet).mem_nhds ⟨ht, ht'⟩)) (c.map_source hx₀) (1 : ℝ)
  replace hβ := image_subset_iff.2 hβ
  set ω₀ := ‖chartFreq c x₀ ξ₀‖⁻¹ • chartFreq c x₀ ξ₀ with hω₀
  set A := t.frameReading ℂ t' x₀ L with hA
  let P (k : ℕ) := c.sectionChartQuantization hc t t' β β (hβ.trans inter_subset_right)
    (hβ.trans inter_subset_left)
    (ClassicalSymbol.ofHomogeneous default (concentratingSymbol (c x₀) ω₀ A k))
  have hσ (k : ℕ) {x} (hx : x ∈ c.source) {ξ} (hξ : ξ ≠ 0) (u : E x) :=
    sectionClassicalPrincipalSymbol_sectionChartQuantization_concentratingSymbol hc t t'
      (hβ.trans inter_subset_right) (hβ.trans inter_subset_left) (c x₀) ω₀ A k hx hξ u
  refine ⟨fun k ↦ sectionClassicalPrincipalSymbol 0 (P k),
    fun _ ↦ sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols,
    fun k r hr ↦ ?_, fun x ξ ↦ ?_⟩
  · ext u
    have hdir : ‖chartFreq c x₀ (r • ξ₀)‖⁻¹ • chartFreq c x₀ (r • ξ₀) = ω₀ :=
      (inv_norm_smul_toDual_symm_comp_inverse_mvfderiv_eq_iff hc₁ hx₀).2 ⟨r, hr, rfl⟩
    rw [hσ k hx₀ (smul_ne_zero hr.ne' hξ₀), hβ1, hdir, hA, Trivialization.frameReading_apply,
      t.symmL_continuousLinearMapAt ht, t'.symmL_continuousLinearMapAt ht']
    simp
  by_cases hx : x ∈ c.source
  swap
  · have h0 (k) : sectionClassicalPrincipalSymbol 0 (P k) x ξ = 0 :=
      c.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem hc _ _ _ _ _ _ _ hx ξ
    exact .inr ⟨0, ⟨le_rfl, one_pos⟩, fun k ↦ by simp only [h0, smul_zero]⟩
  by_cases hξ : ξ = 0
  · exact .inr ⟨0, ⟨le_rfl, one_pos⟩, fun k ↦ by
      simp only [hξ, sectionClassicalPrincipalSymbol_zero_covector, smul_zero]⟩
  by_cases hray : c x = c x₀ ∧ ‖chartFreq c x ξ‖⁻¹ • chartFreq c x ξ = ω₀
  · obtain rfl := c.injOn hx hx₀ hray.1
    obtain ⟨r, hr, rfl⟩ :=
      (inv_norm_smul_toDual_symm_comp_inverse_mvfderiv_eq_iff hc₁ hx).1 (hray.2.trans hω₀)
    exact .inl ⟨r, hr, rfl⟩
  refine .inr ⟨Real.exp (-(‖c x - c x₀‖ ^ 2 + ‖‖chartFreq c x ξ‖⁻¹ • chartFreq c x ξ - ω₀‖ ^ 2)),
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (neg_lt_zero.2 ?_)⟩, fun k ↦ ?_⟩
  · refine lt_of_le_of_ne (by positivity) fun h ↦ hray ?_
    simpa [add_eq_zero_iff_of_nonneg_left, sub_eq_zero] using h.symm
  · ext u
    rw [LinearMap.smul_apply, hσ k hx hξ, hσ 0 hx hξ, pow_zero, Complex.ofReal_one, one_smul,
      smul_comm]

/-- **Interpolation at two covectors on distinct rays.** For covectors `ξ₀`, `ξ₁` at `x₀` that are
not on the same ray, in particular nonzero, every real `m` and linear maps
`L₀, L₁ : E_{x₀} → F_{x₀}` there is a smooth homogeneous symbol of degree `m` with value `L₀` at
`ξ₀` and `L₁` at `ξ₁`. On a common ray homogeneity relates the two values. -/
theorem exists_mem_sectionHomogeneousCotangentSymbols_apply_eq_and_apply_eq (m : ℝ) (x₀ : M)
    {ξ₀ ξ₁ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x₀ →L[ℝ] ℝ} (h : ¬ SameRay ℝ ξ₀ ξ₁)
    (L₀ L₁ : E x₀ →ₗ[ℂ] F x₀) :
    ∃ s ∈ sectionHomogeneousCotangentSymbols n V E W F m, s x₀ ξ₀ = L₀ ∧ s x₀ ξ₁ = L₁ := by
  have hξ₀ : ξ₀ ≠ 0 := fun h0 ↦ h (h0 ▸ SameRay.zero_left _)
  have hξ₁ : ξ₁ ≠ 0 := fun h0 ↦ h (h0 ▸ SameRay.zero_right _)
  -- In degree `0`, with value `0` at `η`: the combination `(1 - q)⁻¹ (a₁ - q a₀)` of two
  -- concentrating symbols, where `a₁ = q a₀` at `η`.
  have key {ξ η : TangentSpace 𝓘(ℝ, CoordinateSpace n) x₀ →L[ℝ] ℝ} (hξ : ξ ≠ 0)
      (hξη : ¬ SameRay ℝ ξ η) (L : E x₀ →ₗ[ℂ] F x₀) :
      ∃ s ∈ sectionHomogeneousCotangentSymbols n V E W F 0, s x₀ ξ = L ∧ s x₀ η = 0 := by
    obtain ⟨a, ha, haL, hdecay⟩ :=
      exists_concentrating_mem_sectionHomogeneousCotangentSymbols (V := V) (W := W) x₀ hξ L
    have haξ (k : ℕ) : a k x₀ ξ = L := by simpa using haL k 1 one_pos
    obtain ⟨r, hr, hη⟩ | ⟨q, hq, hη⟩ := hdecay x₀ η
    · -- `η` is not on the ray of `ξ`.
      exact absurd (eq_of_heq (Sigma.mk.inj hη).2 ▸ SameRay.sameRay_pos_smul_right ξ hr) hξη
    · have hq1 : (1 - q : ℂ) ≠ 0 := by
        exact_mod_cast (sub_pos.2 hq.2).ne'
      refine ⟨(1 - q : ℂ)⁻¹ • (a 1 - (q : ℂ) • a 0), Submodule.smul_mem _ _
        (sub_mem (ha 1) (Submodule.smul_mem _ _ (ha 0))), ?_, ?_⟩
      · simp only [Pi.smul_apply, Pi.sub_apply, haξ]
        rw [show L - (q : ℂ) • L = (1 - q : ℂ) • L by module, inv_smul_smul₀ hq1]
      · simp [hη 1]
  -- Multiply by a scalar symbol of degree `m` that vanishes neither at `ξ₀` nor at `ξ₁`.
  obtain ⟨A, -, hA⟩ :=
    exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_ne_zero (n := n) m x₀
  obtain ⟨s, hs, hs₀, hs₁⟩ := key hξ₀ h ((classicalPrincipalSymbol m A x₀ ξ₀)⁻¹ • L₀)
  obtain ⟨s', hs', hs₁', hs₀'⟩ :=
    key hξ₁ (mt SameRay.symm h) ((classicalPrincipalSymbol m A x₀ ξ₁)⁻¹ • L₁)
  have hmem := smul_mem_sectionHomogeneousCotangentSymbols
    (classicalPrincipalSymbol_mem_homogeneousCotangentSymbols (m := m) (P := A)) (add_mem hs hs')
  rw [add_zero] at hmem
  refine ⟨_, hmem, ?_, ?_⟩
  · simp [hs₀, hs₀', smul_inv_smul₀ (hA ξ₀ hξ₀)]
  · simp [hs₁, hs₁', smul_inv_smul₀ (hA ξ₁ hξ₁)]

end TauCeti
