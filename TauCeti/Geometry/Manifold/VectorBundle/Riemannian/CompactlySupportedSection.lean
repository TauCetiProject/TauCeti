/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Section
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Approximation
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.MeasureTheory.Integral.InnerSection
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Compactly supported `C^n` sections of a Riemannian vector bundle

Let `E` be a `C^n` vector bundle with continuous fibre norms over a manifold `M`, `n ≤ ∞`. A `C^n`
section of compact support, an element of `ContMDiffSection.compactlySupported I F n E`, is a
compactly supported continuous section (`ContMDiffSection.coe_mem_compactlySupportedSections`): its
closed support is that of its fibre norm (`ContMDiffSection.tsupport_eq_tsupport_norm`). These
sections are dense in the continuous ones in a form that respects supports and bounds: a compactly
supported continuous section `X` with `‖X‖ ≤ r` and support in an open set `U` is a uniform limit
of `C^n` sections `Y` with `‖Y‖ ≤ r` and supports in one compact subset of `U`
(`TauCeti.exists_contMDiff_norm_sub_le`).

Consequently a linear functional `T` on the compactly supported `C^n` sections that is bounded on
each compact set, `sup {T X | ‖X‖ ≤ 1, supp X ⊆ K} < ∞`, extends to the compactly supported
continuous sections, with the same suprema over open sets
(`TauCeti.exists_extend_contMDiffSection`). The extension is the only one that is bounded on
compact sets (`TauCeti.eq_of_forall_apply_contMDiffSection_eq`). The Riesz representation theorem
applies to it:
`T X = ∫ ⟪η x, X x⟫ dμ(x)` for a measure `μ` finite on compact sets and a section `η` of norm one
(`TauCeti.exists_apply_eq_integral_inner_contMDiffSection`). The pair `(μ, η)` is unique
(`TauCeti.measure_eq_and_ae_eq_of_apply_eq_integral_inner_contMDiffSection`). First order
operators that are integrated against `C¹` fields, such as the first variation of a varifold, give
functionals that are defined on `C¹` sections only.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (I : ModelWithCorners ℝ EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

variable {I} in
/-- A compactly supported `C^n` section is a compactly supported continuous section. -/
theorem _root_.ContMDiffSection.coe_mem_compactlySupportedSections [∀ x, NormedSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : WithTop ℕ∞} {s : Cₛ^n⟮I; F, E⟯}
    (hs : s ∈ ContMDiffSection.compactlySupported I F n E) :
    ⇑s ∈ compactlySupportedSections F E :=
  mem_compactlySupportedSections_iff.2 ⟨s.contMDiff.continuous, by
    rw [HasCompactSupport, ← s.tsupport_eq_tsupport_norm]
    exact ContMDiffSection.mem_compactlySupported.1 hs⟩

section Extension

variable [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (n : ℕ∞) [ContMDiffVectorBundle n F E I]

variable {I n} {X : ∀ x, E x}

/-! ### Approximation -/

variable [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ContinuousFiberNorm F E]

variable (I n) in
/-- A continuous section is a uniform limit of `C^n` sections. -/
theorem exists_contMDiff_norm_sub_lt (hX : Continuous fun x ↦ TotalSpace.mk' F x (X x)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Y : Cₛ^n⟮I; F, E⟯, ∀ x, ‖Y x - X x‖ < ε := by
  suffices hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x, E x,
      ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) U ∧
        ∀ x ∈ U, s x ∈ Metric.ball (X x) ε by
    obtain ⟨Y, hY⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (F_fiber := F) (n := n) E
      (fun x ↦ Metric.ball (X x) ε) (fun x ↦ convex_ball _ _) hloc
    exact ⟨Y, fun x ↦ mem_ball_iff_norm.1 (hY x)⟩
  intro x₀
  -- Near `x₀`, take the section whose coordinates are those of `X x₀`.
  let e := trivializationAt F E x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let s (x : M) : E x := e.symm x (e ⟨x₀, X x₀⟩).2
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) e.baseSet := by
    refine e.contMDiffOn_section_baseSet_iff.2
      ((contMDiffOn_const (c := (e ⟨x₀, X x₀⟩).2)).congr fun x hx ↦ ?_)
    simp only [s, e.apply_mk_symm hx]
  have hs₀ : s x₀ = X x₀ := e.symm_apply_apply_mk hx₀ (X x₀)
  have hcont : ContinuousAt (fun x ↦ ‖s x + -X x‖) x₀ :=
    ((hs.continuousOn.continuousAt (e.open_baseSet.mem_nhds hx₀)).add_section ℝ
      (Continuous.neg_section ℝ hX).continuousAt).norm_bundle_of_continuousFiberNorm
  have hlt : ∀ᶠ x in 𝓝 x₀, ‖s x + -X x‖ < ε :=
    hcont.eventually (gt_mem_nhds (by simpa [hs₀] using hε))
  refine ⟨e.baseSet ∩ {x | ‖s x + -X x‖ < ε}, inter_mem (e.open_baseSet.mem_nhds hx₀) hlt, s,
    hs.mono inter_subset_left, fun x hx ↦ mem_ball_iff_norm.2 ?_⟩
  rw [sub_eq_add_neg]
  exact hx.2

variable (I n) in
/-- **Approximation with bounds and supports.** A compactly supported continuous section `X` with
`‖X‖ ≤ r` and support in an open set `U` is a uniform limit of `C^n` sections `Y` with `‖Y‖ ≤ r`
whose supports lie in one compact subset of `U` containing the support of `X`. -/
theorem exists_contMDiff_norm_sub_le (hX : X ∈ compactlySupportedSections F E) {U : Set M}
    (hU : IsOpen U) (hXU : tsupport (fun x ↦ ‖X x‖) ⊆ U) {r : ℝ} (hr : ∀ x, ‖X x‖ ≤ r) :
    ∃ K ⊆ U, IsCompact K ∧ tsupport (fun x ↦ ‖X x‖) ⊆ K ∧
      ∀ ε > 0, ∃ Y : Cₛ^n⟮I; F, E⟯, Y.tsupport ⊆ K ∧ (∀ x, ‖Y x - X x‖ ≤ ε) ∧ ∀ x, ‖Y x‖ ≤ r := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hXK, hKU⟩ := exists_compact_between
    (hasCompactSupport_of_mem_compactlySupportedSections hX) hU hXU
  refine ⟨K, hKU, hK, hXK.trans interior_subset, fun ε hε ↦ ?_⟩
  obtain ⟨Z, hZX⟩ := exists_contMDiff_norm_sub_lt I n
    (continuous_of_mem_compactlySupportedSections hX) (half_pos hε)
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := n)
    (isClosed_tsupport _) hXK
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  -- Cut `Z` off outside `K`, and rescale so that the bound `r` is preserved.
  set c := r / (r + δ)
  have hclose (x : M) : ‖χ x • Z x - X x‖ ≤ δ := by
    by_cases hx : x ∈ tsupport fun x ↦ ‖X x‖
    · rw [hχ1.self_of_nhdsSet x hx, one_smul]
      exact (hZX x).le
    · have hX0 : X x = 0 := eq_zero_of_notMem_tsupport_norm hx
      have hZ0 := (hZX x).le
      rw [hX0, sub_zero] at hZ0 ⊢
      rw [norm_smul, Real.norm_of_nonneg (hχ x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x).2).trans hZ0
  let Y : Cₛ^n⟮I; F, E⟯ :=
    ⟨fun x ↦ c • χ x • Z x, (χ.contMDiff.smul_section Z.contMDiff).const_smul_section⟩
  refine ⟨Y, (ContMDiffSection.tsupport_subset_iff hK.isClosed).2 fun x hx ↦ by
      simp [Y, hχ0 x hx],
    fun x ↦ (norm_smul_sub_le_and_norm_smul_le hδ (hr x) (hclose x)).1.trans_eq (add_halves ε),
    fun x ↦ (norm_smul_sub_le_and_norm_smul_le hδ (hr x) (hclose x)).2⟩

/-! ### Extension of functionals to continuous sections -/

/-- **Uniqueness of the extension.** Two linear functionals on the compactly supported continuous
sections that are bounded above on the sections of norm at most one supported in each compact set
are equal when they agree on the compactly supported `C^n` sections. -/
theorem eq_of_forall_apply_contMDiffSection_eq {L₁ L₂ : compactlySupportedSections F E →ₗ[ℝ] ℝ}
    (h₁ : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L₁ X ≤ C)
    (h₂ : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L₂ X ≤ C)
    (h : ∀ Y : ContMDiffSection.compactlySupported I F n E,
      L₁ ⟨Y, ContMDiffSection.coe_mem_compactlySupportedSections Y.property⟩ =
        L₂ ⟨Y, ContMDiffSection.coe_mem_compactlySupportedSections Y.property⟩) :
    L₁ = L₂ := by
  -- It suffices that `L₁ X ≤ L₂ X`, as `X` may be replaced by `-X`.
  suffices hle : ∀ X, L₁ X ≤ L₂ X from LinearMap.ext fun X ↦
    (hle X).antisymm (by simpa using hle (-X))
  intro X
  obtain ⟨r, hr⟩ := (continuous_of_mem_compactlySupportedSections
    X.property).norm_bundle_of_continuousFiberNorm.bounded_above_of_compact_support
    (hasCompactSupport_of_mem_compactlySupportedSections X.property)
  obtain ⟨K, -, hK, hXK, hY⟩ := exists_contMDiff_norm_sub_le I n X.property isOpen_univ
    (subset_univ _) (r := r) fun x ↦ by simpa using hr x
  obtain ⟨C₁, hC₁⟩ := h₁ K hK
  obtain ⟨C₂, hC₂⟩ := h₂ K hK
  -- For a `C^n` section `Y` within `ε` of `X`, both functionals are bounded at `ε⁻¹ (X - Y)`.
  have key (ε : ℝ) (hε : 0 < ε) : L₁ X - L₂ X ≤ ε * (C₁ + C₂) := by
    obtain ⟨Y, hYK, hYX, -⟩ := hY ε hε
    have hYc := ContMDiffSection.supportedIn_le_compactlySupported hK
      (ContMDiffSection.mem_supportedIn.2 hYK)
    let Y' : compactlySupportedSections F E :=
      ⟨Y, ContMDiffSection.coe_mem_compactlySupportedSections hYc⟩
    have hYY : L₁ Y' = L₂ Y' := h ⟨Y, hYc⟩
    have hsupp (c : ℝ) :
        tsupport (fun x ↦ ‖(c • (X - Y') : compactlySupportedSections F E).val x‖) ⊆ K := by
      refine closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx ?_) hK.isClosed
      simp [Y', eq_zero_of_notMem_tsupport_norm fun h ↦ hxK (hXK h),
        Y.eq_zero_of_notMem_tsupport fun h ↦ hxK (hYK h)]
    have hnorm (c : ℝ) (hc : |c| = ε⁻¹) (x : M) :
        ‖(c • (X - Y') : compactlySupportedSections F E).val x‖ ≤ 1 := by
      simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, norm_smul,
        Real.norm_eq_abs, hc, Y', norm_sub_rev _ (Y x)]
      exact (inv_mul_le_one₀ hε).2 (hYX x)
    have h1 := hC₁ (ε⁻¹ • (X - Y')) (hsupp _) (hnorm _ (abs_of_pos (inv_pos.2 hε)))
    have h2 := hC₂ (-ε⁻¹ • (X - Y')) (hsupp _)
      (hnorm _ (by rw [abs_neg, abs_of_pos (inv_pos.2 hε)]))
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hε, map_sub] at h1
    rw [map_smul, smul_eq_mul, neg_mul, ← mul_neg, inv_mul_le_iff₀ hε, map_sub] at h2
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦ ε * (C₁ + C₂)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_mul_const (C₁ + C₂)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact sub_nonpos.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key))

variable {T : ContMDiffSection.compactlySupported I F n E →ₗ[ℝ] ℝ}

omit [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ContinuousFiberNorm F E] in
/-- A functional bounded above on the sections of norm at most one supported in `K` is bounded by
a multiple of the supremum norm on the sections supported in `K`. -/
private theorem exists_abs_apply_le {K : Set M} (hK : IsCompact K)
    (hT : ∃ C : ℝ, ∀ X : ContMDiffSection.compactlySupported I F n E,
      (X : Cₛ^n⟮I; F, E⟯).tsupport ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → T X ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ContMDiffSection.compactlySupported I F n E) (r : ℝ), 0 < r →
      (∀ x ∉ K, (Y : ∀ x, E x) x = 0) → (∀ x, ‖(Y : ∀ x, E x) x‖ ≤ r) → |T Y| ≤ C * r := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨max C 0, le_max_right _ _, fun Y r hr hYK hY ↦ ?_⟩
  have key (c : ℝ) (hc : |c| = r⁻¹) : c * T Y ≤ max C 0 := by
    rw [← smul_eq_mul, ← map_smul]
    refine (hC (c • Y) ((ContMDiffSection.tsupport_subset_iff hK.isClosed).2 fun x hx ↦ ?_)
      fun x ↦ ?_).trans (le_max_left _ _)
    · simp [hYK x hx]
    · simp only [Submodule.coe_smul, ContMDiffSection.coe_smul, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, hc]
      exact (mul_le_mul_of_nonneg_left (hY x) (inv_nonneg.2 hr.le)).trans_eq
        (inv_mul_cancel₀ hr.ne')
  have h1 := key r⁻¹ (abs_of_pos (inv_pos.2 hr))
  have h2 := key (-r⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hr)])
  rw [inv_mul_le_iff₀ hr] at h1
  rw [neg_mul, ← mul_neg, inv_mul_le_iff₀ hr] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `ℓ` is the limit of `T Y` along `C^n` sections `Y` that converge uniformly to `X` with supports
in one compact set. -/
private def IsLimitValue (T : ContMDiffSection.compactlySupported I F n E →ₗ[ℝ] ℝ) (X : ∀ x, E x)
    (ℓ : ℝ) : Prop :=
  ∃ K, IsCompact K ∧ ∀ ε > 0, ∃ Y : ContMDiffSection.compactlySupported I F n E,
    (∀ x ∉ K, (Y : ∀ x, E x) x = 0) ∧ (∀ x, ‖(Y : ∀ x, E x) x - X x‖ ≤ ε) ∧ |T Y - ℓ| ≤ ε

omit [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ContinuousFiberNorm F E] in
private theorem IsLimitValue.add {X X' : ∀ x, E x} {ℓ ℓ' : ℝ} (h : IsLimitValue T X ℓ)
    (h' : IsLimitValue T X' ℓ') : IsLimitValue T (X + X') (ℓ + ℓ') := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K ∪ K', hK.union hK', fun ε hε ↦ ?_⟩
  obtain ⟨Y, hYK, hYX, hY⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨Y', hYK', hYX', hY'⟩ := h' (ε / 2) (half_pos hε)
  refine ⟨Y + Y', fun x hx ↦ ?_, fun x ↦ ?_, ?_⟩
  · simp [hYK x fun h ↦ hx (.inl h), hYK' x fun h ↦ hx (.inr h)]
  · simp only [Submodule.coe_add, ContMDiffSection.coe_add, Pi.add_apply, add_sub_add_comm]
    exact (norm_add_le_of_le (hYX x) (hYX' x)).trans_eq (add_halves ε)
  · rw [map_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hY hY').trans_eq (add_halves ε))

omit [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ContinuousFiberNorm F E] in
private theorem IsLimitValue.smul {X : ∀ x, E x} {ℓ : ℝ} (h : IsLimitValue T X ℓ) (c : ℝ) :
    IsLimitValue T (c • X) (c * ℓ) := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, fun ε hε ↦ ?_⟩
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨Y, hYK, hYX, hY⟩ := h (ε / (|c| + 1)) (by positivity)
  have hle : |c| * (ε / (|c| + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hc]
    nlinarith [abs_nonneg c]
  refine ⟨c • Y, fun x hx ↦ by simp [hYK x hx], fun x ↦ ?_, ?_⟩
  · simp only [Submodule.coe_smul, ContMDiffSection.coe_smul, Pi.smul_apply, ← smul_sub, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hYX x) (abs_nonneg c)).trans hle
  · rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hY (abs_nonneg c)).trans hle

omit [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ContinuousFiberNorm F E] in
/-- The value of `T` at a `C^n` section is its limit value there. -/
private theorem isLimitValue_apply (X : ContMDiffSection.compactlySupported I F n E) :
    IsLimitValue T X (T X) :=
  ⟨(X : Cₛ^n⟮I; F, E⟯).tsupport, ContMDiffSection.mem_compactlySupported.1 X.property, fun ε hε ↦
    ⟨X, fun _ hx ↦ ContMDiffSection.eq_zero_of_notMem_tsupport _ hx, fun x ↦ by simpa using hε.le,
      by simpa using hε.le⟩⟩

variable (hT : ∀ K : Set M, IsCompact K → ∃ C : ℝ,
  ∀ X : ContMDiffSection.compactlySupported I F n E,
    (X : Cₛ^n⟮I; F, E⟯).tsupport ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → T X ≤ C)
include hT

omit [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ContinuousFiberNorm F E] in
/-- Limit values of a functional bounded on compact sets are unique. -/
private theorem IsLimitValue.unique {X : ∀ x, E x} {ℓ ℓ' : ℝ} (h : IsLimitValue T X ℓ)
    (h' : IsLimitValue T X ℓ') : ℓ = ℓ' := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  obtain ⟨C, hC₀, hC⟩ := exists_abs_apply_le (hK.union hK') (hT _ (hK.union hK'))
  refine eq_of_abs_sub_le_all fun δ hδ ↦ ?_
  obtain ⟨Y, hYK, hYX, hY⟩ := h (δ / (2 * (C + 1))) (by positivity)
  obtain ⟨Y', hYK', hYX', hY'⟩ := h' (δ / (2 * (C + 1))) (by positivity)
  set ε := δ / (2 * (C + 1)) with hε
  have hd : |T Y - T Y'| ≤ C * (ε + ε) := by
    rw [← map_sub]
    refine hC _ _ (by positivity) (fun x hx ↦ ?_) fun x ↦ ?_
    · simp [hYK x fun h ↦ hx (.inl h), hYK' x fun h ↦ hx (.inr h)]
    · simp only [Submodule.coe_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [← sub_sub_sub_cancel_right _ _ (X x)]
      exact norm_sub_le_of_le (hYX x) (hYX' x)
  have hδε : 2 * (C + 1) * ε = δ := by
    rw [hε]
    field_simp
  rw [abs_le] at hY hY' hd ⊢
  constructor <;> linarith [hY.1, hY.2, hY'.1, hY'.2, hd.1, hd.2]

/-- A continuous section `X` with `‖X‖ ≤ r` and compact support in an open set `U` has a limit
value, the limit along `C^n` sections with the same bound and supports in one compact subset of
`U`. -/
private theorem exists_isLimitValue {X : ∀ x, E x} (hX : X ∈ compactlySupportedSections F E)
    {U : Set M} (hU : IsOpen U) (hXU : tsupport (fun x ↦ ‖X x‖) ⊆ U) {r : ℝ}
    (hr : ∀ x, ‖X x‖ ≤ r) :
    ∃ ℓ, IsLimitValue T X ℓ ∧ ∀ ε > 0, ∃ Y : ContMDiffSection.compactlySupported I F n E,
      (Y : Cₛ^n⟮I; F, E⟯).tsupport ⊆ U ∧ (∀ x, ‖(Y : ∀ x, E x) x‖ ≤ r) ∧
        |T Y - ℓ| ≤ ε := by
  obtain ⟨K, hKU, hK, -, h⟩ := exists_contMDiff_norm_sub_le I n hX hU hXU hr
  obtain ⟨C, -, hC⟩ := exists_abs_apply_le hK (hT K hK)
  choose Y hYK hYX hYr using fun i : ℕ ↦ h (1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat
  let Z (i : ℕ) : ContMDiffSection.compactlySupported I F n E :=
    ⟨Y i, ContMDiffSection.supportedIn_le_compactlySupported hK
      (ContMDiffSection.mem_supportedIn.2 (hYK i))⟩
  have hY0 (i : ℕ) (x : M) (hx : x ∉ K) : Y i x = 0 :=
    (Y i).eq_zero_of_notMem_tsupport fun h ↦ hx (hYK i h)
  have hlim : Tendsto (fun N : ℕ ↦ C * (2 * (1 / ((N : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2 |>.const_mul C
  have hcau : CauchySeq fun i ↦ T (Z i) := by
    refine cauchySeq_of_le_tendsto_0 _ (fun i j N hi hj ↦ ?_) hlim
    rw [Real.dist_eq, ← map_sub]
    refine hC _ _ (by positivity) (fun x hx ↦ by simp [Z, hY0 _ x hx]) fun x ↦ ?_
    simp only [Z, Submodule.coe_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
    rw [← sub_sub_sub_cancel_right _ _ (X x), two_mul]
    exact norm_sub_le_of_le ((hYX i x).trans (Nat.one_div_le_one_div hi))
      ((hYX j x).trans (Nat.one_div_le_one_div hj))
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hcau
  have hev {ε : ℝ} (hε : 0 < ε) : ∃ i : ℕ, 1 / ((i : ℝ) + 1) ≤ ε ∧ |T (Z i) - ℓ| ≤ ε :=
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε).and
      ((Metric.tendsto_nhds.1 hℓ ε hε).mono fun _ h ↦ h.le)).exists
  refine ⟨ℓ, ⟨K, hK, fun ε hε ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · obtain ⟨i, hi, hiℓ⟩ := hev hε
    exact ⟨Z i, hY0 i, fun x ↦ (hYX i x).trans hi, hiℓ⟩
  · obtain ⟨i, -, hiℓ⟩ := hev hε
    exact ⟨Z i, (hYK i).trans hKU, hYr i, hiℓ⟩

/-- A functional bounded on compact sets has a linear extension to the compactly supported
continuous sections, whose values are the limit values. -/
private theorem exists_forall_isLimitValue :
    ∃ L : compactlySupportedSections F E →ₗ[ℝ] ℝ,
      ∀ X : compactlySupportedSections F E, IsLimitValue T X (L X) := by
  have hex (X : compactlySupportedSections F E) : ∃ ℓ, IsLimitValue T X ℓ := by
    obtain ⟨r, hr⟩ := (continuous_of_mem_compactlySupportedSections
      X.property).norm_bundle_of_continuousFiberNorm.bounded_above_of_compact_support
      (hasCompactSupport_of_mem_compactlySupportedSections X.property)
    obtain ⟨ℓ, hℓ, -⟩ := exists_isLimitValue hT X.property isOpen_univ (subset_univ _) (r := r)
      fun x ↦ by simpa using hr x
    exact ⟨ℓ, hℓ⟩
  choose L hL using hex
  exact ⟨{ toFun := L
           map_add' X X' := (hL _).unique hT ((hL X).add (hL X'))
           map_smul' c X := (hL _).unique hT ((hL X).smul c) }, hL⟩

/-- **Extension to continuous sections.** Let `T` be a linear functional on the compactly supported
`C^n` sections of a vector bundle with continuous fibre norms that is bounded above on the sections
of norm at most one supported in each compact set. Then `T` extends to a linear functional `L` on
the compactly supported continuous sections with the same suprema over open sets: for `U` open,
`sup {L X | ‖X‖ ≤ 1, supp X ⊆ U}` over continuous sections is `sup {T Y | ‖Y‖ ≤ 1, supp Y ⊆ U}` over
`C^n` sections. -/
theorem exists_extend_contMDiffSection :
    ∃ L : compactlySupportedSections F E →ₗ[ℝ] ℝ,
      (∀ X : ContMDiffSection.compactlySupported I F n E,
        L ⟨X, ContMDiffSection.coe_mem_compactlySupportedSections X.property⟩ = T X) ∧
      ∀ U : Set M, IsOpen U →
        ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ U)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) =
        ⨆ (Y : ContMDiffSection.compactlySupported I F n E)
          (_ : (Y : Cₛ^n⟮I; F, E⟯).tsupport ⊆ U)
          (_ : ∀ x, ‖(Y : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (T Y) := by
  obtain ⟨L, hL⟩ := exists_forall_isLimitValue hT
  have hLT (X : ContMDiffSection.compactlySupported I F n E) :
      L ⟨X, ContMDiffSection.coe_mem_compactlySupportedSections X.property⟩ = T X :=
    (hL _).unique hT (isLimitValue_apply X)
  refine ⟨L, hLT, fun U hU ↦ le_antisymm (iSup_le fun X ↦ iSup₂_le fun hXU hX ↦ ?_)
    (iSup_le fun Y ↦ iSup₂_le fun hYU hY ↦ ?_)⟩
  · obtain ⟨ℓ, hℓ, h⟩ := exists_isLimitValue hT X.property hU hXU hX
    rw [(hL X).unique hT hℓ]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨Y, hYU, hY, hYℓ⟩ := h ε hε
    calc ENNReal.ofReal ℓ ≤ ENNReal.ofReal (T Y + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hYℓ).1])
      _ ≤ ENNReal.ofReal (T Y) + ε :=
          ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
      _ ≤ _ := by
          gcongr
          exact le_iSup_of_le Y (le_iSup₂_of_le hYU hY le_rfl)
  · rw [← hLT Y]
    exact le_iSup_of_le _ (le_iSup₂_of_le
      ((ContMDiffSection.tsupport_eq_tsupport_norm _).symm.trans_subset hYU) hY le_rfl)

end Extension

/-! ### The Riesz representation theorem -/

section Riesz

variable {I}
variable [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ F] {n : ℕ∞} [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [IsContinuousRiemannianBundle F E]
  {T : ContMDiffSection.compactlySupported I F n E →ₗ[ℝ] ℝ}

/-- **The Riesz representation theorem for functionals on `C^n` sections.** Let `E` be a Riemannian
vector bundle of finite rank over a Hausdorff, second-countable manifold without boundary. A linear
functional `T` on the compactly supported `C^n` sections that is bounded above on the sections of
norm at most one supported in each compact set is integration against a measure `μ`, finite on
compact sets, with an a.e.-strongly measurable section `η` of norm one `μ`-almost everywhere:
`T X = ∫ ⟪η x, X x⟫ dμ(x)`. On each open set `W`, `μ W` is the supremum of `T X` over the `C^n`
sections `X` of norm at most one supported in `W`. -/
theorem exists_apply_eq_integral_inner_contMDiffSection
    (hT : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : ContMDiffSection.compactlySupported I F n E,
      (X : Cₛ^n⟮I; F, E⟯).tsupport ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → T X ≤ C) :
    ∃ (μ : Measure M) (η : ∀ x, E x), IsFiniteMeasureOnCompacts μ ∧
      AEStronglyMeasurableSection ℝ F μ η ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
      (∀ X : ContMDiffSection.compactlySupported I F n E,
        T X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) ∧
      ∀ W : Set M, IsOpen W → μ W =
        ⨆ (X : ContMDiffSection.compactlySupported I F n E)
          (_ : (X : Cₛ^n⟮I; F, E⟯).tsupport ⊆ W)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (T X) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let := I.toHomeomorph.chartedSpaceComp M
  obtain ⟨L, hLT, hsup⟩ := exists_extend_contMDiffSection hT
  have hL (K : Set M) (hK : IsCompact K) : ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C := by
    obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
    obtain ⟨C, hC⟩ := hT K' hK'
    have hfin : ⨆ (Y : ContMDiffSection.compactlySupported I F n E)
        (_ : (Y : Cₛ^n⟮I; F, E⟯).tsupport ⊆ interior K')
        (_ : ∀ x, ‖(Y : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (T Y) ≤ ENNReal.ofReal C :=
      iSup_le fun Y ↦ iSup₂_le fun hY hY1 ↦
        ENNReal.ofReal_le_ofReal (hC Y (hY.trans interior_subset) hY1)
    refine ⟨max C 0, fun X hXK hX ↦ ?_⟩
    rw [← hsup _ isOpen_interior] at hfin
    have := (le_iSup_of_le X (le_iSup₂_of_le (hXK.trans hKK') hX le_rfl)).trans hfin
    rcases le_total 0 C with h0 | h0
    · exact ((ENNReal.ofReal_le_ofReal_iff h0).1 this).trans (le_max_left _ _)
    · rw [ENNReal.ofReal_of_nonpos h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      exact this.trans (le_max_right _ _)
  obtain ⟨μ, η, hμ, hηm, hη, hrep, hμW⟩ := exists_apply_eq_integral_inner_section (H := EM) hL
  exact ⟨μ, η, hμ, hηm, hη, fun X ↦ (hLT X).symm.trans (hrep _),
    fun W hW ↦ (hμW W hW).trans (hsup W hW)⟩

omit [FiniteDimensional ℝ F] [I.Boundaryless] in
/-- The integral of the inner product with a continuous section is the limit value of the functional
that it defines on `C^n` sections. -/
private theorem isLimitValue_integral_inner {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {η : ∀ x, E x} (hηm : AEStronglyMeasurableSection ℝ F μ η) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (h : ∀ X : ContMDiffSection.compactlySupported I F n E,
      T X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) (X : compactlySupportedSections F E) :
    IsLimitValue T X (∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨r, hr⟩ := (continuous_of_mem_compactlySupportedSections
    X.property).norm_bundle_of_continuousFiberNorm.bounded_above_of_compact_support
    (hasCompactSupport_of_mem_compactlySupportedSections X.property)
  obtain ⟨K, -, hK, hXK, hY⟩ := exists_contMDiff_norm_sub_le I n X.property isOpen_univ
    (subset_univ _) (r := r) fun x ↦ by simpa using hr x
  have hint := integrable_inner_compactlySupportedSections hηm (hη.mono fun _ h ↦ h.le)
  refine ⟨K, hK, fun ε hε ↦ ?_⟩
  set m := μ.real K
  have hm : 0 ≤ m := measureReal_nonneg
  obtain ⟨Y, hYK, hYX, -⟩ := hY (ε / (m + 1)) (by positivity)
  have hY0 (x : M) (hx : x ∉ K) : Y x = 0 := Y.eq_zero_of_notMem_tsupport fun h ↦ hx (hYK h)
  have hle : ε / (m + 1) ≤ ε := div_le_self hε.le (by linarith)
  have hYS := ContMDiffSection.supportedIn_le_compactlySupported hK
    (ContMDiffSection.mem_supportedIn.2 hYK)
  refine ⟨⟨Y, hYS⟩, hY0, fun x ↦ (hYX x).trans hle, ?_⟩
  have hYi := hint ⟨Y, ContMDiffSection.coe_mem_compactlySupportedSections hYS⟩
  rw [h, ← integral_sub hYi (hint X),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
      simp [hY0 x hx, eq_zero_of_notMem_tsupport_norm fun h ↦ hx (hXK h)], ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae' (C := ε / (m + 1)) hK.measure_lt_top ?_).trans ?_
  · filter_upwards [hη] with x hx _
    rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (by simpa [hx] using hYX x)
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- **Uniqueness of the Riesz representation on `C^n` sections.** Two measures finite on compact
sets, with a.e.-strongly measurable sections of norm one almost everywhere, that represent the same
functional on the compactly supported `C^n` sections are equal, and the sections agree almost
everywhere. -/
theorem measure_eq_and_ae_eq_of_apply_eq_integral_inner_contMDiffSection {μ₁ μ₂ : Measure M}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂] {η₁ η₂ : ∀ x, E x}
    (hη₁m : AEStronglyMeasurableSection ℝ F μ₁ η₁) (hη₂m : AEStronglyMeasurableSection ℝ F μ₂ η₂)
    (hη₁ : ∀ᵐ x ∂μ₁, ‖η₁ x‖ = 1) (hη₂ : ∀ᵐ x ∂μ₂, ‖η₂ x‖ = 1)
    (h₁ : ∀ X : ContMDiffSection.compactlySupported I F n E,
      T X = ∫ x, ⟪η₁ x, (X : ∀ x, E x) x⟫ ∂μ₁)
    (h₂ : ∀ X : ContMDiffSection.compactlySupported I F n E,
      T X = ∫ x, ⟪η₂ x, (X : ∀ x, E x) x⟫ ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ x ∂μ₁, η₁ x = η₂ x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let := I.toHomeomorph.chartedSpaceComp M
  have hT (K : Set M) (hK : IsCompact K) :
      ∃ C : ℝ, ∀ X : ContMDiffSection.compactlySupported I F n E,
        (X : Cₛ^n⟮I; F, E⟯).tsupport ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → T X ≤ C := by
    refine ⟨(μ₁ K).toReal, fun X hXK hX ↦ ?_⟩
    have := eNorm_integral_inner_le_measure (hη₁.mono fun _ h ↦ h.le) hX
      ((ContMDiffSection.tsupport_eq_tsupport_norm _).symm.trans_subset hXK)
    rw [← h₁, Real.eNorm_eq_ofReal_abs] at this
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hK.measure_lt_top.ne).1 this)
  obtain ⟨L, hL⟩ := exists_forall_isLimitValue hT
  exact measure_eq_and_ae_eq_of_apply_eq_integral_inner_section (H := EM) (L := L)
    hη₁m hη₂m hη₁ hη₂
    (fun X ↦ (hL X).unique hT (isLimitValue_integral_inner hη₁m hη₁ h₁ X))
    fun X ↦ (hL X).unique hT (isLimitValue_integral_inner hη₂m hη₂ h₂ X)

end Riesz

end TauCeti
