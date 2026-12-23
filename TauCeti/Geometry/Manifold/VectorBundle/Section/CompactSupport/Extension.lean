/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Topology.VectorBundle.CompactlySupportedSection
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Approximation
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Order.OrderClosed

/-!
# Extending functionals from compactly supported `C^n` sections to continuous sections

Let `E` be a `C^n` vector bundle with continuous fibre norms over a σ-compact Hausdorff manifold
`M` of finite dimension, `n ≤ ∞`. A `C^n` section of compact support, an element of
`ContMDiffSection.compactlySupported I F n E`, is a compactly supported continuous section
(`ContMDiffSection.coe_mem_compactlySupportedSections`): its closed support is that of its fibre
norm (`ContMDiffSection.tsupport_eq_tsupport_norm`). The inclusion is the linear map
`ContMDiffSection.toCompactlySupportedSectionsₗ`. Its image is dense in a form that respects
supports and bounds (`ModelWithCorners.exists_contMDiffSection_norm_sub_le`).

Consequently a linear functional `T` on the compactly supported `C^n` sections that is bounded on
each compact set, `sup {T X | ‖X‖ ≤ 1, supp X ⊆ K} < ∞`, extends to the compactly supported
continuous sections. The extension is again bounded on each compact set and has the same supremum
over the sections supported in any given set (`TauCeti.exists_extend_contMDiffSection`). It is the
only extension that is bounded on compact sets (`TauCeti.eq_of_forall_apply_contMDiffSection_eq`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §39 (varifolds of locally bounded first
  variation, whose first variation, a functional on `C¹` fields, is represented by a measure).
-/

public section

noncomputable section

open Bundle Filter Set Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

/-- A compactly supported `C^n` section is a compactly supported continuous section. -/
theorem _root_.ContMDiffSection.coe_mem_compactlySupportedSections [∀ x, NormedSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : WithTop ℕ∞} {s : Cₛ^n⟮I; F, E⟯}
    (hs : s ∈ ContMDiffSection.compactlySupported I F n E) :
    ⇑s ∈ compactlySupportedSections F E :=
  mem_compactlySupportedSections_iff.2 ⟨s.contMDiff.continuous, by
    rw [HasCompactSupport, ← s.tsupport_eq_tsupport_norm]
    exact ContMDiffSection.mem_compactlySupported.1 hs⟩

/-- The inclusion of the compactly supported `C^n` sections in the compactly supported continuous
sections, as a linear map. -/
def _root_.ContMDiffSection.toCompactlySupportedSectionsₗ [∀ x, NormedSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : WithTop ℕ∞} :
    ContMDiffSection.compactlySupported I F n E →ₗ[ℝ] compactlySupportedSections F E where
  toFun X := ⟨X, ContMDiffSection.coe_mem_compactlySupportedSections X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem _root_.ContMDiffSection.coe_toCompactlySupportedSectionsₗ [∀ x, NormedSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : WithTop ℕ∞}
    (X : ContMDiffSection.compactlySupported I F n E) :
    (ContMDiffSection.toCompactlySupportedSectionsₗ X : ∀ x, E x) = X :=
  (rfl)

/-- A linear functional that is at most `C` at `c • v` for `c = ±r⁻¹` is at most `C * r` in
absolute value at `v`. -/
private theorem abs_apply_le_mul_of_forall_smul_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) {v : V} {C r : ℝ} (hr : 0 < r) (h : ∀ c : ℝ, |c| = r⁻¹ → f (c • v) ≤ C) :
    |f v| ≤ C * r := by
  have h1 := h r⁻¹ (abs_of_pos (inv_pos.2 hr))
  have h2 := h (-r⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hr)])
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hr] at h1
  rw [map_smul, smul_eq_mul, neg_mul, ← mul_neg, inv_mul_le_iff₀ hr] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞} [ContMDiffVectorBundle n F E I] [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ContinuousFiberNorm F E]

/-- **Uniqueness of the extension.** Two linear functionals on the compactly supported continuous
sections that are bounded above on the sections of norm at most one supported in each compact set
are equal when they agree on the compactly supported `C^n` sections. -/
theorem eq_of_forall_apply_contMDiffSection_eq {L₁ L₂ : compactlySupportedSections F E →ₗ[ℝ] ℝ}
    (h₁ : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L₁ X ≤ C)
    (h₂ : ∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L₂ X ≤ C)
    (h : ∀ Y : ContMDiffSection.compactlySupported I F n E,
      L₁ (ContMDiffSection.toCompactlySupportedSectionsₗ Y) =
        L₂ (ContMDiffSection.toCompactlySupportedSectionsₗ Y)) :
    L₁ = L₂ := by
  -- It suffices that `L₁ X ≤ L₂ X`, as `X` may be replaced by `-X`.
  suffices hle : ∀ X, L₁ X ≤ L₂ X from LinearMap.ext fun X ↦
    (hle X).antisymm (by simpa using hle (-X))
  intro X
  have hK := hasCompactSupport_of_mem_compactlySupportedSections X.property
  set K := tsupport fun x ↦ ‖(X : ∀ x, E x) x‖
  obtain ⟨C₁, hC₁⟩ := h₁ K hK
  obtain ⟨C₂, hC₂⟩ := h₂ K hK
  -- For a `C^n` section `Y` within `ε` of `X`, both functionals are bounded at `ε⁻¹ (X - Y)`.
  have key (ε : ℝ) (hε : 0 < ε) : L₁ X - L₂ X ≤ 0 + ε • (C₁ + C₂) := by
    obtain ⟨Y, hY0, hYX⟩ := I.exists_contMDiffSection_norm_sub_lt n
      (continuous_of_mem_compactlySupportedSections X.property) hε
    have hYK : Y.tsupport ⊆ K := (ContMDiffSection.tsupport_subset_iff hK.isClosed).2
      fun x hx ↦ hY0 x (eq_zero_of_notMem_tsupport_norm hx)
    have hYc := ContMDiffSection.supportedIn_le_compactlySupported hK
      (ContMDiffSection.mem_supportedIn.2 hYK)
    let Y' : compactlySupportedSections F E :=
      ContMDiffSection.toCompactlySupportedSectionsₗ ⟨Y, hYc⟩
    have hYY : L₁ Y' = L₂ Y' := h ⟨Y, hYc⟩
    have hsupp (c : ℝ) :
        tsupport (fun x ↦ ‖(c • (X - Y') : compactlySupportedSections F E).val x‖) ⊆ K := by
      refine closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx ?_) hK.isClosed
      have hX0 := eq_zero_of_notMem_tsupport_norm hxK
      simp [Y', hX0, hY0 x hX0]
    have hnorm (c : ℝ) (hc : |c| = ε⁻¹) (x : M) :
        ‖(c • (X - Y') : compactlySupportedSections F E).val x‖ ≤ 1 := by
      simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, norm_smul,
        Real.norm_eq_abs, hc, Y', ContMDiffSection.coe_toCompactlySupportedSectionsₗ,
        norm_sub_rev _ (Y x)]
      exact (inv_mul_le_one₀ hε).2 (hYX x).le
    have hle := abs_apply_le_mul_of_forall_smul_le (L₁ - L₂) (v := X - Y') (C := C₁ + C₂) hε
      fun c hc ↦ by
        have h1 := hC₁ (c • (X - Y')) (hsupp c) (hnorm c hc)
        have h2 := hC₂ (-c • (X - Y')) (hsupp (-c)) (hnorm (-c) (by rw [abs_neg, hc]))
        rw [map_smul, smul_eq_mul] at h1 h2 ⊢
        rw [LinearMap.sub_apply]
        linarith
    rw [LinearMap.sub_apply, map_sub, map_sub, hYY, sub_sub_sub_cancel_right] at hle
    rw [zero_add, smul_eq_mul, mul_comm]
    exact (le_abs_self _).trans hle
  exact sub_nonpos.1 (le_of_forall_pos_le_add_smul key)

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
  refine ⟨max C 0, le_max_right _ _, fun Y r hr hYK hY ↦
    abs_apply_le_mul_of_forall_smul_le T hr fun c hc ↦ ?_⟩
  refine (hC (c • Y) ((ContMDiffSection.tsupport_subset_iff hK.isClosed).2 fun x hx ↦ ?_)
    fun x ↦ ?_).trans (le_max_left _ _)
  · simp [hYK x hx]
  · simp only [Submodule.coe_smul, ContMDiffSection.coe_smul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, hc]
    exact (inv_mul_le_one₀ hr).2 (hY x)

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

/-- A compactly supported continuous section `X` with `‖X‖ ≤ r` has a limit value, the limit along
`C^n` sections with the same bound and with supports in that of `X`. -/
private theorem exists_isLimitValue {X : ∀ x, E x} (hX : X ∈ compactlySupportedSections F E)
    {r : ℝ} (hr : ∀ x, ‖X x‖ ≤ r) :
    ∃ ℓ, IsLimitValue T X ℓ ∧ ∀ ε > 0, ∃ Y : ContMDiffSection.compactlySupported I F n E,
      (Y : Cₛ^n⟮I; F, E⟯).tsupport ⊆ tsupport (fun x ↦ ‖X x‖) ∧ (∀ x, ‖(Y : ∀ x, E x) x‖ ≤ r) ∧
        |T Y - ℓ| ≤ ε := by
  have hK := hasCompactSupport_of_mem_compactlySupportedSections hX
  set K := tsupport fun x ↦ ‖X x‖
  obtain ⟨C, -, hC⟩ := exists_abs_apply_le hK (hT K hK)
  choose Y hYX0 hYX hYr using fun i : ℕ ↦ I.exists_contMDiffSection_norm_sub_le n
    (continuous_of_mem_compactlySupportedSections hX) hr (Nat.one_div_pos_of_nat (n := i) (α := ℝ))
  have hY0 (i : ℕ) (x : M) (hx : x ∉ K) : Y i x = 0 :=
    hYX0 i x (eq_zero_of_notMem_tsupport_norm hx)
  have hYK (i : ℕ) : (Y i).tsupport ⊆ K :=
    (ContMDiffSection.tsupport_subset_iff hK.isClosed).2 (hY0 i)
  let Z (i : ℕ) : ContMDiffSection.compactlySupported I F n E :=
    ⟨Y i, ContMDiffSection.supportedIn_le_compactlySupported hK
      (ContMDiffSection.mem_supportedIn.2 (hYK i))⟩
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
      ((Metric.tendsto_nhds.1 hℓ ε hε).mono fun _ h ↦ by
        simpa only [Real.dist_eq] using h.le)).exists
  refine ⟨ℓ, ⟨K, hK, fun ε hε ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · obtain ⟨i, hi, hiℓ⟩ := hev hε
    exact ⟨Z i, hY0 i, fun x ↦ (hYX i x).trans hi, hiℓ⟩
  · obtain ⟨i, -, hiℓ⟩ := hev hε
    exact ⟨Z i, hYK i, hYr i, hiℓ⟩

/-- A functional bounded on compact sets has a linear extension to the compactly supported
continuous sections, whose values are the limit values. -/
private theorem exists_forall_isLimitValue :
    ∃ L : compactlySupportedSections F E →ₗ[ℝ] ℝ,
      ∀ X : compactlySupportedSections F E, IsLimitValue T X (L X) := by
  have hex (X : compactlySupportedSections F E) : ∃ ℓ, IsLimitValue T X ℓ := by
    obtain ⟨r, hr⟩ := (continuous_of_mem_compactlySupportedSections
      X.property).norm_bundle_of_continuousFiberNorm.bounded_above_of_compact_support
      (hasCompactSupport_of_mem_compactlySupportedSections X.property)
    obtain ⟨ℓ, hℓ, -⟩ := exists_isLimitValue hT X.property (r := r) fun x ↦ by
      simpa using hr x
    exact ⟨ℓ, hℓ⟩
  choose L hL using hex
  exact ⟨{ toFun := L
           map_add' X X' := (hL _).unique hT ((hL X).add (hL X'))
           map_smul' c X := (hL _).unique hT ((hL X).smul c) }, hL⟩

/-- **Extension to continuous sections.** Let `T` be a linear functional on the compactly supported
`C^n` sections of a vector bundle with continuous fibre norms that is bounded above on the sections
of norm at most one supported in each compact set. Then `T` extends to a linear functional `L` on
the compactly supported continuous sections that is bounded in the same way, with the same suprema:
for every set `U`, `sup {L X | ‖X‖ ≤ 1, supp X ⊆ U}` over continuous sections is
`sup {T Y | ‖Y‖ ≤ 1, supp Y ⊆ U}` over `C^n` sections. By
`TauCeti.eq_of_forall_apply_contMDiffSection_eq`, `L` is the only extension of `T` that is bounded
on compact sets. -/
theorem exists_extend_contMDiffSection :
    ∃ L : compactlySupportedSections F E →ₗ[ℝ] ℝ,
      (∀ X : ContMDiffSection.compactlySupported I F n E,
        L (ContMDiffSection.toCompactlySupportedSectionsₗ X) = T X) ∧
      (∀ K : Set M, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
        tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) ∧
      ∀ U : Set M,
        ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ U)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) =
        ⨆ (Y : ContMDiffSection.compactlySupported I F n E)
          (_ : (Y : Cₛ^n⟮I; F, E⟯).tsupport ⊆ U)
          (_ : ∀ x, ‖(Y : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (T Y) := by
  obtain ⟨L, hL⟩ := exists_forall_isLimitValue hT
  have hLT (X : ContMDiffSection.compactlySupported I F n E) :
      L (ContMDiffSection.toCompactlySupportedSectionsₗ X) = T X :=
    (hL _).unique hT (isLimitValue_apply X)
  have hsup (U : Set M) :
      ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ U)
        (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) =
      ⨆ (Y : ContMDiffSection.compactlySupported I F n E)
        (_ : (Y : Cₛ^n⟮I; F, E⟯).tsupport ⊆ U)
        (_ : ∀ x, ‖(Y : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (T Y) := by
    refine le_antisymm (iSup_le fun X ↦ iSup₂_le fun hXU hX ↦ ?_)
      (iSup_le fun Y ↦ iSup₂_le fun hYU hY ↦ ?_)
    · obtain ⟨ℓ, hℓ, h⟩ := exists_isLimitValue hT X.property hX
      rw [(hL X).unique hT hℓ]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨Y, hYX, hY, hYℓ⟩ := h ε hε
      calc ENNReal.ofReal ℓ ≤ ENNReal.ofReal (T Y + ε) :=
            ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 hYℓ).1])
        _ ≤ ENNReal.ofReal (T Y) + ε :=
            ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
        _ ≤ _ := by
            gcongr
            exact le_iSup_of_le Y (le_iSup₂_of_le (hYX.trans hXU) hY le_rfl)
    · rw [← hLT Y]
      exact le_iSup_of_le _ (le_iSup₂_of_le
        ((ContMDiffSection.tsupport_eq_tsupport_norm _).symm.trans_subset hYU) hY le_rfl)
  refine ⟨L, hLT, fun K hK ↦ ?_, hsup⟩
  obtain ⟨C, hC⟩ := hT K hK
  refine ⟨max C 0, fun X hXK hX ↦ ?_⟩
  have h : ENNReal.ofReal (L X) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ ((hsup K).trans_le <| iSup_le fun Y ↦ iSup₂_le fun hY hY1 ↦
      ENNReal.ofReal_le_ofReal (hC Y hY hY1))
    exact le_iSup_of_le X (le_iSup₂_of_le hXK hX le_rfl)
  simpa only [ENNReal.toReal_ofReal'] using
    (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).1 h

end TauCeti
