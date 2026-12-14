/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
import TauCeti.Analysis.Normed.Operator.DistanceToNonunits
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Pseudospectra of bounded operators

For a bounded operator `T` on a normed space `E` and a real `ε`, the (open) `ε`-*pseudospectrum*
`T.pseudospectrum ε` is the set of scalars `z` admitting a unit vector `v` with residual
`‖z • v - T v‖ < ε`. It is empty for `ε ≤ 0` and on the zero space, and it grows with `ε`.
The norm of `E` is arbitrary; nothing is specific to Hilbert spaces.

## Main definitions

* `ContinuousLinearMap.pseudospectrum`: the open `ε`-pseudospectrum of a bounded operator.

## Main results

Over `ℝ` or `ℂ`:

* `ContinuousLinearMap.mem_pseudospectrum_iff_exists_ne_zero`: the homogeneous form of the
  definition, `‖z • v - T v‖ < ε ‖v‖` for some nonzero `v`.
* `ContinuousLinearMap.pseudospectrum_zero`: on a nonzero space the pseudospectrum of the zero
  operator is the open ball of radius `ε` about `0`.
* `ContinuousLinearMap.pseudospectrum_add_subset`: a perturbation `Δ` moves the pseudospectrum by
  at most `‖Δ‖`, that is `(T + Δ).pseudospectrum δ ⊆ T.pseudospectrum (δ + ‖Δ‖)`.
* `ContinuousLinearMap.mem_approximatePointSpectrum_iff_forall_mem_pseudospectrum`: the
  approximate-point spectrum is the intersection of the pseudospectra of positive radius.
* `ContinuousLinearMap.mem_pseudospectrum_iff_exists_hasEigenvalue_add`: `z` is in the
  `ε`-pseudospectrum of `T` exactly when it is an eigenvalue of `T + Δ` for some `Δ` with
  `‖Δ‖ < ε`; `ContinuousLinearMap.mem_pseudospectrum_iff_exists_mem_spectrum_add` is the same
  statement with the spectrum of `T + Δ`, in finite dimension.
* `ContinuousLinearMap.iUnion_ball_subset_pseudospectrum`: in finite dimension, the open
  `ε`-discs about the eigenvalues lie in the `ε`-pseudospectrum.
* `ContinuousLinearMap.mem_pseudospectrum_iff_inv_lt_norm_inverse`: for `ε > 0` and `z` outside
  the spectrum, `z` is in the `ε`-pseudospectrum exactly when `ε⁻¹ < ‖(z - T)⁻¹‖`;
  `ContinuousLinearMap.mem_pseudospectrum_iff_resolvent` is the finite-dimensional form, in which
  the spectrum is part of every pseudospectrum of positive radius
  (`ContinuousLinearMap.spectrum_subset_pseudospectrum`).

The inverse is `Ring.inverse`, which is `0` at a non-invertible operator; this is why the
resolvent descriptions treat the spectrum separately.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra: The Behavior of Nonnormal Matrices
  and Operators*, Princeton University Press, 2005, §2, (2.1)–(2.6) and Theorem 2.1, pp. 13–16;
  Theorem 2.2, (2.16), p. 19.

The Euclidean matrix versions of the perturbation and resolvent descriptions are in
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
`NASC/Conditioning/Perturbation.lean`, from which the definition and the statements are adapted.
-/

public section

namespace ContinuousLinearMap

section Seminormed

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The open `ε`-pseudospectrum of a bounded operator `T`: the scalars `z` with a unit vector `v`
whose residual `‖z • v - T v‖` is less than `ε`. It is empty for `ε ≤ 0`, and on a space without
unit vectors. -/
def pseudospectrum (T : E →L[𝕜] E) (ε : ℝ) : Set 𝕜 :=
  {z | ∃ v : E, ‖v‖ = 1 ∧ ‖z • v - T v‖ < ε}

/-- Membership in the pseudospectrum: a unit vector with residual below `ε`. -/
theorem mem_pseudospectrum_iff {T : E →L[𝕜] E} {ε : ℝ} {z : 𝕜} :
    z ∈ T.pseudospectrum ε ↔ ∃ v : E, ‖v‖ = 1 ∧ ‖z • v - T v‖ < ε := Iff.rfl

/-- The pseudospectra increase with the radius. -/
@[gcongr]
theorem pseudospectrum_mono (T : E →L[𝕜] E) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    T.pseudospectrum ε₁ ⊆ T.pseudospectrum ε₂ :=
  fun _ ⟨v, hv, hlt⟩ ↦ ⟨v, hv, hlt.trans_le h⟩

/-- The pseudospectrum of radius `ε ≤ 0` is empty. -/
theorem pseudospectrum_eq_empty_of_nonpos (T : E →L[𝕜] E) {ε : ℝ} (hε : ε ≤ 0) :
    T.pseudospectrum ε = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hv⟩ ↦ (hε.trans (norm_nonneg _)).not_gt hv

/-- On the zero space there is no unit vector, so every pseudospectrum is empty. -/
@[simp]
theorem pseudospectrum_eq_empty_of_subsingleton [Subsingleton E] (T : E →L[𝕜] E) (ε : ℝ) :
    T.pseudospectrum ε = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨v, hv, _⟩ ↦ by
    exact ne_zero_of_norm_ne_zero (hv ▸ one_ne_zero) (Subsingleton.elim v 0)

end Seminormed

/-- A perturbation `Δ` moves the pseudospectrum by at most `‖Δ‖`: the `δ`-pseudospectrum of
`T + Δ` lies in the `(δ + ‖Δ‖)`-pseudospectrum of `T`. -/
theorem pseudospectrum_add_subset {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (T Δ : E →L[𝕜] E) (δ : ℝ) :
    (T + Δ).pseudospectrum δ ⊆ T.pseudospectrum (δ + ‖Δ‖) := by
  rintro z ⟨v, hv, hlt⟩
  refine ⟨v, hv, ?_⟩
  have hΔ : ‖Δ v‖ ≤ ‖Δ‖ := by simpa only [hv, mul_one] using Δ.le_opNorm v
  calc ‖z • v - T v‖ = ‖z • v - (T + Δ) v + Δ v‖ := by rw [add_apply, sub_add_eq_sub_sub,
        sub_add_cancel]
    _ ≤ ‖z • v - (T + Δ) v‖ + ‖Δ v‖ := norm_add_le _ _
    _ < δ + ‖Δ‖ := add_lt_add_of_lt_of_le hlt hΔ

/-- The homogeneous form of the pseudospectrum over `ℝ` or `ℂ`: `z` is in the `ε`-pseudospectrum
of `T` exactly when `‖z • v - T v‖ < ε ‖v‖` for some nonzero vector `v`. -/
theorem mem_pseudospectrum_iff_exists_ne_zero {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} {ε : ℝ} {z : 𝕜} :
    z ∈ T.pseudospectrum ε ↔ ∃ v : E, v ≠ 0 ∧ ‖z • v - T v‖ < ε * ‖v‖ := by
  constructor
  · rintro ⟨v, hv, hlt⟩
    exact ⟨v, ne_zero_of_norm_ne_zero (hv ▸ one_ne_zero), by simpa [hv] using hlt⟩
  · rintro ⟨v, -, hlt⟩
    -- The strict inequality forces `‖v‖ ≠ 0`, also when `‖·‖` is only a seminorm.
    have hpos : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne fun h0 ↦ by
      rw [← h0, mul_zero] at hlt
      exact (norm_nonneg _).not_gt hlt
    refine ⟨(‖v‖⁻¹ : 𝕜) • v, ?_, ?_⟩
    · simp [norm_smul, hpos.ne']
    · simp only [map_smul, smul_comm z, ← smul_sub]
      simpa [norm_smul, abs_of_pos hpos, inv_mul_lt_iff₀ hpos, mul_comm] using hlt

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a nonzero space the `ε`-pseudospectrum of the zero operator is the open ball of radius `ε`
about `0`. -/
@[simp]
theorem pseudospectrum_zero [Nontrivial E] (ε : ℝ) :
    (0 : E →L[𝕜] E).pseudospectrum ε = Metric.ball 0 ε := by
  ext z
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [mem_pseudospectrum_iff_exists_ne_zero, mem_ball_zero_iff]
  simp only [zero_apply, sub_zero, norm_smul]
  exact ⟨fun ⟨v, _, hlt⟩ ↦ lt_of_mul_lt_mul_right hlt (norm_nonneg v),
    fun h ↦ ⟨x, hx, mul_lt_mul_of_pos_right h hpos⟩⟩

/-- The approximate-point spectrum is the intersection of the pseudospectra of positive
radius. -/
theorem mem_approximatePointSpectrum_iff_forall_mem_pseudospectrum (T : E →L[𝕜] E) (z : 𝕜) :
    z ∈ T.approximatePointSpectrum ↔ ∀ ε : ℝ, 0 < ε → z ∈ T.pseudospectrum ε := by
  simp only [mem_approximatePointSpectrum_iff_forall_pos, mem_pseudospectrum_iff, norm_sub_rev]

/-- **Pseudospectra and perturbations.** A scalar `z` is in the `ε`-pseudospectrum of `T` exactly
when it is an eigenvalue of `T + Δ` for some operator `Δ` of norm less than `ε`. The space need
not be complete or finite-dimensional. -/
theorem mem_pseudospectrum_iff_exists_hasEigenvalue_add (T : E →L[𝕜] E) (ε : ℝ) (z : 𝕜) :
    z ∈ T.pseudospectrum ε ↔
      ∃ Δ : E →L[𝕜] E, ‖Δ‖ < ε ∧ Module.End.HasEigenvalue (T + Δ).toLinearMap z := by
  constructor
  · rintro ⟨v, hv, hlt⟩
    have hv0 : v ≠ 0 := ne_zero_of_norm_ne_zero (hv ▸ one_ne_zero)
    -- A rank-one `Δ` of norm `‖T v - z • v‖` (Hahn–Banach) makes `v` a zero of `T - z + Δ`.
    obtain ⟨Δ, hΔ, hΔv⟩ := (T - z • (1 : E →L[𝕜] E)).exists_norm_eq_and_add_apply_eq_zero hv0
    refine ⟨Δ, ?_, Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩⟩
    · simpa [hΔ, hv, norm_sub_rev] using hlt
    · simpa [sub_add_eq_add_sub, sub_eq_zero] using hΔv
  · rintro ⟨Δ, hΔ, hz⟩
    have hmem := ((T + Δ).mem_approximatePointSpectrum_iff_forall_mem_pseudospectrum z).mp
      ((T + Δ).mem_approximatePointSpectrum_of_hasEigenvalue hz) (ε - ‖Δ‖) (sub_pos.2 hΔ)
    simpa only [sub_add_cancel] using pseudospectrum_add_subset T Δ _ hmem

/-- In finite dimension every pseudospectrum of positive radius contains the spectrum. -/
theorem spectrum_subset_pseudospectrum [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) {ε : ℝ}
    (hε : 0 < ε) : spectrum 𝕜 T ⊆ T.pseudospectrum ε := by
  intro z hz
  rw [spectrum_eq_of_finiteDimensional, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  exact (T.mem_approximatePointSpectrum_iff_forall_mem_pseudospectrum z).mp
    (T.mem_approximatePointSpectrum_of_hasEigenvalue hz) ε hε

/-- **Pseudospectra and perturbations**, in finite dimension: `z` is in the `ε`-pseudospectrum of
`T` exactly when it is in the spectrum of `T + Δ` for some operator `Δ` of norm less than `ε`. -/
theorem mem_pseudospectrum_iff_exists_mem_spectrum_add [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E)
    (ε : ℝ) (z : 𝕜) :
    z ∈ T.pseudospectrum ε ↔ ∃ Δ : E →L[𝕜] E, ‖Δ‖ < ε ∧ z ∈ spectrum 𝕜 (T + Δ) := by
  simp only [mem_pseudospectrum_iff_exists_hasEigenvalue_add, spectrum_eq_of_finiteDimensional,
    Module.End.hasEigenvalue_iff_mem_spectrum]

/-- **The `ε`-neighbourhood of the spectrum lies in the `ε`-pseudospectrum.** In finite dimension,
the open `ε`-disc about every eigenvalue `μ` of `T` lies in the `ε`-pseudospectrum, whatever the
norm: an eigenvector for `μ` has residual `‖(z - μ) • v‖` at `z`. -/
theorem iUnion_ball_subset_pseudospectrum {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) (ε : ℝ) :
    (⋃ μ ∈ spectrum 𝕜 T, Metric.ball μ ε) ⊆ T.pseudospectrum ε := by
  simp only [Set.iUnion_subset_iff]
  intro μ hμ z hz
  rw [spectrum_eq_of_finiteDimensional, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine mem_pseudospectrum_iff_exists_ne_zero.mpr ⟨v, hv.2, ?_⟩
  have hTv : T v = μ • v := hv.apply_eq_smul
  rw [hTv, ← sub_smul, norm_smul, ← dist_eq_norm]
  exact mul_lt_mul_of_pos_right (Metric.mem_ball.mp hz) (norm_pos_iff.mpr hv.2)

/-- **Pseudospectra and resolvents.** For `ε > 0` and `z` outside the spectrum of `T`, the scalar
`z` is in the `ε`-pseudospectrum exactly when the resolvent `(z - T)⁻¹` has norm greater than
`ε⁻¹`. The space need not be complete or finite-dimensional. -/
theorem mem_pseudospectrum_iff_inv_lt_norm_inverse (T : E →L[𝕜] E) {ε : ℝ} (hε : 0 < ε) {z : 𝕜}
    (hz : z ∉ spectrum 𝕜 T) :
    z ∈ T.pseudospectrum ε ↔ ε⁻¹ < ‖Ring.inverse (z • (1 : E →L[𝕜] E) - T)‖ := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hz
  set R := Ring.inverse (z • (1 : E →L[𝕜] E) - T)
  rw [mem_pseudospectrum_iff_exists_ne_zero, inv_lt_iff_one_lt_mul₀ hε]
  constructor
  · rintro ⟨v, hv, hlt⟩
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    -- `‖v‖ ≤ ‖(z - T)⁻¹‖ ‖(z - T) v‖ < ‖(z - T)⁻¹‖ ε ‖v‖`
    have hle : ‖v‖ ≤ ‖R‖ * ‖z • v - T v‖ := by
      simpa using (congrArg norm (ringInverse_apply_apply hz v)).symm.trans_le (R.le_opNorm _)
    have hR : 0 < ‖R‖ := pos_of_mul_pos_left (hpos.trans_le hle) (norm_nonneg _)
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    calc 1 * ‖v‖ ≤ ‖R‖ * ‖z • v - T v‖ := by rwa [one_mul]
      _ < ‖R‖ * (ε * ‖v‖) := mul_lt_mul_of_pos_left hlt hR
      _ = ‖R‖ * ε * ‖v‖ := (mul_assoc _ _ _).symm
  · intro h
    rw [← inv_lt_iff_one_lt_mul₀ hε] at h
    obtain ⟨y, hy, hlt⟩ := R.exists_lt_apply_of_lt_opNorm h
    refine ⟨R y, norm_pos_iff.1 ((inv_pos.2 hε).trans hlt), ?_⟩
    have hRy : z • R y - T (R y) = y := by simpa using apply_ringInverse_apply hz y
    rw [hRy]
    rw [inv_lt_iff_one_lt_mul₀ hε, mul_comm] at hlt
    exact hy.trans hlt

/-- **Pseudospectra and resolvents**, in finite dimension: for `ε > 0`, `z` is in the
`ε`-pseudospectrum of `T` exactly when it is in the spectrum of `T` or the resolvent `(z - T)⁻¹`
has norm greater than `ε⁻¹`. At a point of the spectrum `Ring.inverse` is `0`, so the second
alternative fails there. -/
theorem mem_pseudospectrum_iff_resolvent [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) {ε : ℝ}
    (hε : 0 < ε) (z : 𝕜) :
    z ∈ T.pseudospectrum ε ↔
      z ∈ spectrum 𝕜 T ∨ ε⁻¹ < ‖Ring.inverse (z • (1 : E →L[𝕜] E) - T)‖ := by
  by_cases hz : z ∈ spectrum 𝕜 T
  · exact iff_of_true (T.spectrum_subset_pseudospectrum hε hz) (.inl hz)
  · rw [T.mem_pseudospectrum_iff_inv_lt_norm_inverse hε hz, or_iff_right hz]

end ContinuousLinearMap
