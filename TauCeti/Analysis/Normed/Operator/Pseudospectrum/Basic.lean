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

For a bounded operator `T` on a normed space `E` and a real `ε > 0`, the (open)
`ε`-*pseudospectrum* `T.pseudospectrum ε` is the spectrum of `T` together with the scalars `z`
admitting a unit vector `v` with residual `‖z • v - T v‖ < ε`. It is empty for `ε ≤ 0` and on the
zero space, and it grows with `ε`. The norm of `E` is arbitrary; nothing is specific to Hilbert
spaces.

This is the operator pseudospectrum of Trefethen and Embree: it is the set where the resolvent
norm exceeds `ε⁻¹`, with the convention that this norm is infinite on the spectrum
(`ContinuousLinearMap.mem_pseudospectrum_iff_resolvent`), and on a Banach space it is the union
of the spectra of the perturbations `T + Δ` with `‖Δ‖ < ε`
(`ContinuousLinearMap.mem_pseudospectrum_iff_exists_mem_spectrum_add`). In finite dimension over
`ℝ` or `ℂ` every point of the spectrum is an eigenvalue, so the pseudospectrum is the set of `z`
with a unit vector of residual below `ε`, the definition of Trefethen and Embree for matrices
(`ContinuousLinearMap.pseudospectrum_eq_setOf_exists_norm_eq_one`). In infinite dimension
a point of the spectrum need not be an approximate eigenvalue: for the unilateral shift on `ℓ²`,
`0` is in the spectrum, but every unit vector has residual `1` at `0`.

## Main definitions

* `ContinuousLinearMap.pseudospectrum`: the open `ε`-pseudospectrum of a bounded operator.

## Main results

* `ContinuousLinearMap.spectrum_subset_pseudospectrum`: every pseudospectrum of positive radius
  contains the spectrum, and `ContinuousLinearMap.iInter_pseudospectrum`: the spectrum is their
  intersection.

Over `ℝ` or `ℂ`:

* `ContinuousLinearMap.pseudospectrum_eq_setOf_exists_norm_eq_one`: in finite dimension, the
  `ε`-pseudospectrum is the set of `z` with a unit vector of residual below `ε`, for every `ε`.
* `ContinuousLinearMap.mem_pseudospectrum_iff_exists_ne_zero`: the homogeneous form of the
  definition, `‖z • v - T v‖ < ε ‖v‖` for some nonzero `v`.
* `ContinuousLinearMap.pseudospectrum_zero`: on a nonzero space the pseudospectrum of the zero
  operator is the open ball of radius `ε` about `0`.
* `ContinuousLinearMap.mem_pseudospectrum_iff_inv_lt_norm_inverse`: for `ε > 0` and `z` outside
  the spectrum, `z` is in the `ε`-pseudospectrum exactly when `ε⁻¹ < ‖(z - T)⁻¹‖`;
  `ContinuousLinearMap.mem_pseudospectrum_iff_resolvent`: for `ε > 0`, `z` is in the
  `ε`-pseudospectrum exactly when it is in the spectrum or `ε⁻¹ < ‖(z - T)⁻¹‖`.
* `ContinuousLinearMap.pseudospectrum_add_subset`: on a Banach space, a perturbation `Δ` moves the
  pseudospectrum by at most `‖Δ‖`, that is `(T + Δ).pseudospectrum δ ⊆ T.pseudospectrum (δ + ‖Δ‖)`.
* `ContinuousLinearMap.mem_pseudospectrum_iff_exists_mem_spectrum_add`: on a Banach space, `z` is
  in the `ε`-pseudospectrum of `T` exactly when it is in the spectrum of `T + Δ` for some `Δ` with
  `‖Δ‖ < ε`; `ContinuousLinearMap.mem_pseudospectrum_iff_exists_hasEigenvalue_add` is the same
  statement with the eigenvalues of `T + Δ`, in finite dimension.
* `ContinuousLinearMap.iUnion_ball_subset_pseudospectrum`: on a Banach space, the open
  `ε`-discs about the points of the spectrum lie in the `ε`-pseudospectrum.

The inverse is `Ring.inverse`, which is `0` at a non-invertible operator; this is why the
resolvent descriptions treat the spectrum separately.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra: The Behavior of Nonnormal Matrices
  and Operators*, Princeton University Press, 2005, §2, (2.1)–(2.6) and Theorem 2.1, pp. 13–16;
  Theorem 2.2, (2.16), p. 19; and §4, for operators on Banach spaces.
* S. Bögli and P. Siegl, *Remarks on the convergence of pseudospectra*, arXiv:1408.3431, (1): the
  resolvent definition for closed operators on Banach spaces, with the resolvent norm infinite on
  the spectrum.

The Euclidean matrix versions of the perturbation and resolvent descriptions are in
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
`NASC/Conditioning/Perturbation.lean`, from which the definition and the statements are adapted.
-/

public section

namespace ContinuousLinearMap

section Seminormed

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A scalar is outside the spectrum of an element exactly when `z • 1 - a` is a unit. This is
`spectrum.notMem_iff` with the scalar acting by `z • 1`, the form that operators come in. -/
theorem _root_.spectrum.notMem_iff_isUnit_smul_one_sub {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {a : A} {z : R} : z ∉ spectrum R a ↔ IsUnit (z • (1 : A) - a) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]

/-- The open `ε`-pseudospectrum of a bounded operator `T`: for `ε > 0`, the spectrum of `T`
together with the scalars `z` with a unit vector `v` whose residual `‖z • v - T v‖` is less than
`ε`. It is empty for `ε ≤ 0`, and on the zero space. For a finite-dimensional normed space over `ℝ`
or `ℂ` the spectrum lies in the second set, which is then the whole pseudospectrum
(`pseudospectrum_eq_setOf_exists_norm_eq_one`); in infinite dimension it need not. -/
def pseudospectrum (T : E →L[𝕜] E) (ε : ℝ) : Set 𝕜 :=
  {z | 0 < ε ∧ z ∈ spectrum 𝕜 T ∨ ∃ v : E, ‖v‖ = 1 ∧ ‖z • v - T v‖ < ε}

/-- Membership in the pseudospectrum: a point of the spectrum, for `ε > 0`, or a unit vector with
residual below `ε`. -/
theorem mem_pseudospectrum_iff {T : E →L[𝕜] E} {ε : ℝ} {z : 𝕜} :
    z ∈ T.pseudospectrum ε ↔
      0 < ε ∧ z ∈ spectrum 𝕜 T ∨ ∃ v : E, ‖v‖ = 1 ∧ ‖z • v - T v‖ < ε := Iff.rfl

/-- Every pseudospectrum of positive radius contains the spectrum. -/
theorem spectrum_subset_pseudospectrum (T : E →L[𝕜] E) {ε : ℝ} (hε : 0 < ε) :
    spectrum 𝕜 T ⊆ T.pseudospectrum ε :=
  fun _ hz ↦ .inl ⟨hε, hz⟩

/-- The pseudospectra increase with the radius. -/
@[gcongr]
theorem pseudospectrum_mono (T : E →L[𝕜] E) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    T.pseudospectrum ε₁ ⊆ T.pseudospectrum ε₂ :=
  fun _ hz ↦ hz.imp (fun hz ↦ ⟨hz.1.trans_le h, hz.2⟩) fun ⟨v, hv, hlt⟩ ↦ ⟨v, hv, hlt.trans_le h⟩

/-- The pseudospectrum of radius `ε ≤ 0` is empty. -/
theorem pseudospectrum_eq_empty_of_nonpos (T : E →L[𝕜] E) {ε : ℝ} (hε : ε ≤ 0) :
    T.pseudospectrum ε = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hz ↦ hz.elim (fun hz ↦ hε.not_gt hz.1)
    fun ⟨_, _, hv⟩ ↦ (hε.trans (norm_nonneg _)).not_gt hv

/-- On the zero space the spectrum is empty and there is no unit vector, so every pseudospectrum
is empty. -/
@[simp]
theorem pseudospectrum_eq_empty_of_subsingleton [Subsingleton E] (T : E →L[𝕜] E) (ε : ℝ) :
    T.pseudospectrum ε = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hz ↦ hz.elim
    (fun hz ↦ by simp [spectrum.of_subsingleton] at hz)
    fun ⟨v, hv, _⟩ ↦ ne_zero_of_norm_ne_zero (hv ▸ one_ne_zero) (Subsingleton.elim v 0)

/-- The spectrum is the intersection of the pseudospectra of positive radius. If `z - T` is
invertible, its inverse is continuous at `0`, so the unit vectors have residuals bounded away from
`0`. -/
theorem iInter_pseudospectrum (T : E →L[𝕜] E) :
    ⋂ ε > 0, T.pseudospectrum ε = spectrum 𝕜 T := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_)
    (Set.subset_iInter₂ fun ε hε ↦ T.spectrum_subset_pseudospectrum hε)
  simp only [Set.mem_iInter] at hz
  by_contra hzσ
  have hu : IsUnit (z • (1 : E →L[𝕜] E) - T) := by
    exact spectrum.notMem_iff_isUnit_smul_one_sub.1 hzσ
  set R := Ring.inverse (z • (1 : E →L[𝕜] E) - T)
  -- `R` maps the vectors of norm below some `δ` into the open unit ball.
  obtain ⟨δ, hδ, hR⟩ := Metric.continuousAt_iff.1 (R.continuous.continuousAt (x := 0)) 1 one_pos
  obtain ⟨v, hv, hlt⟩ := (hz δ hδ).resolve_left fun h ↦ hzσ h.2
  have hRv : R (z • v - T v) = v := by
    simpa using congrArg (· v) (Ring.inverse_mul_cancel _ hu)
  have h := hR (x := z • v - T v) (by rwa [dist_zero_right])
  rw [hRv, map_zero, dist_zero_right, hv] at h
  exact lt_irrefl 1 h

end Seminormed

/-- The homogeneous form of the pseudospectrum over `ℝ` or `ℂ`: `z` is in the `ε`-pseudospectrum
of `T` exactly when it is in the spectrum, for `ε > 0`, or `‖z • v - T v‖ < ε ‖v‖` for some
nonzero vector `v`. -/
theorem mem_pseudospectrum_iff_exists_ne_zero {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {T : E →L[𝕜] E} {ε : ℝ} {z : 𝕜} :
    z ∈ T.pseudospectrum ε ↔
      0 < ε ∧ z ∈ spectrum 𝕜 T ∨ ∃ v : E, v ≠ 0 ∧ ‖z • v - T v‖ < ε * ‖v‖ := by
  refine or_congr_right ⟨?_, ?_⟩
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
  rw [mem_pseudospectrum_iff_exists_ne_zero, spectrum.zero_eq, mem_ball_zero_iff]
  simp only [Set.mem_singleton_iff, zero_apply, sub_zero, norm_smul]
  refine ⟨?_, fun h ↦ .inr ⟨x, hx, mul_lt_mul_of_pos_right h hpos⟩⟩
  rintro (⟨hε, rfl⟩ | ⟨v, _, hlt⟩)
  · simpa using hε
  · exact lt_of_mul_lt_mul_right hlt (norm_nonneg v)

/-- In finite dimension the `ε`-pseudospectrum is, for every `ε`, the set of `z` with a unit
vector of residual below `ε`, the definition of Trefethen and Embree for matrices: a point of the
spectrum is an eigenvalue, and a unit eigenvector has residual `0`. -/
theorem pseudospectrum_eq_setOf_exists_norm_eq_one [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E)
    (ε : ℝ) : T.pseudospectrum ε = {z | ∃ v : E, ‖v‖ = 1 ∧ ‖z • v - T v‖ < ε} := by
  refine Set.Subset.antisymm (fun z hz ↦ hz.elim (fun ⟨hε, hz⟩ ↦ ?_) id) fun _ ↦ .inr
  rw [spectrum_eq_of_finiteDimensional, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx, hlt⟩ := (T.mem_approximatePointSpectrum_iff_forall_pos z).1
    (T.mem_approximatePointSpectrum_of_hasEigenvalue hz) ε hε
  exact ⟨x, hx, by rwa [norm_sub_rev]⟩

/-- **Pseudospectra and resolvents.** For `ε > 0` and `z` outside the spectrum of `T`, the scalar
`z` is in the `ε`-pseudospectrum exactly when the resolvent `(z - T)⁻¹` has norm greater than
`ε⁻¹`. The space need not be complete or finite-dimensional. -/
theorem mem_pseudospectrum_iff_inv_lt_norm_inverse (T : E →L[𝕜] E) {ε : ℝ} (hε : 0 < ε) {z : 𝕜}
    (hz : z ∉ spectrum 𝕜 T) :
    z ∈ T.pseudospectrum ε ↔ ε⁻¹ < ‖Ring.inverse (z • (1 : E →L[𝕜] E) - T)‖ := by
  rw [mem_pseudospectrum_iff_exists_ne_zero, or_iff_right fun h ↦ hz h.2]
  replace hz := spectrum.notMem_iff_isUnit_smul_one_sub.1 hz
  set R := Ring.inverse (z • (1 : E →L[𝕜] E) - T)
  rw [inv_lt_iff_one_lt_mul₀ hε]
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

/-- **Pseudospectra and resolvents**: for `ε > 0`, `z` is in the `ε`-pseudospectrum of `T`
exactly when it is in the spectrum of `T` or the resolvent `(z - T)⁻¹` has norm greater than
`ε⁻¹`. This is the definition of Trefethen and Embree, with the convention that the resolvent
norm is infinite on the spectrum. At a point of the spectrum `Ring.inverse` is `0`, so the second
alternative fails there. -/
theorem mem_pseudospectrum_iff_resolvent (T : E →L[𝕜] E) {ε : ℝ} (hε : 0 < ε) (z : 𝕜) :
    z ∈ T.pseudospectrum ε ↔
      z ∈ spectrum 𝕜 T ∨ ε⁻¹ < ‖Ring.inverse (z • (1 : E →L[𝕜] E) - T)‖ := by
  by_cases hz : z ∈ spectrum 𝕜 T
  · exact iff_of_true (T.spectrum_subset_pseudospectrum hε hz) (.inl hz)
  · rw [T.mem_pseudospectrum_iff_inv_lt_norm_inverse hε hz, or_iff_right hz]

/-- A perturbation `Δ` moves the pseudospectrum by at most `‖Δ‖`: on a Banach space, the
`δ`-pseudospectrum of `T + Δ` lies in the `(δ + ‖Δ‖)`-pseudospectrum of `T`. A point `z` of the
spectrum of `T + Δ` outside the spectrum of `T` has `‖(z - T)⁻¹‖⁻¹ ≤ ‖Δ‖`. -/
theorem pseudospectrum_add_subset [CompleteSpace E] (T Δ : E →L[𝕜] E) (δ : ℝ) :
    (T + Δ).pseudospectrum δ ⊆ T.pseudospectrum (δ + ‖Δ‖) := by
  rintro z (⟨hδ, hz⟩ | ⟨v, hv, hlt⟩)
  · have hε : 0 < δ + ‖Δ‖ := add_pos_of_pos_of_nonneg hδ (norm_nonneg Δ)
    by_cases hzT : z ∈ spectrum 𝕜 T
    · exact T.spectrum_subset_pseudospectrum hε hzT
    have : Nontrivial (E →L[𝕜] E) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      simp [spectrum.of_subsingleton] at hz
    -- `z - T` is invertible and `(z - T) - Δ` is not.
    have hu := spectrum.notMem_iff_isUnit_smul_one_sub.1 hzT
    have hnu : ¬IsUnit (z • (1 : E →L[𝕜] E) - T + -Δ) := by
      rw [← sub_eq_add_neg, ← sub_add_eq_sub_sub]
      exact fun h ↦ spectrum.notMem_iff_isUnit_smul_one_sub.2 h hz
    have hle := NormedRing.inv_norm_inverse_le_norm_of_not_isUnit_add hu hnu
    rw [norm_neg] at hle
    rw [T.mem_pseudospectrum_iff_inv_lt_norm_inverse hε hzT,
      inv_lt_comm₀ hε (norm_pos_iff.2 hu.ringInverse.ne_zero)]
    exact hle.trans_lt (lt_add_of_pos_left _ hδ)
  · refine .inr ⟨v, hv, ?_⟩
    have hΔ : ‖Δ v‖ ≤ ‖Δ‖ := by simpa only [hv, mul_one] using Δ.le_opNorm v
    calc ‖z • v - T v‖ = ‖z • v - (T + Δ) v + Δ v‖ := by rw [add_apply, sub_add_eq_sub_sub,
          sub_add_cancel]
      _ ≤ ‖z • v - (T + Δ) v‖ + ‖Δ v‖ := norm_add_le _ _
      _ < δ + ‖Δ‖ := add_lt_add_of_lt_of_le hlt hΔ

/-- **Pseudospectra and perturbations.** On a Banach space, `z` is in the `ε`-pseudospectrum of
`T` exactly when it is in the spectrum of `T + Δ` for some operator `Δ` of norm less than `ε`. -/
theorem mem_pseudospectrum_iff_exists_mem_spectrum_add [CompleteSpace E] (T : E →L[𝕜] E)
    (ε : ℝ) (z : 𝕜) :
    z ∈ T.pseudospectrum ε ↔ ∃ Δ : E →L[𝕜] E, ‖Δ‖ < ε ∧ z ∈ spectrum 𝕜 (T + Δ) := by
  constructor
  · rintro (⟨hε, hz⟩ | ⟨v, hv, hlt⟩)
    · exact ⟨0, by simpa using hε, by simpa using hz⟩
    have hv0 : v ≠ 0 := ne_zero_of_norm_ne_zero (hv ▸ one_ne_zero)
    -- A rank-one `Δ` of norm `‖T v - z • v‖` (Hahn–Banach) makes `v` a zero of `T - z + Δ`.
    obtain ⟨Δ, hΔ, hΔv⟩ := (T - z • (1 : E →L[𝕜] E)).exists_norm_eq_and_add_apply_eq_zero hv0
    refine ⟨Δ, by simpa [hΔ, hv, norm_sub_rev] using hlt, ?_⟩
    have hev : Module.End.HasEigenvalue (T + Δ).toLinearMap z :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
        (by simpa [sub_add_eq_add_sub, sub_eq_zero] using hΔv), hv0⟩
    exact (T + Δ).approximatePointSpectrum_subset_spectrum
      ((T + Δ).mem_approximatePointSpectrum_of_hasEigenvalue hev)
  · rintro ⟨Δ, hΔ, hz⟩
    simpa only [sub_add_cancel] using
      pseudospectrum_add_subset T Δ _ ((T + Δ).spectrum_subset_pseudospectrum (sub_pos.2 hΔ) hz)

/-- **Pseudospectra and perturbations**, in finite dimension: `z` is in the `ε`-pseudospectrum of
`T` exactly when it is an eigenvalue of `T + Δ` for some operator `Δ` of norm less than `ε`. -/
theorem mem_pseudospectrum_iff_exists_hasEigenvalue_add [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E)
    (ε : ℝ) (z : 𝕜) :
    z ∈ T.pseudospectrum ε ↔
      ∃ Δ : E →L[𝕜] E, ‖Δ‖ < ε ∧ Module.End.HasEigenvalue (T + Δ).toLinearMap z := by
  have := FiniteDimensional.completeSpace 𝕜 E
  simp only [mem_pseudospectrum_iff_exists_mem_spectrum_add, spectrum_eq_of_finiteDimensional,
    Module.End.hasEigenvalue_iff_mem_spectrum]

/-- **The `ε`-neighbourhood of the spectrum lies in the `ε`-pseudospectrum.** On a Banach space,
the open `ε`-disc about every point `μ` of the spectrum of `T` lies in the `ε`-pseudospectrum,
whatever the norm: a point `z` of the disc is in the spectrum of `T + (z - μ)`, a perturbation of
norm less than `ε`. -/
theorem iUnion_ball_subset_pseudospectrum [CompleteSpace E] (T : E →L[𝕜] E) (ε : ℝ) :
    (⋃ μ ∈ spectrum 𝕜 T, Metric.ball μ ε) ⊆ T.pseudospectrum ε := by
  simp only [Set.iUnion_subset_iff]
  intro μ hμ z hz
  have hzμ : ‖z - μ‖ < ε := by rwa [← dist_eq_norm, ← Metric.mem_ball]
  have hΔ : ‖(z - μ) • (1 : E →L[𝕜] E)‖ < ε := by
    refine ((norm_smul_le (z - μ) (1 : E →L[𝕜] E)).trans ?_).trans_lt hzμ
    exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le
  refine (T.mem_pseudospectrum_iff_exists_mem_spectrum_add ε z).2 ⟨_, hΔ, ?_⟩
  have h := (spectrum.add_mem_add_iff (s := z - μ)).2 hμ
  rwa [add_sub_cancel, Algebra.algebraMap_eq_smul_one, add_comm] at h

end ContinuousLinearMap
