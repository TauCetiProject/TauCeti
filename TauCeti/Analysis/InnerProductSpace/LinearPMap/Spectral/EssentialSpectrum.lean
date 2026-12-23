/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.EssentialSpectrum
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.PointMass
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The essential spectrum of a self-adjoint operator

Let `A` be a self-adjoint operator on a complex Hilbert space, with spectral measure `P_A`. Its
essential spectrum `LinearPMap.essentialSpectrum A` is the spectrum without the isolated eigenvalues
of finite multiplicity. This file describes the complement of the essential spectrum in two other
ways. For a real `t` the following are equivalent:

* `t` is not in the essential spectrum;
* `t I - A` is Fredholm: its kernel is finite-dimensional and its range is closed and of finite
  codimension (`IsSelfAdjoint.notMem_essentialSpectrum_iff`, for every complex number);
* `P_A((t - ε, t + ε))` has finite rank for some `ε > 0`
  (`IsSelfAdjoint.ofReal_notMem_essentialSpectrum_iff_exists_finiteDimensional`).

All three pass through the punctured window `(t - ε, t + ε) \ {t}`. The spectral measure vanishes on
some punctured window exactly when `t` is not an accumulation point of the spectrum
(`IsSelfAdjoint.accPt_ofReal_spectrum_iff`), and exactly when `t I - A` has closed range
(`IsSelfAdjoint.isClosed_range_smulSub_iff`). If `P_A` has finite rank on one window, then the
ranges on the smaller punctured windows decrease to zero, so one of them is zero.

## Main results

* `IsSelfAdjoint.mem_pointSpectrum_of_not_accPt`: isolated points of the spectrum are eigenvalues.
* `IsSelfAdjoint.isClosed_range_smulSub_iff`: `z I - A` has closed range exactly when `z` is not an
  accumulation point of the spectrum.
* `IsSelfAdjoint.notMem_essentialSpectrum_iff`: the Fredholm characterization.
* `IsSelfAdjoint.ofReal_mem_essentialSpectrum_iff`, `IsSelfAdjoint.ofReal_mem_discreteSpectrum_iff`:
  the essential and discrete spectra in terms of `P_A`.
* `IsSelfAdjoint.finiteDimensional_range_spectralPVM_proj_of_isCompact`: `P_A` has finite rank on
  every compact set of real numbers disjoint from the essential spectrum.
* `IsSelfAdjoint.mem_essentialSpectrum_toPMap_top_iff`: for a bounded self-adjoint operator `T`, the
  essential spectrum is the set of `z` for which `T - z` is not a Fredholm operator.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, §6.4, p. 145, (6.27) and (6.28).
-/

public section

open Filter LinearPMap MeasureTheory Set TauCeti Topology

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-! ### Accumulation points of the spectrum -/

/-- A real `t` is an accumulation point of the spectrum of a self-adjoint operator exactly when the
spectral measure charges every punctured window `(t - ε, t + ε) \ {t}`. -/
theorem accPt_ofReal_spectrum_iff (hA : IsSelfAdjoint A) (t : ℝ) :
    AccPt (t : ℂ) (𝓟 A.spectrum) ↔ ∀ ε > 0, (A.spectralPVM hA).proj (Ioo (t - ε) (t + ε) \ {t})
      (measurableSet_Ioo.diff (measurableSet_singleton t)) ≠ 0 := by
  rw [accPt_iff_nhds]
  refine ⟨fun h ε hε h0 ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨z, ⟨hzt, hz⟩, hne⟩ := h _ (Metric.ball_mem_nhds _ hε)
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, (s : ℂ) = z :=
      hA.spectrum_subset_range_ofReal hz
    have hs : s ∈ Ioo (t - ε) (t + ε) \ {t} := by
      refine ⟨?_, fun hst ↦ hne (congrArg _ hst)⟩
      rwa [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, ← Metric.mem_ball,
        Real.ball_eq_Ioo] at hzt
    -- The punctured window is a neighbourhood of `s`, on which the spectral measure vanishes.
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.isOpen_iff.1 (isOpen_Ioo.sdiff isClosed_singleton) s hs
    rw [Real.ball_eq_Ioo] at hsub
    exact (hA.ofReal_mem_spectrum_iff s).1 hz δ hδ
      (ProjValMeasure.proj_eq_zero_of_subset _ hsub _ _ h0)
  · by_contra! hcon
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine h ε hε (hA.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet _
      fun s hs ↦ ?_)
    by_contra hsA
    refine hs.2 (Complex.ofReal_injective (hcon s ⟨hεU ?_, (A.mem_spectrum_iff _).2 hsA⟩))
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, ← Metric.mem_ball, Real.ball_eq_Ioo]
    exact hs.1

/-- If the spectral measure of a self-adjoint operator vanishes on a punctured window around `t`,
then its projection on the whole window is that of the point `t`. -/
private theorem spectralPVM_proj_Ioo_eq_singleton (hA : IsSelfAdjoint A) {t ε : ℝ} (hε : 0 < ε)
    (h : (A.spectralPVM hA).proj (Ioo (t - ε) (t + ε) \ {t})
      (measurableSet_Ioo.diff (measurableSet_singleton t)) = 0) :
    (A.spectralPVM hA).proj (Ioo (t - ε) (t + ε)) measurableSet_Ioo =
      (A.spectralPVM hA).proj {t} (measurableSet_singleton t) := by
  have ht : {t} ⊆ Ioo (t - ε) (t + ε) := singleton_subset_iff.2 ⟨by linarith, by linarith⟩
  rw [← add_zero ((A.spectralPVM hA).proj {t} _), ← h,
    ← (A.spectralPVM hA).proj_union _ _ disjoint_sdiff_right]
  exact (A.spectralPVM hA).proj_congr (union_sdiff_cancel ht).symm _ _

/-- **Isolated points of the spectrum are eigenvalues**, for a self-adjoint operator. -/
theorem mem_pointSpectrum_of_not_accPt (hA : IsSelfAdjoint A) {z : ℂ} (hz : z ∈ A.spectrum)
    (h : ¬AccPt z (𝓟 A.spectrum)) : z ∈ A.pointSpectrum := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z :=
      hA.spectrum_subset_range_ofReal hz
  rw [hA.accPt_ofReal_spectrum_iff] at h
  push Not at h
  obtain ⟨ε, hε, h0⟩ := h
  rw [hA.ofReal_mem_pointSpectrum_iff, ← hA.spectralPVM_proj_Ioo_eq_singleton hε h0]
  exact (hA.ofReal_mem_spectrum_iff t).1 hz ε hε

/-- A complex number lies outside the essential spectrum of a self-adjoint operator exactly when it
is not an accumulation point of the spectrum and `ker (z I - A)` is finite-dimensional. Points of
the resolvent set are included. -/
theorem notMem_essentialSpectrum_iff_not_accPt (hA : IsSelfAdjoint A) (z : ℂ) :
    z ∉ A.essentialSpectrum ↔
      FiniteDimensional ℂ (LinearMap.ker (A.smulSub z)) ∧ ¬AccPt z (𝓟 A.spectrum) := by
  by_cases hz : z ∈ A.spectrum
  · rw [mem_essentialSpectrum_iff, not_and_not_right, mem_discreteSpectrum_iff]
    exact ⟨fun h ↦ ⟨(h hz).2.2, (h hz).2.1⟩,
      fun h _ ↦ ⟨hA.mem_pointSpectrum_of_not_accPt hz h.2, h.2, h.1⟩⟩
  · refine iff_of_true (fun h ↦ hz (essentialSpectrum_subset_spectrum h)) ⟨?_, fun h ↦ hz ?_⟩
    · have hker : LinearMap.ker (A.smulSub z) = ⊥ := by
        by_contra h
        exact hz (pointSpectrum_subset_spectrum (mem_pointSpectrum_iff_ker_smulSub_ne_bot.2 h))
      rw [hker]
      infer_instance
    · exact isClosed_iff_accPt.1 A.isClosed_spectrum z h

/-! ### Closed range and the Fredholm property -/

/-- A spectral projection of a set not containing `t` maps into the orthogonal complement of the
eigenspace of `t`. -/
private theorem mem_orthogonal_ker_subScalar (hA : IsSelfAdjoint A) {t : ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) (htB : t ∉ B) {x : H}
    (hx : (A.spectralPVM hA).proj B hB x = x) : x ∈ (A.subScalar (t : ℂ)).kerᗮ := by
  rw [← hA.range_spectralPVM_proj_singleton, ← Submodule.starProjection_apply_eq_zero_iff,
    ProjValMeasure.starProjection_range_proj, ← hx]
  simpa using DFunLike.congr_fun (ProjValMeasure.proj_mul_eq_zero_of_disjoint
    (A.spectralPVM hA) (measurableSet_singleton t) hB (disjoint_singleton_left.2 htB)) x

/-- If `A - t` is bounded below on the orthogonal complement of its kernel, then the spectral
measure of `A` vanishes on a punctured window around `t`: a vector `x` of the punctured window of radius `ε`
is orthogonal to the kernel and satisfies `‖(A - t) x‖ ≤ ε ‖x‖`. -/
private theorem exists_spectralPVM_proj_eq_zero_of_norm_le (hA : IsSelfAdjoint A) {t c : ℝ}
    (hc : 0 < c) (hle : ∀ u : (A.subScalar (t : ℂ)).domain, (u : H) ∈ (A.subScalar (t : ℂ)).kerᗮ →
      ‖(u : H)‖ ≤ c * ‖A.subScalar (t : ℂ) u‖) :
    ∃ ε > 0, (A.spectralPVM hA).proj (Ioo (t - ε) (t + ε) \ {t})
      (measurableSet_Ioo.diff (measurableSet_singleton t)) = 0 := by
  refine ⟨(2 * c)⁻¹, by positivity, ?_⟩
  set ε := (2 * c)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  set B := Ioo (t - ε) (t + ε) \ {t}
  have hB : MeasurableSet B := measurableSet_Ioo.diff (measurableSet_singleton t)
  refine (ProjValMeasure.proj_eq_zero_iff_range_eq_bot _ hB).2
    ((Submodule.eq_bot_iff _).2 fun x ⟨y, hy⟩ ↦ ?_)
  have hx : (A.spectralPVM hA).proj B hB x = x := by
    rw [← hy]
    exact ProjValMeasure.proj_apply_proj _ _ _ _
  have hBε : ∀ s ∈ B, |s - t| ≤ ε := fun s hs ↦
    abs_sub_le_iff.2 ⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩
  have hgraph := hA.mem_graph_spectralCut B hB t ε hε0.le hBε x
  rw [hx] at hgraph
  obtain ⟨hxA, hAx⟩ := (exists_apply_eq_iff_mem_graph A).2 hgraph
  have h := hle ⟨x, by simpa using hxA⟩
    (hA.mem_orthogonal_ker_subScalar hB (fun h ↦ h.2 rfl) hx)
  have hnorm : ‖A.subScalar (t : ℂ) ⟨x, by simpa using hxA⟩‖ ≤ ε * ‖x‖ := by
    rw [subScalar_apply, hAx, add_sub_cancel_right]
    exact ContinuousLinearMap.le_of_opNorm_le _ (hA.norm_spectralCut_le _ _ _ _ _ _) x
  have : ‖x‖ ≤ 2⁻¹ * ‖x‖ := calc
    ‖x‖ ≤ c * (ε * ‖x‖) := h.trans (mul_le_mul_of_nonneg_left hnorm hc.le)
    _ = 2⁻¹ * ‖x‖ := by rw [hε]; field_simp
  exact norm_le_zero_iff.1 (by linarith)

/-- For a real `t`, the shift `t I - A` of a self-adjoint operator has closed range exactly when
`t` is not an accumulation point of the spectrum. -/
private theorem isClosed_range_smulSub_ofReal_iff (hA : IsSelfAdjoint A) (t : ℝ) :
    _root_.IsClosed (LinearMap.range (A.smulSub (t : ℂ)) : Set H) ↔
      ¬AccPt (t : ℂ) (𝓟 A.spectrum) := by
  rw [range_smulSub, hA.accPt_ofReal_spectrum_iff]
  push Not
  have hcl := (hA.subScalar_ofReal t).isClosed
  constructor
  · intro hR
    obtain ⟨c, hc, hle⟩ := LinearPMap.exists_norm_le_mul_norm_of_isClosed_range hcl hR
    exact hA.exists_spectralPVM_proj_eq_zero_of_norm_le hc hle
  · -- The spectral measure has the gap `(t - ε, t + ε)` on the orthogonal complement of `ker`.
    rintro ⟨ε, hε, h0⟩
    refine LinearPMap.isClosed_range_of_norm_le_mul_norm hcl (c := ε⁻¹) fun u hu ↦ ?_
    have hB := (measurableSet_singleton t).compl
    have hu' : (u : H) ∈ ((A.spectralPVM hA).proj {t}ᶜ hB).range := by
      rw [← hA.range_spectralPVM_proj_singleton, ← Submodule.starProjection_apply_eq_zero_iff,
        ProjValMeasure.starProjection_range_proj] at hu
      refine ⟨u, ?_⟩
      rw [ContinuousLinearMap.coe_coe, ProjValMeasure.proj_compl _ _ (measurableSet_singleton t),
        _root_.sub_apply,
        hu, sub_zero, ContinuousLinearMap.id_apply]
    have hgap : (A.spectralPVM hA).proj ({t}ᶜ ∩ Ioo (t - ε) (t + ε))
        (hB.inter measurableSet_Ioo) = 0 := by
      rw [← h0]
      exact ProjValMeasure.proj_congr _ (by rw [inter_comm, Set.sdiff_eq]) _ _
    have h := hA.mul_norm_le_norm_smul_sub_of_mem_range_spectralPVM_proj hB hgap
      (x := ⟨u, by simpa using u.property⟩) hu'
    rw [← div_eq_inv_mul, le_div_iff₀ hε, mul_comm]
    rwa [subScalar_apply, norm_sub_rev]

/-- **Closed range of a shift.** For a self-adjoint operator `A`, the shift `z I - A` has closed
range exactly when `z` is not an accumulation point of the spectrum. -/
theorem isClosed_range_smulSub_iff (hA : IsSelfAdjoint A) (z : ℂ) :
    _root_.IsClosed (LinearMap.range (A.smulSub z) : Set H) ↔ ¬AccPt z (𝓟 A.spectrum) := by
  by_cases hz : z ∈ A.spectrum
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z :=
      hA.spectrum_subset_range_ofReal hz
    exact hA.isClosed_range_smulSub_ofReal_iff t
  · refine iff_of_true ?_ fun h ↦
      hz (isClosed_iff_accPt.1 A.isClosed_spectrum z h)
    have hsurj := (LinearPMap.smul_sub_bijective (A := A) (by simpa [mem_spectrum_iff] using hz)).2
    rw [coe_range_smulSub, hsurj.range_eq]
    exact isClosed_univ

/-- For a self-adjoint operator, the range of a shift `z I - A` with finite-dimensional kernel has
finite codimension as soon as it is closed. -/
theorem finiteDimensional_quotient_range_smulSub (hA : IsSelfAdjoint A) {z : ℂ}
    (hker : FiniteDimensional ℂ (LinearMap.ker (A.smulSub z)))
    (hR : _root_.IsClosed (LinearMap.range (A.smulSub z) : Set H)) :
    FiniteDimensional ℂ (H ⧸ LinearMap.range (A.smulSub z)) := by
  by_cases hz : z ∈ A.spectrum
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : ℂ) = z :=
      hA.spectrum_subset_range_ofReal hz
    have : CompleteSpace (LinearMap.range (A.smulSub (t : ℂ))) := hR.completeSpace_coe
    have horth : (LinearMap.range (A.smulSub (t : ℂ)))ᗮ = (A.subScalar (t : ℂ)).ker := by
      rw [range_smulSub]
      exact (hA.subScalar_ofReal t).orthogonal_range_eq_ker
    exact Module.Finite.equiv ((A.kerSmulSubEquiv (t : ℂ)).trans
      ((LinearEquiv.ofEq _ _ horth.symm).trans (Submodule.quotientEquivOfIsCompl _ _
        (LinearMap.range (A.smulSub (t : ℂ))).isCompl_orthogonal).symm))
  · have hsurj := (LinearPMap.smul_sub_bijective (A := A) (by simpa [mem_spectrum_iff] using hz)).2
    have : LinearMap.range (A.smulSub z) = ⊤ :=
      SetLike.coe_injective (by rw [coe_range_smulSub, hsurj.range_eq, Submodule.top_coe])
    rw [this]
    infer_instance

/-- **Fredholm characterization of the essential spectrum.** For a self-adjoint operator `A` on a
complex Hilbert space, `z` lies outside the essential spectrum exactly when `z I - A : dom A → H` is
Fredholm: its kernel is finite-dimensional and its range is closed and of finite codimension. -/
theorem notMem_essentialSpectrum_iff (hA : IsSelfAdjoint A) (z : ℂ) :
    z ∉ A.essentialSpectrum ↔ FiniteDimensional ℂ (LinearMap.ker (A.smulSub z)) ∧
      _root_.IsClosed (LinearMap.range (A.smulSub z) : Set H) ∧
      FiniteDimensional ℂ (H ⧸ LinearMap.range (A.smulSub z)) := by
  rw [hA.notMem_essentialSpectrum_iff_not_accPt, ← hA.isClosed_range_smulSub_iff]
  exact and_congr_right fun hker ↦
    ⟨fun hR ↦ ⟨hR, hA.finiteDimensional_quotient_range_smulSub hker hR⟩, And.left⟩

/-- A self-adjoint operator on a finite-dimensional space has empty essential spectrum. -/
@[simp]
theorem essentialSpectrum_eq_empty [FiniteDimensional ℂ H] (hA : IsSelfAdjoint A) :
    A.essentialSpectrum = ∅ :=
  eq_empty_of_forall_notMem fun z ↦ (hA.notMem_essentialSpectrum_iff z).2
    ⟨inferInstance, Submodule.isClosed_of_finiteDimensional _, inferInstance⟩

/-- **The essential spectrum of a bounded operator.** For a bounded self-adjoint operator `T`,
regarded as an everywhere defined partial linear map, `z` lies in the essential spectrum exactly
when `T - z` is not a Fredholm operator. -/
theorem mem_essentialSpectrum_toPMap_top_iff {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (z : ℂ) :
    z ∈ ((T : H →ₗ[ℂ] H).toPMap ⊤).essentialSpectrum ↔
      ¬(T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm := by
  rw [← not_iff_not, not_not, (isSelfAdjoint_toPMap_top hT).notMem_essentialSpectrum_iff]
  have hker : (((T : H →ₗ[ℂ] H).toPMap ⊤).subScalar z).ker =
      (T - algebraMap ℂ (H →L[ℂ] H) z).ker := by
    ext x
    simp [mem_ker_subScalar_iff, sub_eq_zero, Algebra.algebraMap_eq_smul_one]
  have hrange : LinearMap.range (((T : H →ₗ[ℂ] H).toPMap ⊤).smulSub z) =
      (T - algebraMap ℂ (H →L[ℂ] H) z).range := by
    rw [range_smulSub]
    ext y
    simp [Algebra.algebraMap_eq_smul_one]
  have hequiv := (((T : H →ₗ[ℂ] H).toPMap ⊤).kerSmulSubEquiv z).trans (LinearEquiv.ofEq _ _ hker)
  rw [show FiniteDimensional ℂ _ ↔ _ from Module.Finite.equiv_iff hequiv, hrange]
  exact ⟨fun ⟨h₁, _, h₂⟩ ↦ .of_finite_ker_coker _ h₁ h₂,
    fun h ↦ ⟨h.finite_ker, h.isClosed_range, h.finite_coker⟩⟩

/-! ### Finite-rank spectral projections -/

/-- **Spectral-projection characterization of the essential spectrum.** A real `t` lies outside the
essential spectrum of a self-adjoint operator exactly when `P_A((t - ε, t + ε))` has finite rank for
some `ε > 0`. -/
theorem ofReal_notMem_essentialSpectrum_iff_exists_finiteDimensional (hA : IsSelfAdjoint A)
    (t : ℝ) :
    (t : ℂ) ∉ A.essentialSpectrum ↔ ∃ ε > 0, FiniteDimensional ℂ
      ((A.spectralPVM hA).proj (Ioo (t - ε) (t + ε)) measurableSet_Ioo).range := by
  have hker : FiniteDimensional ℂ (LinearMap.ker (A.smulSub (t : ℂ))) ↔ FiniteDimensional ℂ
      ((A.spectralPVM hA).proj {t} (measurableSet_singleton t)).range := by
    rw [hA.range_spectralPVM_proj_singleton]
    exact Module.Finite.equiv_iff (A.kerSmulSubEquiv (t : ℂ))
  rw [hA.notMem_essentialSpectrum_iff_not_accPt, hker, hA.accPt_ofReal_spectrum_iff]
  push Not
  refine ⟨fun ⟨hfin, ε, hε, h0⟩ ↦ ⟨ε, hε, ?_⟩, fun ⟨ε, hε, hfin⟩ ↦ ⟨?_, ?_⟩⟩
  · rwa [hA.spectralPVM_proj_Ioo_eq_singleton hε h0]
  · have ht : {t} ⊆ Ioo (t - ε) (t + ε) := singleton_subset_iff.2 ⟨by linarith, by linarith⟩
    exact Submodule.finiteDimensional_of_le
      (ProjValMeasure.range_proj_mono _ ht (measurableSet_singleton t) measurableSet_Ioo)
  · -- The punctured windows of radius `ε / (n + 1)` decrease to the empty set.
    have hle (n : ℕ) : ε / (n + 1) ≤ ε := div_le_self hε.le (by linarith [n.cast_nonneg (α := ℝ)])
    let B (n : ℕ) : Set ℝ := Ioo (t - ε / (n + 1)) (t + ε / (n + 1)) \ {t}
    have hB (n : ℕ) : MeasurableSet (B n) :=
      measurableSet_Ioo.diff (measurableSet_singleton t)
    have hanti : Antitone B := fun m n hmn ↦ by
      have : ε / (n + 1) ≤ ε / (m + 1) := by gcongr
      exact sdiff_subset_sdiff_left (Ioo_subset_Ioo (by linarith) (by linarith))
    have hempty : ⋂ n, B n = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs ↦ ?_
      rw [mem_iInter] at hs
      have hst : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 (hs 0).2)
      obtain ⟨n, hn⟩ := exists_nat_gt (ε / |s - t|)
      have hsn : |s - t| < ε / (n + 1) :=
        abs_sub_lt_iff.2 ⟨by linarith [(hs n).1.2], by linarith [(hs n).1.1]⟩
      rw [lt_div_iff₀ (by positivity)] at hsn
      rw [div_lt_iff₀ hst] at hn
      nlinarith
    have hB₀ : B 0 ⊆ Ioo (t - ε) (t + ε) :=
      sdiff_subset.trans (Ioo_subset_Ioo (by linarith [hle 0]) (by linarith [hle 0]))
    obtain ⟨n, hn⟩ := (A.spectralPVM hA).exists_proj_eq_zero_of_antitone hB hanti hempty (i₀ := 0)
      (Submodule.finiteDimensional_of_le
        (ProjValMeasure.range_proj_mono _ hB₀ (hB 0) measurableSet_Ioo))
    exact ⟨ε / (n + 1), by positivity, hn⟩

/-- **The essential spectrum in terms of the spectral measure**: a real `t` lies in the essential
spectrum of a self-adjoint operator exactly when `P_A((t - ε, t + ε))` has infinite rank for every
`ε > 0`. -/
theorem ofReal_mem_essentialSpectrum_iff (hA : IsSelfAdjoint A) (t : ℝ) :
    (t : ℂ) ∈ A.essentialSpectrum ↔ ∀ ε > 0, ¬FiniteDimensional ℂ
      ((A.spectralPVM hA).proj (Ioo (t - ε) (t + ε)) measurableSet_Ioo).range := by
  simpa using (hA.ofReal_notMem_essentialSpectrum_iff_exists_finiteDimensional t).not

/-- **The discrete spectrum in terms of the spectral measure**: a real `t` lies in the discrete
spectrum of a self-adjoint operator exactly when `P_A({t}) ≠ 0` and `P_A((t - ε, t + ε))` has finite
rank for some `ε > 0`. -/
theorem ofReal_mem_discreteSpectrum_iff (hA : IsSelfAdjoint A) (t : ℝ) :
    (t : ℂ) ∈ A.discreteSpectrum ↔
      (A.spectralPVM hA).proj {t} (measurableSet_singleton t) ≠ 0 ∧ ∃ ε > 0, FiniteDimensional ℂ
        ((A.spectralPVM hA).proj (Ioo (t - ε) (t + ε)) measurableSet_Ioo).range := by
  rw [← hA.ofReal_mem_pointSpectrum_iff,
    ← hA.ofReal_notMem_essentialSpectrum_iff_exists_finiteDimensional]
  refine ⟨fun h ↦ ⟨discreteSpectrum_subset_pointSpectrum h,
    disjoint_left.1 disjoint_discreteSpectrum_essentialSpectrum h⟩, fun ⟨hp, he⟩ ↦ ?_⟩
  by_contra hd
  exact he (mem_essentialSpectrum_iff.2 ⟨pointSpectrum_subset_spectrum hp, hd⟩)

/-- **Finite rank away from the essential spectrum.** The spectral projection of a self-adjoint
operator on a compact set of real numbers disjoint from the essential spectrum has finite rank. -/
theorem finiteDimensional_range_spectralPVM_proj_of_isCompact (hA : IsSelfAdjoint A) {K : Set ℝ}
    (hK : IsCompact K) (hKA : ∀ t ∈ K, (t : ℂ) ∉ A.essentialSpectrum) :
    FiniteDimensional ℂ ((A.spectralPVM hA).proj K hK.measurableSet).range := by
  -- Cover `K` by finitely many windows of finite rank.
  obtain ⟨B, hB, hKB, hfin⟩ : ∃ (B : Set ℝ) (hB : MeasurableSet B), K ⊆ B ∧
      FiniteDimensional ℂ ((A.spectralPVM hA).proj B hB).range := by
    refine hK.induction_on ⟨∅, .empty, Subset.rfl, ?_⟩
      (fun s t hst ⟨B, hB, htB, h⟩ ↦ ⟨B, hB, hst.trans htB, h⟩)
      (fun s t ⟨B, hB, hsB, h⟩ ⟨C, hC, htC, h'⟩ ↦
        ⟨B ∪ C, hB.union hC, union_subset_union hsB htC, ?_⟩) fun t ht ↦ ?_
    · rw [(ProjValMeasure.proj_eq_zero_iff_range_eq_bot _ .empty).1 (ProjValMeasure.proj_empty _)]
      infer_instance
    · rw [ProjValMeasure.range_proj_union _ hB hC]
      infer_instance
    · obtain ⟨ε, hε, h⟩ :=
        (hA.ofReal_notMem_essentialSpectrum_iff_exists_finiteDimensional t).1 (hKA t ht)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)), _,
        measurableSet_Ioo, Subset.rfl, h⟩
  exact Submodule.finiteDimensional_of_le (ProjValMeasure.range_proj_mono _ hKB _ hB)

end IsSelfAdjoint
