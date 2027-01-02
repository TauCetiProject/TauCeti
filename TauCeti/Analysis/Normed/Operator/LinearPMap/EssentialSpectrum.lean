/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Perfect
public import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

/-!
# Discrete and essential spectrum of a partial linear map

The **discrete spectrum** of a partial linear map `A` on a normed space is the set of eigenvalues of
`A` that are isolated points of the spectrum and have a finite-dimensional eigenspace. The
**essential spectrum** is the rest of the spectrum. So a point of the spectrum is in the essential
spectrum when it is an accumulation point of the spectrum, an eigenvalue of infinite multiplicity,
or not an eigenvalue.

The multiplicity here is geometric, the dimension of `ker (z I - A)`. For a self-adjoint operator on
a Hilbert space the essential spectrum is the set of `z` for which `z I - A` is not Fredholm; see
`TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum`.

## Main definitions

* `LinearPMap.discreteSpectrum`: the isolated eigenvalues of finite multiplicity.
* `LinearPMap.essentialSpectrum`: the complement of the discrete spectrum in the spectrum.

## Main results

* `LinearPMap.mem_discreteSpectrum_iff_exists_ball`: isolation expressed by a ball.
* `LinearPMap.discreteSpectrum_union_essentialSpectrum` and
  `LinearPMap.disjoint_discreteSpectrum_essentialSpectrum`: the two parts partition the spectrum.
* `LinearPMap.essentialSpectrum_eq_spectrum_of_preperfect`: if the spectrum has no isolated
  points, the essential spectrum is the whole spectrum.
* `LinearPMap.isClosed_essentialSpectrum`: the essential spectrum is closed when the geometric
  series of every continuous endomorphism of `E` of norm less than one is summable, for instance
  when `E` is complete.
* `LinearPMap.finite_inter_spectrum_of_isCompact`: a compact set disjoint from the essential
  spectrum contains only finitely many points of the spectrum.
* `LinearPMap.ofReal_notMem_essentialSpectrum_of_lt_iInf`: over `ℂ`, a real number less than the
  infimum of the real points of the essential spectrum is not in the essential spectrum.
* `LinearPMap.discreteSpectrum_conj` and `LinearPMap.essentialSpectrum_conj`: invariance under
  conjugation by a continuous linear equivalence, in particular by a unitary.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, §6.4, p. 145.
-/

public section

open Filter Topology Set

namespace LinearPMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **discrete spectrum** of a partial linear map `A`: the eigenvalues of `A` that are isolated
points of the spectrum and whose eigenspace `ker (z I - A)` is finite-dimensional. -/
def discreteSpectrum (A : E →ₗ.[𝕜] E) : Set 𝕜 :=
  {z | z ∈ A.pointSpectrum ∧ ¬AccPt z (𝓟 A.spectrum) ∧
    FiniteDimensional 𝕜 (LinearMap.ker (A.smulSub z))}

/-- The **essential spectrum** of a partial linear map `A`: the points of the spectrum that are not
isolated eigenvalues of finite multiplicity. -/
def essentialSpectrum (A : E →ₗ.[𝕜] E) : Set 𝕜 :=
  A.spectrum \ A.discreteSpectrum

variable {A : E →ₗ.[𝕜] E} {z : 𝕜}

/-- Membership in the discrete spectrum: `z` is an eigenvalue, is not an accumulation point of the
spectrum, and has a finite-dimensional eigenspace. -/
theorem mem_discreteSpectrum_iff :
    z ∈ A.discreteSpectrum ↔ z ∈ A.pointSpectrum ∧ ¬AccPt z (𝓟 A.spectrum) ∧
      FiniteDimensional 𝕜 (LinearMap.ker (A.smulSub z)) :=
  Iff.rfl

/-- Membership in the essential spectrum: `z` is in the spectrum but not in the discrete
spectrum. -/
theorem mem_essentialSpectrum_iff :
    z ∈ A.essentialSpectrum ↔ z ∈ A.spectrum ∧ z ∉ A.discreteSpectrum :=
  Iff.rfl

/-- Membership in the discrete spectrum, with isolation expressed by a ball: some ball around `z`
meets the spectrum in `z` alone, and `ker (z I - A)` is nonzero and finite-dimensional. -/
theorem mem_discreteSpectrum_iff_exists_ball :
    z ∈ A.discreteSpectrum ↔ z ∈ A.spectrum ∧
      (∃ ε > 0, Metric.ball z ε ∩ A.spectrum = {z}) ∧
      LinearMap.ker (A.smulSub z) ≠ ⊥ ∧ FiniteDimensional 𝕜 (LinearMap.ker (A.smulSub z)) := by
  rw [mem_discreteSpectrum_iff, ← mem_pointSpectrum_iff_ker_smulSub_ne_bot, accPt_iff_nhds]
  push Not
  refine ⟨fun ⟨hp, ⟨U, hU, hUz⟩, hfin⟩ ↦ ?_, fun ⟨_, ⟨ε, hε, hball⟩, hp, hfin⟩ ↦
    ⟨hp, ⟨_, Metric.ball_mem_nhds z hε, fun y hy ↦ hball.subset hy⟩, hfin⟩⟩
  have hz := pointSpectrum_subset_spectrum hp
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨hz, ⟨ε, hε, Subset.antisymm (fun y hy ↦ hUz y ⟨hεU hy.1, hy.2⟩)
    (singleton_subset_iff.2 ⟨Metric.mem_ball_self hε, hz⟩)⟩, hp, hfin⟩

/-- The discrete spectrum consists of eigenvalues. -/
theorem discreteSpectrum_subset_pointSpectrum : A.discreteSpectrum ⊆ A.pointSpectrum :=
  fun _ h ↦ h.1

/-- The discrete spectrum lies in the spectrum. -/
theorem discreteSpectrum_subset_spectrum : A.discreteSpectrum ⊆ A.spectrum :=
  discreteSpectrum_subset_pointSpectrum.trans pointSpectrum_subset_spectrum

/-- The essential spectrum lies in the spectrum. -/
theorem essentialSpectrum_subset_spectrum : A.essentialSpectrum ⊆ A.spectrum :=
  sdiff_subset

/-- The discrete and essential spectra are disjoint. -/
theorem disjoint_discreteSpectrum_essentialSpectrum :
    Disjoint A.discreteSpectrum A.essentialSpectrum :=
  disjoint_sdiff_right

/-- The discrete and essential spectra together make up the spectrum. -/
theorem discreteSpectrum_union_essentialSpectrum :
    A.discreteSpectrum ∪ A.essentialSpectrum = A.spectrum :=
  union_sdiff_cancel discreteSpectrum_subset_spectrum

/-- An accumulation point of the spectrum that lies in the spectrum is in the essential
spectrum. -/
theorem mem_essentialSpectrum_of_accPt (hz : z ∈ A.spectrum) (h : AccPt z (𝓟 A.spectrum)) :
    z ∈ A.essentialSpectrum :=
  ⟨hz, fun hd ↦ hd.2.1 h⟩

/-- If the spectrum has no isolated points, the discrete spectrum is empty. -/
theorem discreteSpectrum_eq_empty_of_preperfect (h : Preperfect A.spectrum) :
    A.discreteSpectrum = ∅ :=
  eq_empty_of_forall_notMem fun z hz ↦ hz.2.1 (h z (discreteSpectrum_subset_spectrum hz))

/-- **A spectrum without isolated points is all essential**: if no point of the spectrum is
isolated in it, the essential spectrum is the whole spectrum. -/
theorem essentialSpectrum_eq_spectrum_of_preperfect (h : Preperfect A.spectrum) :
    A.essentialSpectrum = A.spectrum := by
  rw [essentialSpectrum, discreteSpectrum_eq_empty_of_preperfect h, sdiff_empty]

/-- **The essential spectrum is closed** when the geometric series of every continuous endomorphism
of `E` of norm less than one is summable, for instance when `E` is complete: the spectrum is then
closed, and the points removed from it are isolated in it. -/
theorem isClosed_essentialSpectrum [HasSummableGeomSeries (E →L[𝕜] E)] (A : E →ₗ.[𝕜] E) :
    _root_.IsClosed A.essentialSpectrum := by
  refine isClosed_iff_accPt.2 fun z hz ↦ ?_
  have hz' : AccPt z (𝓟 A.spectrum) := hz.mono (principal_mono.2 essentialSpectrum_subset_spectrum)
  exact mem_essentialSpectrum_of_accPt
    (isClosed_iff_accPt.1 A.isClosed_spectrum z hz') hz'

/-- **Finitely many spectral points away from the essential spectrum.** A compact set disjoint from
the essential spectrum contains only finitely many points of the spectrum. -/
theorem finite_inter_spectrum_of_isCompact {K : Set 𝕜} (hK : IsCompact K)
    (hKA : Disjoint K A.essentialSpectrum) : (K ∩ A.spectrum).Finite := by
  by_contra hinf
  obtain ⟨z, hzK, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK inter_subset_left
  by_cases hzA : z ∈ A.spectrum
  · exact disjoint_left.1 hKA hzK
      (mem_essentialSpectrum_of_accPt hzA (hz.mono (principal_mono.2 inter_subset_right)))
  · -- Eigenvalues `w` near `z` give eigenvalues `(z - w)⁻¹` of the bounded resolvent at `z`.
    have hzR : z ∈ A.continuousResolventSet := not_not.1 (mt (A.mem_spectrum_iff z).2 hzA)
    obtain ⟨w, ⟨hwz, hwK, hwA⟩, hne⟩ := accPt_iff_nhds.1 hz _
      (Metric.ball_mem_nhds z (inv_pos.2 (add_pos_of_nonneg_of_pos (norm_nonneg (A.resolvent z))
        one_pos)))
    have hw : w ∈ A.discreteSpectrum :=
      by_contra fun h ↦ disjoint_left.1 hKA hwK (mem_essentialSpectrum_iff.2 ⟨hwA, h⟩)
    obtain ⟨x, hx, hAx⟩ := mem_pointSpectrum_iff_exists.1 (discreteSpectrum_subset_pointSpectrum hw)
    have hle := (A.resolvent z).le_opNorm x
    rw [resolvent_apply_of_apply_eq_smul hzR x hAx, norm_smul, norm_inv] at hle
    have hlt : ‖A.resolvent z‖ + 1 < ‖z - w‖⁻¹ :=
      (lt_inv_comm₀ (norm_pos_iff.2 (sub_ne_zero.2 hne.symm)) (by positivity)).1
        (mem_ball_iff_norm'.1 hwz)
    linarith [le_of_mul_le_mul_right hle (norm_pos_iff.2 hx)]

/-- A real number less than the infimum of the essential spectrum is not in it, and neither is any
smaller one. -/
theorem ofReal_notMem_essentialSpectrum_of_lt_iInf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : E →ₗ.[ℂ] E} {c : ℝ}
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) {s : ℝ}
    (hs : s ≤ c) : (s : ℂ) ∉ A.essentialSpectrum := fun h ↦
  (hc.trans_le (iInf₂_le s h)).not_ge (EReal.coe_le_coe_iff.2 hs)

section Conj

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Conjugation by a continuous linear equivalence preserves the discrete spectrum. -/
@[simp]
theorem discreteSpectrum_conj (A : E →ₗ.[𝕜] E) (e : E ≃L[𝕜] F) :
    (A.conj (e : E ≃ₗ[𝕜] F)).discreteSpectrum = A.discreteSpectrum := by
  ext z
  have hker : LinearMap.ker ((A.conj (e : E ≃ₗ[𝕜] F)).smulSub z) ≃ₗ[𝕜]
      LinearMap.ker (A.smulSub z) :=
    ((A.conj (e : E ≃ₗ[𝕜] F)).kerSmulSubEquiv z).trans <|
      (LinearEquiv.ofEq _ _ (by rw [subScalar_conj, ker_conj])).trans <|
        ((e : E ≃ₗ[𝕜] F).submoduleMap _).symm.trans (A.kerSmulSubEquiv z).symm
  rw [mem_discreteSpectrum_iff, mem_discreteSpectrum_iff, pointSpectrum_conj, spectrum_conj]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ Module.Finite.equiv_iff hker

/-- **Invariance of the essential spectrum.** Conjugation by a continuous linear equivalence, in
particular by a unitary, preserves the essential spectrum. -/
@[simp]
theorem essentialSpectrum_conj (A : E →ₗ.[𝕜] E) (e : E ≃L[𝕜] F) :
    (A.conj (e : E ≃ₗ[𝕜] F)).essentialSpectrum = A.essentialSpectrum := by
  ext z
  rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, spectrum_conj, discreteSpectrum_conj]

end Conj

end LinearPMap
