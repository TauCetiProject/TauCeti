/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.HigherOrder.Basic
import TauCeti.Analysis.Sobolev.Local.HalfPlane
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding

/-!
# Smooth representatives of weak Cauchy–Riemann solutions up to the real axis

For smooth coefficients and a constant real boundary subspace, the boundary Sobolev
regularity theorem first gives two derivatives at the input exponent `q > 1`. Local
Sobolev embedding then gives local boundedness. The same weak equation can therefore be
bootstrapped at an exponent greater than two. Its smooth representative solves the original
classical equation and takes values in the fixed space of the boundary involution on the
real axis.
-/

public section

open MeasureTheory TopologicalSpace Complex Set Filter
open scoped InnerProductSpace ComplexConjugate NNReal ENNReal ContDiff

namespace TauCeti

private theorem exists_boundaryCoefficientExponent (q : ℝ≥0) (hq : 1 < q) :
    ∃ p : ℝ≥0, 2 < p ∧ q ≤ p ∧ (p : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1 := by
  have hqi : (q : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by exact_mod_cast hq)
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt (tsub_pos_of_lt hqi))
  let p : ℝ≥0 := max 3 (max q n)
  have hpn : (n : ℝ≥0∞) ≤ p := by
    exact_mod_cast (le_max_right q (n : ℝ≥0)).trans (le_max_right 3 (max q n))
  refine ⟨p, (by norm_num : (2 : ℝ≥0) < 3).trans_le (le_max_left ..),
    (le_max_left q (n : ℝ≥0)).trans (le_max_right ..), ?_⟩
  have hp : (p : ℝ≥0∞)⁻¹ < 1 - (q : ℝ≥0∞)⁻¹ := (ENNReal.inv_le_inv.2 hpn).trans_lt hn
  calc
    _ < (1 - (q : ℝ≥0∞)⁻¹) + (q : ℝ≥0∞)⁻¹ := ENNReal.add_lt_add_right hqi.ne_top hp
    _ = 1 := tsub_add_cancel_of_le hqi.le

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem isFixed_of_forall_inner_eq_zero {R : V ≃ₗᵢ[ℝ] V} (hR : Function.Involutive R)
    {A : V →L[ℝ] V} (hA : A * A = -1) (hRA : ∀ v, R (A v) = -A (R v)) {v : V}
    (horth : ∀ w, R w = w → ⟪w, A v⟫_ℝ = 0) : R v = v := by
  let w := A v + R (A v)
  have hw : R w = w := by simp [w, hR (A v), add_comm]
  have hleft : ⟪w, A v⟫_ℝ = 0 := horth w hw
  have hright : ⟪w, R (A v)⟫_ℝ = 0 := by
    simpa only [hw] using (R.inner_map_map w (A v)).trans hleft
  have hww : ⟪w, w⟫_ℝ = 0 := by
    calc
      _ = ⟪w, A v⟫_ℝ + ⟪w, R (A v)⟫_ℝ := inner_add_right _ _ _
      _ = _ := by rw [hleft, hright, add_zero]
  have hw0 : A v + R (A v) = 0 := inner_self_eq_zero.mp hww
  rw [hRA, ← sub_eq_add_neg] at hw0
  have hAA (x : V) : A (A x) = -x := by
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using
      DFunLike.congr_fun hA x
  have hh := congrArg (fun x ↦ A x) (sub_eq_zero.mp hw0)
  rw [hAA, hAA, neg_inj] at hh
  exact hh.symm

end InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {Λ : Submodule ℝ V} {R : V ≃ₗᵢ[ℝ] V}
  {J S : ℂ → V →L[ℝ] V} {u : ℂ → V}

local notation "H[" Ω "]" => Set.inter (Ω : Set ℂ) (Set.ofPred fun z : ℂ ↦ 0 ≤ z.im)

omit [CompleteSpace V] in
private theorem halfPlane_memLpLoc_top_of_order_two {q : ℝ≥0} (hq : 1 < q)
    (hu : MemWkpLoc q H[Ω] 2 u) : MemLpLoc ⊤ H[Ω] u := by
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq.le
  have h2 : (2 : ℝ≥0∞) < (2 : ℝ≥0∞) * q := by
    have h' : (1 : ℝ≥0∞) < q := by exact_mod_cast hq
    simpa only [mul_one] using (ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) h'
  have hr := hu.planarReflection_higherReflectionCoeff_reflectionCore hq1
  have hb : MemLpLoc ⊤ Ω.reflectionCore (planarReflection (higherReflectionCoeff 2) u) :=
    hr.memLpLoc_top_of_two_lt_mul hq1 (by simpa using h2)
  exact (hb.mono_set Ω.inter_setOf_im_nonneg_subset_reflectionCore).congr fun z hz ↦
    (planarReflection_of_nonneg _ _ hz.2).symm

private theorem halfPlane_memWkpLoc_succ_of_smooth {q : ℝ≥0} (hq : 1 < q)
    (hu : IsWeakCRSolutionHalf q Ω Λ J (fderiv ℝ J) S u 0)
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hS : ContDiffOn ℝ ∞ S Ω)
    (hJR : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s v) = -J s (R v))
    (hJ2 : ∀ z ∈ H[Ω], J z * J z = -1) (k : ℕ) :
    MemWkpLoc q H[Ω] (k + 1) u := by
  obtain ⟨p, hp, hqp, hrecip⟩ := exists_boundaryCoefficientExponent q hq
  have hJW : HasWeakFDerivOn volume (Opens.interior H[Ω]) J (fderiv ℝ J) :=
    (hJ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).hasWeakFDerivOn_fderiv.mono
      (interior_subset.trans inter_subset_left)
  have hJC : ContinuousOn J H[Ω] := hJ.continuousOn.mono inter_subset_left
  have hJD : MemLpLoc p H[Ω] (fderiv ℝ J) :=
    ((hJ.fderiv_of_isOpen Ω.isOpen (by simp : (0 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousOn.mono
      inter_subset_left).memLpLoc
  have hJ2ae : ∀ᵐ z ∂volume.restrict H[Ω], J z * J z = -1 := by
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter
      (measurableSet_le measurable_const measurable_im))] with z hz
    exact hJ2 z hz
  have hJk : MemWkpLoc p H[Ω] k J :=
    ((hJ.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono inter_subset_left)
      |>.memWkpLoc_inter_setOf_im_nonneg Ω.isOpen
  have hSk : MemWkpLoc p H[Ω] k S :=
    ((hS.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono inter_subset_left)
      |>.memWkpLoc_inter_setOf_im_nonneg Ω.isOpen
  have hz : MemWkpLoc q H[Ω] k (0 : ℂ → V) :=
    (contDiffOn_const : ContDiffOn ℝ k (0 : ℂ → V) H[Ω]).memWkpLoc_inter_setOf_im_nonneg Ω.isOpen
  exact hu.memWkpLoc_succ_of_hasWeakFDerivOn hR hΩ hΛ hJW hJC hJR hJD hp hJ2ae hrecip hqp hJk hSk hz

/-- A weak solution at any finite exponent `q > 1` of a smooth homogeneous real Cauchy–Riemann
equation has a smooth representative up to the real axis. It solves the classical equation on
the open upper half-plane patch and takes values in the fixed space of the boundary
involution along the real axis. -/
theorem IsWeakCRSolutionHalf.exists_contDiffOn_ae_eq_of_smooth {q : ℝ≥0} (hq : 1 < q)
    (hu : IsWeakCRSolutionHalf q Ω Λ J (fderiv ℝ J) S u 0)
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hS : ContDiffOn ℝ ∞ S Ω)
    (hJR : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s v) = -J s (R v))
    (hJ2 : ∀ z ∈ H[Ω], J z * J z = -1) :
    ∃ g : ℂ → V, ContDiffOn ℝ ∞ g H[Ω] ∧
      (u =ᵐ[volume.restrict H[Ω]] g) ∧
      (∀ z ∈ Ω.upperHalf, fderiv ℝ g z 1 + J z (fderiv ℝ g z I) + S z (g z) = 0) ∧
      ∀ s : ℝ, (s : ℂ) ∈ Ω → R (g s) = g s ∧ g s ∈ Λ := by
  have hb := halfPlane_memLpLoc_top_of_order_two hq
    (halfPlane_memWkpLoc_succ_of_smooth hq hu hR hΩ hΛ hJ hS hJR hJ2 1)
  have hweak : IsWeakCRSolutionHalf (3 : ℝ≥0) Ω Λ J (fderiv ℝ J) S u 0 :=
    isWeakCRSolutionHalf_iff.2 ⟨hb.mono_exponent le_top, (isWeakCRSolutionHalf_iff.1 hu).2⟩
  have h3 (k : ℕ) : MemWkpLoc (3 : ℝ≥0∞) H[Ω] (k + 1) u := by
    exact_mod_cast halfPlane_memWkpLoc_succ_of_smooth (by norm_num) hweak hR hΩ hΛ hJ hS hJR hJ2 k
  obtain ⟨U, hHU, hUΩ, g, hg, heq⟩ :=
    (h3 1).exists_contDiffOn_ae_eq_inter_setOf_im_nonneg (by norm_num)
  have hgc : ContinuousOn g H[Ω] := hg.continuousOn.mono hHU
  have hgs : ContDiffOn ℝ ∞ g H[Ω] := contDiffOn_infty.2 fun k ↦
    ((h3 k).congr_ae heq).contDiffOn_of_continuousOn_inter_setOf_im_nonneg (by norm_num) hgc
  have hgweak := (isWeakCRSolutionHalf_congr_ae EventuallyEq.rfl EventuallyEq.rfl
    EventuallyEq.rfl heq EventuallyEq.rfl).1 hu
  have hgweakU : IsWeakCRSolutionHalf q U Λ J (fderiv ℝ J) S g 0 :=
    hgweak.mono fun z hz ↦ ⟨hUΩ hz.1, hz.2⟩
  have hJ₁ : ContDiffOn ℝ 1 J U :=
    (hJ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono hUΩ
  have hcl := (isWeakCRSolutionHalf_iff_of_contDiffOn hJ₁
    (hS.continuousOn.mono hUΩ) hg continuousOn_const).1 hgweakU
  refine ⟨g, hgs, heq, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzΩ, him⟩ := Opens.mem_upperHalf.1 hz
    exact hcl.1 z (Opens.mem_upperHalf.2 ⟨hHU ⟨hzΩ, him.le⟩, him⟩)
  · intro s hs
    have hsH : (s : ℂ) ∈ H[Ω] := by
      refine ⟨hs, ?_⟩
      change 0 ≤ (s : ℂ).im
      simp
    have hf : R (g s) = g s :=
      isFixed_of_forall_inner_eq_zero hR (hJ2 s hsH) (hJR s hs)
        (fun w hw ↦ hcl.2 s (hHU hsH) w (hΛ w hw))
    exact ⟨hf, hΛ (g s) hf⟩

end TauCeti
