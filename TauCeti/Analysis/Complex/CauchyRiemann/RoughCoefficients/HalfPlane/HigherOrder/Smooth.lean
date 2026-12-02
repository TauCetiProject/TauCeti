/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HalfPlane.HigherOrder.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Sobolev.Local.HalfPlane
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc.Higher

/-!
# Smooth representatives of weak Cauchy–Riemann solutions up to the real axis

For smooth coefficients and a constant real boundary subspace, the boundary Sobolev
regularity theorem first gives two derivatives at the input exponent `q > 1`. Local
Sobolev embedding then gives local boundedness. The same weak equation can therefore be
bootstrapped at an exponent greater than two. Its smooth representative solves the original
classical equation and takes values in the fixed space of the boundary involution on the
real axis.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.4, Proposition B.4.9 and its smoothness consequence.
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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {Λ : Submodule ℝ V} {R : V ≃ₗᵢ[ℝ] V}
  {J S : ℂ → V →L[ℝ] V} {u η : ℂ → V}

/-- **All-order boundary Sobolev regularity for smooth data.** A weak solution at a finite
exponent `q > 1` of a real Cauchy–Riemann equation with a smooth coefficient `J`, a zeroth-order
term and right-hand side smooth up to the real axis, and a constant real boundary condition lies
in `W^{k+1,q}` locally up to the real axis for every `k`. -/
theorem IsWeakCRSolutionHalf.memWkpLoc_of_contDiffOn {q : ℝ≥0} (hq : 1 < q)
    (hu : IsWeakCRSolutionHalf q Ω Λ J (fderiv ℝ J) S u η)
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hS : ContDiffOn ℝ ∞ S ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hη : ContDiffOn ℝ ∞ η ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s v) = -J s (R v))
    (hJ2 : ∀ z ∈ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1) (k : ℕ) :
    MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u := by
  obtain ⟨p, hp, hqp, hrecip⟩ := exists_boundaryCoefficientExponent q hq
  have hJW :
      HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) J (fderiv ℝ J) :=
    (hJ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).hasWeakFDerivOn_fderiv.mono
      (interior_subset.trans inter_subset_left)
  have hJC : ContinuousOn J ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := hJ.continuousOn.mono inter_subset_left
  have hJD : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (fderiv ℝ J) :=
    ((hJ.fderiv_of_isOpen Ω.isOpen (by simp : (0 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousOn.mono
      inter_subset_left).memLpLoc
  have hJ2ae : ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J z * J z = -1 := by
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter
      (measurableSet_le measurable_const measurable_im))] with z hz
    exact hJ2 z hz
  have hJk : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k J :=
    ((hJ.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono inter_subset_left)
      |>.memWkpLoc_inter_setOf_im_nonneg Ω.isOpen
  have hSk : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k S :=
    (hS.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))).memWkpLoc_inter_setOf_im_nonneg Ω.isOpen
  have hηk : MemWkpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k η :=
    (hη.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))).memWkpLoc_inter_setOf_im_nonneg Ω.isOpen
  exact hu.memWkpLoc_succ_of_hasWeakFDerivOn hR hΩ hΛ hJW hJC hJR hJD hp hJ2ae hrecip
    hqp hJk hSk hηk

/-- **Smooth boundary regularity** (McDuff–Salamon, Appendix B.4, smooth case of
Proposition B.4.9). A weak solution at any finite exponent `q > 1` of a real Cauchy–Riemann
equation with smooth coefficients and smooth right-hand side has a smooth representative up to
the real axis. It solves the given classical equation on the open upper patch and takes values
in the fixed space of the boundary involution along the real axis. -/
theorem IsWeakCRSolutionHalf.exists_contDiffOn_ae_eq_of_contDiffOn {q : ℝ≥0} (hq : 1 < q)
    (hu : IsWeakCRSolutionHalf q Ω Λ J (fderiv ℝ J) S u η)
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (hΛ : ∀ v, R v = v → v ∈ Λ)
    (hJ : ContDiffOn ℝ ∞ J Ω) (hS : ContDiffOn ℝ ∞ S Ω)
    (hη : ContDiffOn ℝ ∞ η ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hJR : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s v) = -J s (R v))
    (hJ2 : ∀ z ∈ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), J z * J z = -1) :
    ∃ g : ℂ → V, ContDiffOn ℝ ∞ g ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∧
      (u =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] g) ∧
      (∀ z ∈ Ω.upperHalf, fderiv ℝ g z 1 + J z (fderiv ℝ g z I) + S z (g z) = η z) ∧
      ∀ s : ℝ, (s : ℂ) ∈ Ω → R (g s) = g s ∧ g s ∈ Λ := by
  have hq1 : (1 : ℝ≥0∞) < q := by exact_mod_cast hq
  have h2 : (2 : ℝ≥0∞) < (2 : ℝ≥0∞) * q := by
    simpa only [mul_one] using (ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) hq1
  have horder :=
    hu.memWkpLoc_of_contDiffOn hq hR hΩ hΛ hJ (hS.mono inter_subset_left) hη hJR hJ2 1
  have hb := horder.memLpLoc_top_of_two_lt_mul_inter_setOf_im_nonneg hq1.le (by simpa using h2)
  have hweak : IsWeakCRSolutionHalf (3 : ℝ≥0) Ω Λ J (fderiv ℝ J) S u η :=
    isWeakCRSolutionHalf_iff.2 ⟨hb.mono_exponent le_top, (isWeakCRSolutionHalf_iff.1 hu).2⟩
  have h3 (k : ℕ) : MemWkpLoc (3 : ℝ≥0∞) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u := by
    exact_mod_cast hweak.memWkpLoc_of_contDiffOn (by norm_num) hR hΩ hΛ hJ
      (hS.mono inter_subset_left) hη hJR hJ2 k
  obtain ⟨U, hHU, hUΩ, g, hg, heq⟩ :=
    (h3 1).exists_contDiffOn_ae_eq_inter_setOf_im_nonneg (by norm_num)
  have hgc : ContinuousOn g ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := hg.continuousOn.mono hHU
  have hgs : ContDiffOn ℝ ∞ g ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := contDiffOn_infty.2 fun k ↦
    ((h3 k).congr_ae heq).contDiffOn_of_continuousOn_inter_setOf_im_nonneg (by norm_num) hgc
  have hgweak := (isWeakCRSolutionHalf_congr_ae EventuallyEq.rfl EventuallyEq.rfl
    EventuallyEq.rfl heq EventuallyEq.rfl).1 hu
  have hgweakU : IsWeakCRSolutionHalf q U Λ J (fderiv ℝ J) S g η :=
    hgweak.mono fun z hz ↦ ⟨hUΩ hz.1, hz.2⟩
  have hJ₁ : ContDiffOn ℝ 1 J U :=
    (hJ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono hUΩ
  have hcl := (isWeakCRSolutionHalf_iff_of_contDiffOn hJ₁
    (hS.continuousOn.mono hUΩ) hg
    (hη.continuousOn.mono fun _ hz ↦
      ⟨hUΩ (Opens.mem_upperHalf.1 hz).1, (Opens.mem_upperHalf.1 hz).2.le⟩)).1 hgweakU
  refine ⟨g, hgs, heq, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzΩ, him⟩ := Opens.mem_upperHalf.1 hz
    exact hcl.1 z (Opens.mem_upperHalf.2 ⟨hHU ⟨hzΩ, him.le⟩, him⟩)
  · intro s hs
    have hsH : (s : ℂ) ∈ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := ⟨hs, by simp⟩
    have hJs : Function.LeftInverse (fun v ↦ -J s v) (J s) := by
      intro v
      simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self, neg_neg] using
        congrArg Neg.neg (DFunLike.congr_fun (hJ2 s hsH) v)
    have hf : R (g s) = g s :=
      LinearIsometryEquiv.apply_eq_self_of_forall_inner_eq_zero_of_anticomm hR hJs.injective
        (hJR s hs)
        (fun w hw ↦ hcl.2 s (hHU hsH) w (hΛ w hw))
    exact ⟨hf, hΛ (g s) hf⟩

end TauCeti
