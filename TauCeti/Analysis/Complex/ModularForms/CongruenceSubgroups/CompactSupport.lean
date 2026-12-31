/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Periodization
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.TestFunction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Compactly supported smooth functions on `Γ \ ℍ` are periodizations

Let `Γ ≤ SL(2, ℤ)`. A function `u` on the orbifold `Γ \ ℍ` is smooth when its lift to `ℍ` is
smooth; no further condition is needed at the elliptic points. This file proves that the smooth
functions with compact support on `Γ \ ℍ` are exactly the periodizations of the test functions on
`ℍ` (`Subgroup.exists_periodize_restrictTestFunction_eq_iff`). So the operators defined on
periodized test functions, such as `Subgroup.periodizedLaplacian Γ`, are defined on all compactly
supported smooth functions of the orbifold.

Given `u`, choose a compact set `K` of `ℍ` whose image contains the support of `u` and a smooth
cutoff `ρ ≥ 0` with compact support and `ρ = 1` on `K`. The periodization `P` of `ρ` is at least
`1` on the support of `u`, so `φ = ρ u / P` is smooth with compact support, and its periodization
is `P u / P = u`, as `u` and `P` are invariant.

## Main results

* `Subgroup.exists_periodize_restrictTestFunction_eq`: a smooth function with compact support on
  `Γ \ ℍ` is the periodization of a test function on `ℍ`.
* `Subgroup.exists_periodize_restrictTestFunction_eq_iff`: the characterization of periodized test
  functions.
-/

public section

noncomputable section

open MulAction Set Filter Topology TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped MatrixGroups Distributions

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-- For every compact subset `A` of `Γ \ ℍ` there is a nonnegative smooth function with compact
support on `ℍ` whose periodization vanishes nowhere on `A`. -/
private theorem exists_periodize_ne_zero {A : Set (orbitRel.Quotient Γ ℍ)} (hA : IsCompact A) :
    ∃ ρ : ℍ → ℝ, (∀ z, 0 ≤ ρ z) ∧ IsSmoothOnUpperHalfPlane (fun z ↦ (ρ z : ℂ)) ∧
      HasCompactSupport (fun z ↦ (ρ z : ℂ)) ∧
        ∀ x ∈ A, Γ.periodize (fun z ↦ (ρ z : ℂ)) x ≠ 0 := by
  have hopen : IsOpenMap (Quotient.mk (orbitRel Γ ℍ)) := isOpenMap_quotient_mk'_mul
  obtain ⟨K, hK, hAK⟩ := hopen.exists_isCompact_subset_image hA fun x _ ↦ Quotient.exists_rep x
  obtain ⟨ψ, hψ, hψr, hψ1, hψc, hψU⟩ :=
    (hK.image UpperHalfPlane.continuous_coe).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_upperHalfPlaneSet (by rintro _ ⟨z, -, rfl⟩; exact z.im_pos)
  have hψ0 (w : ℂ) : 0 ≤ ψ w := (hψr (mem_range_self w)).1
  have hc : HasCompactSupport fun z : ℍ ↦ ψ z := by
    refine .of_support_subset_isCompact
      (isOpenEmbedding_coe.isInducing.isCompact_preimage' hψc.isCompact fun w hw ↦
        ⟨⟨w, hψU hw⟩, rfl⟩) fun z hz ↦ subset_tsupport ψ hz
  refine ⟨fun z ↦ ψ z, fun z ↦ hψ0 z, (isSmoothOnUpperHalfPlane_iff _).mpr ?_,
    hc.comp_left Complex.ofReal_zero, fun x hx ↦ ?_⟩
  · refine (Complex.ofRealCLM.contDiff.comp hψ).contDiffOn.congr fun w hw ↦ ?_
    simp [ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
  · obtain ⟨z, hz, rfl⟩ := hAK hx
    rw [periodize_mk, ← Complex.ofReal_tsum, Complex.ofReal_ne_zero]
    have hs := summable_periodize_apply_smul (Γ := Γ) hc z
    refine (hs.tsum_pos (fun g ↦ hψ0 _) 1 ?_).ne'
    rw [one_smul, (hψ1 _ (mem_image_of_mem _ hz)).self_of_nhds]
    exact one_pos

variable {Γ}

/-- **Compactly supported smooth functions on `Γ \ ℍ` are periodizations.** A function `u` on
`Γ \ ℍ` with compact support whose lift to `ℍ` is smooth is the periodization of a test function `φ`
on `ℍ`. The value `φ z` can be taken to be a nonnegative multiple of the value of `u` at the orbit
of `z`; in particular `φ` is nonnegative if `u` is. -/
theorem exists_periodize_restrictTestFunction_eq {u : orbitRel.Quotient Γ ℍ → ℂ}
    (hu : IsSmoothOnUpperHalfPlane fun z ↦ u (Quotient.mk (orbitRel Γ ℍ) z))
    (huc : HasCompactSupport u) :
    ∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), Γ.periodize (restrictTestFunction φ) = u ∧
      ∀ z : ℍ, ∃ c : ℝ, 0 ≤ c ∧ φ z = c * u (Quotient.mk (orbitRel Γ ℍ) z) := by
  obtain ⟨ρ, hρ0, hρ, hρc, hP⟩ := Γ.exists_periodize_ne_zero huc.isCompact
  -- the invariant factor `u / P`
  set v : orbitRel.Quotient Γ ℍ → ℂ := fun x ↦ u x / Γ.periodize (fun z ↦ (ρ z : ℂ)) x
  have hv : IsSmoothOnUpperHalfPlane fun z ↦ v (Quotient.mk (orbitRel Γ ℍ) z) := by
    refine isSmoothOnUpperHalfPlane_of_contDiffAt fun z ↦ ?_
    by_cases hz : Quotient.mk (orbitRel Γ ℍ) z ∈ tsupport u
    · simp only [v, div_eq_mul_inv]
      exact (hu.contDiffAt ⊤ z).mul (((contDiffOn_periodize (Γ := Γ) hρc
        ((isSmoothOnUpperHalfPlane_iff _).mp hρ)).contDiffAt_coe_upperHalfPlane z).inv
          (by simpa only [Function.comp_apply, ofComplex_apply] using hP _ hz))
    · have h0 : ∀ᶠ w in 𝓝 z, v (Quotient.mk (orbitRel Γ ℍ) w) = (fun _ ↦ (0 : ℂ)) w := by
        filter_upwards [(continuous_quotient_mk' (s := orbitRel Γ ℍ)).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hz)] with w hw
        simp only [v]
        rw [show u (Quotient.mk (orbitRel Γ ℍ) w) = 0 from hw, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq (EventuallyEq.comp_ofComplex h0)
  obtain ⟨φ, hφ⟩ := exists_restrictTestFunction_eq
    (f := fun z ↦ ρ z * v (Quotient.mk (orbitRel Γ ℍ) z))
    ((isSmoothOnUpperHalfPlane_iff _).mpr
      (((isSmoothOnUpperHalfPlane_iff _).mp hρ).mul ((isSmoothOnUpperHalfPlane_iff _).mp hv)))
    hρc.mul_right
  refine ⟨φ, funext fun x ↦ ?_, fun z ↦ ⟨ρ z / ∑' g : Γ.map sl2zToPSL2R, ρ (g • z),
    div_nonneg (hρ0 z) (tsum_nonneg fun g ↦ hρ0 _), ?_⟩⟩
  swap
  · rw [← restrictTestFunction_apply, hφ]
    simp only [v, periodize_mk, ← Complex.ofReal_tsum]
    push_cast
    ring
  induction x using Quotient.inductionOn with | _ z =>
  simp only [hφ, periodize_mk, quotientMk_smul, tsum_mul_right]
  rw [← Γ.periodize_mk (fun z ↦ (ρ z : ℂ))]
  by_cases hz : Quotient.mk (orbitRel Γ ℍ) z ∈ tsupport u
  · exact mul_div_cancel₀ _ (hP _ hz)
  · simp [v, image_eq_zero_of_notMem_tsupport hz]

/-- **The periodized test functions are the compactly supported smooth functions on `Γ \ ℍ`.** -/
theorem exists_periodize_restrictTestFunction_eq_iff {u : orbitRel.Quotient Γ ℍ → ℂ} :
    (∃ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ), Γ.periodize (restrictTestFunction φ) = u) ↔
      IsSmoothOnUpperHalfPlane (fun z ↦ u (Quotient.mk (orbitRel Γ ℍ) z)) ∧
        HasCompactSupport u := by
  refine ⟨?_, fun h ↦
    (exists_periodize_restrictTestFunction_eq h.1 h.2).imp fun _ ↦ And.left⟩
  rintro ⟨φ, rfl⟩
  exact ⟨(isSmoothOnUpperHalfPlane_iff _).mpr
    (contDiffOn_periodize (restrictTestFunction φ).hasCompactSupport
      (contDiffOn_restrictTestFunction_comp_ofComplex φ)),
    Γ.hasCompactSupport_periodize (restrictTestFunction φ).hasCompactSupport⟩

end Subgroup
