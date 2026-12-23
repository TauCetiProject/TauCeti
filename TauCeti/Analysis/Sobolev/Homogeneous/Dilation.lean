/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousDilation
public import TauCeti.Analysis.Sobolev.Homogeneous.ChangeBump
public import TauCeti.Topology.Algebra.Module.Equiv.SMul
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The dilation law of the realised homogeneous Sobolev spaces

Let `\dot W^{s,p}` be the realised homogeneous Sobolev space
(`TauCeti.HomogeneousSobolevSpace F φ s p`) on a real inner product space `E` of dimension `n`,
where `s ∈ ℝ`, `1 ≤ p ≤ ∞` and `φ` is the bump function of the Littlewood–Paley blocks. For
`c > 0` the dilate `u (c ·)` has Riesz derivative `|D|^s (u (c ·)) = c^s (|D|^s u) (c ·)`, so

`‖u (c ·)‖_{\dot W^{s,p}} = c^{s - n/p} ‖u‖_{\dot W^{s,p}}`,

where `n/∞ = 0`. The exponent `s - n/p` is the scaling degree of the space.

The dilate of an element of the space built from `φ (c ·)` is an element of the space built from
`φ` (`TauCeti.HomogeneousSobolevSpace.dilationEquivOfBump`), for all `s` and `p`. To have the law
on one space, we change the bump function back to `φ`, by
`TauCeti.Analysis.Sobolev.Homogeneous.ChangeBump`. This is possible in two cases.

* **Low order, `p < ∞`.** If `s < n/p` then `\dot W^{s,p}` does not depend on the bump function, so
  every dilation acts on it (`TauCeti.HomogeneousSobolevSpace.dilationEquiv`).
* **Dyadic dilations.** `φ` and `φ (2^k ·)` have the same space `𝓢'_h`, so the dilations by powers
  of `2` act on `\dot W^{s,p}` for all `s ∈ ℝ` and `1 ≤ p ≤ ∞`
  (`TauCeti.HomogeneousSobolevSpace.dyadicDilationEquiv`).

## Main declarations

* `TauCeti.HomogeneousSobolevSpace.dilationEquivOfBump`,
  `TauCeti.HomogeneousSobolevSpace.dilationEquiv` and
  `TauCeti.HomogeneousSobolevSpace.dyadicDilationEquiv`: the dilations as continuous linear
  equivalences, with the dilation laws `norm_dilationEquivOfBump`, `norm_dilationEquiv` and
  `norm_dyadicDilationEquiv`. Their inverses are the dilations by `c⁻¹`
  (`dilationEquivOfBump_symm`, `dilationEquiv_symm`, `dyadicDilationEquiv_symm`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Section 3 (the
  spaces `\dot W^{σ,p}` on `ℝ⁴`).
-/

public section

noncomputable section

open Filter Topology MeasureTheory FourierTransform Distribution Module
open scoped ENNReal SchwartzMap

namespace TauCeti

open TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace HomogeneousSobolevSpace

variable {φ φ' : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Dilations -/

section Dilation

variable {e : E ≃L[ℝ] E} {c : ℝ}

/-- The dilate of an element of `\dot W^{s,p}` for `φ' = φ (c ·)`, as an element for `φ`. -/
private theorem exists_toDistr_eq_compCLMOfContinuousLinearEquiv (he : ∀ x, e x = c • x)
    (hc : 0 < c) (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (u : HomogeneousSobolevSpace F φ' s p) :
    ∃ v : HomogeneousSobolevSpace F φ s p,
      v.toDistr = compCLMOfContinuousLinearEquiv F e u.toDistr ∧
        v.rieszDeriv =ᵐ[volume] (fun x ↦ ((c ^ s : ℝ) : ℂ) • u.rieszDeriv (c • x)) ∧
          ‖v‖ = c ^ (s - finrank ℝ E / p.toReal) * ‖u‖ := by
  obtain ⟨g, hg, hae, hnorm⟩ :=
    exists_compCLMOfContinuousLinearEquiv_toTemperedDistribution_eq_and_norm_eq_of_eq_smul
      (volume : Measure E) he u.rieszDeriv
  refine ⟨⟨compCLMOfContinuousLinearEquiv F e u.toDistr,
    (compCLMOfContinuousLinearEquiv_mem_vanishingAtLowFrequencies_iff he hφ).2
      u.mem_vanishingAtLowFrequencies_toDistr, ((c ^ s : ℝ) : ℂ) • g, ?_, fun j ↦ ?_⟩,
    rfl, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_smul, ← hg]
    exact Submodule.smul_mem _ _
      ((compCLMOfContinuousLinearEquiv_mem_vanishingAtLowFrequencies_iff he hφ).2
        u.mem_vanishingAtLowFrequencies_rieszDeriv)
  · rw [Lp.toTemperedDistribution_smul, ← hg, map_smul,
      homogeneousLittlewoodPaleyBlock_compCLMOfContinuousLinearEquiv_of_eq_smul he hφ,
      u.homogeneousLittlewoodPaleyBlock_rieszDeriv,
      rieszDerivBlock_compCLMOfContinuousLinearEquiv_of_eq_smul he hc hφ]
  · filter_upwards [Lp.coeFn_smul ((c ^ s : ℝ) : ℂ) g, hae] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, Function.comp_apply, he]
  · rw [← norm_rieszDeriv, ← norm_rieszDeriv]
    calc ‖((c ^ s : ℝ) : ℂ) • g‖ = c ^ s * ‖g‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = c ^ s * c ^ (-(finrank ℝ E / p.toReal)) * ‖u.rieszDeriv‖ := by
          rw [hnorm, abs_of_pos hc, mul_assoc]
      _ = _ := by rw [← Real.rpow_add hc, sub_eq_add_neg]

/-- The dilation `u ↦ u (c ·)` as a linear map between the spaces of `φ (c ·)` and `φ`. -/
private def dilationₗ (he : ∀ x, e x = c • x) (hc : 0 < c) (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) :
    HomogeneousSobolevSpace F φ' s p →ₗ[ℂ] HomogeneousSobolevSpace F φ s p where
  toFun u := (exists_toDistr_eq_compCLMOfContinuousLinearEquiv he hc hφ u).choose
  map_add' u v := ext <|
    (exists_toDistr_eq_compCLMOfContinuousLinearEquiv he hc hφ (u + v)).choose_spec.1.trans <| by
      rw [toDistr_add, toDistr_add, map_add,
        (exists_toDistr_eq_compCLMOfContinuousLinearEquiv he hc hφ u).choose_spec.1,
        (exists_toDistr_eq_compCLMOfContinuousLinearEquiv he hc hφ v).choose_spec.1]
  map_smul' a u := ext <|
    (exists_toDistr_eq_compCLMOfContinuousLinearEquiv he hc hφ (a • u)).choose_spec.1.trans <| by
      rw [toDistr_smul, RingHom.id_apply, toDistr_smul, map_smul,
        (exists_toDistr_eq_compCLMOfContinuousLinearEquiv he hc hφ u).choose_spec.1]

private theorem dilationₗ_spec (he : ∀ x, e x = c • x) (hc : 0 < c)
    (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (u : HomogeneousSobolevSpace F φ' s p) :
    (dilationₗ he hc hφ u).toDistr = compCLMOfContinuousLinearEquiv F e u.toDistr ∧
      (dilationₗ he hc hφ u).rieszDeriv =ᵐ[volume]
        (fun x ↦ ((c ^ s : ℝ) : ℂ) • u.rieszDeriv (c • x)) ∧
      ‖dilationₗ he hc hφ u‖ = c ^ (s - finrank ℝ E / p.toReal) * ‖u‖ :=
  (exists_toDistr_eq_compCLMOfContinuousLinearEquiv he hc hφ u).choose_spec

variable (F s p) in
/-- **Dilations between the spaces of two bump functions.** Let `e` be the dilation `x ↦ c x`,
`0 < c`, and `φ' = φ (c ·)`. Then `u ↦ u (c ·)` is a continuous linear equivalence from
`\dot W^{s,p}` for `φ'` to `\dot W^{s,p}` for `φ`, for all `s ∈ ℝ` and `1 ≤ p ≤ ∞`. -/
def dilationEquivOfBump (he : ∀ x, e x = c • x) (hc : 0 < c) (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) :
    HomogeneousSobolevSpace F φ' s p ≃L[ℂ] HomogeneousSobolevSpace F φ s p :=
  have he' : ∀ x, e.symm x = c⁻¹ • x := e.symm_apply_of_eq_smul he
  have hφ' : ∀ ξ, φ ξ = φ' (c⁻¹ • ξ) := fun ξ ↦ by rw [hφ, smul_inv_smul₀ hc.ne']
  (LinearEquiv.ofLinearMap (dilationₗ he hc hφ) (dilationₗ he' (inv_pos.2 hc) hφ')
    (LinearMap.ext fun u ↦ ext <| by simp [(dilationₗ_spec _ _ _ _).1])
    (LinearMap.ext fun u ↦ ext <| by
      simp [(dilationₗ_spec _ _ _ _).1])).toContinuousLinearEquivOfBounds _ _
    (fun u ↦ (dilationₗ_spec he hc hφ u).2.2.le)
    fun u ↦ (dilationₗ_spec he' (inv_pos.2 hc) hφ' u).2.2.le

/-- The distribution of the dilate is the pullback `u (c ·)`. -/
@[simp]
theorem toDistr_dilationEquivOfBump (he : ∀ x, e x = c • x) (hc : 0 < c)
    (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (u : HomogeneousSobolevSpace F φ' s p) :
    (dilationEquivOfBump F s p he hc hφ u).toDistr =
      compCLMOfContinuousLinearEquiv F e u.toDistr :=
  (dilationₗ_spec he hc hφ u).1

/-- The Riesz derivative of the dilate, `|D|^s (u (c ·)) = c^s (|D|^s u) (c ·)`. -/
theorem rieszDeriv_dilationEquivOfBump_ae_eq (he : ∀ x, e x = c • x) (hc : 0 < c)
    (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (u : HomogeneousSobolevSpace F φ' s p) :
    (dilationEquivOfBump F s p he hc hφ u).rieszDeriv =ᵐ[volume]
      fun x ↦ ((c ^ s : ℝ) : ℂ) • u.rieszDeriv (c • x) :=
  (dilationₗ_spec he hc hφ u).2.1

/-- **The dilation law, for two bump functions.** For all `s ∈ ℝ` and `1 ≤ p ≤ ∞`,
`‖u (c ·)‖ = c^{s - n/p} ‖u‖`, where the left norm is that of `\dot W^{s,p}` for `φ`, the right one
that for `φ (c ·)`, `n` is the dimension of `E` and `n/∞ = 0`. -/
theorem norm_dilationEquivOfBump (he : ∀ x, e x = c • x) (hc : 0 < c)
    (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) (u : HomogeneousSobolevSpace F φ' s p) :
    ‖dilationEquivOfBump F s p he hc hφ u‖ = c ^ (s - finrank ℝ E / p.toReal) * ‖u‖ :=
  (dilationₗ_spec he hc hφ u).2.2

/-- The inverse of the dilation by `c` is the dilation by `c⁻¹`, with the two bump functions
exchanged. -/
@[simp]
theorem dilationEquivOfBump_symm (he : ∀ x, e x = c • x) (hc : 0 < c)
    (hφ : ∀ ξ, φ' ξ = φ (c • ξ)) :
    (dilationEquivOfBump F s p he hc hφ).symm =
      dilationEquivOfBump F s p (e.symm_apply_of_eq_smul he) (inv_pos.2 hc)
        (fun ξ ↦ by rw [hφ, smul_inv_smul₀ hc.ne']) :=
  ContinuousLinearEquiv.ext <| funext fun _ ↦
    (ContinuousLinearEquiv.symm_apply_eq _).2 (ext (by simp))

variable (F φ) in
/-- **Dilations of `\dot W^{s,p}`, for `p < ∞` and `s < n/p`.** If `e` is the dilation `x ↦ c x`,
`0 < c`, then `u ↦ u (c ·)` is a continuous linear automorphism of `\dot W^{s,p}`. -/
def dilationEquiv (he : ∀ x, e x = c • x) (hc : 0 < c) (hp : p ≠ ∞)
    (hs : s < finrank ℝ E * p.toReal⁻¹) :
    HomogeneousSobolevSpace F φ s p ≃L[ℂ] HomogeneousSobolevSpace F φ s p :=
  (bumpEquiv F φ (φ.dilate (inv_pos.2 hc)) hp hs).toContinuousLinearEquiv.trans
    (dilationEquivOfBump F s p he hc (φ.dilate_inv_apply hc))

/-- The distribution of the dilate is the pullback `u (c ·)`. -/
@[simp]
theorem toDistr_dilationEquiv (he : ∀ x, e x = c • x) (hc : 0 < c) (hp : p ≠ ∞)
    (hs : s < finrank ℝ E * p.toReal⁻¹) (u : HomogeneousSobolevSpace F φ s p) :
    (dilationEquiv F φ he hc hp hs u).toDistr = compCLMOfContinuousLinearEquiv F e u.toDistr := by
  simp [dilationEquiv]

/-- The Riesz derivative of the dilate, `|D|^s (u (c ·)) = c^s (|D|^s u) (c ·)`. -/
theorem rieszDeriv_dilationEquiv_ae_eq (he : ∀ x, e x = c • x) (hc : 0 < c)
    (hp : p ≠ ∞) (hs : s < finrank ℝ E * p.toReal⁻¹) (u : HomogeneousSobolevSpace F φ s p) :
    (dilationEquiv F φ he hc hp hs u).rieszDeriv =ᵐ[volume]
      fun x ↦ ((c ^ s : ℝ) : ℂ) • u.rieszDeriv (c • x) := by
  simpa [dilationEquiv] using
    rieszDeriv_dilationEquivOfBump_ae_eq he hc (φ.dilate_inv_apply hc) (bumpEquiv F φ _ hp hs u)

/-- **The dilation law of `\dot W^{s,p}`.** For `p < ∞` and `s < n/p`, where `n` is the dimension
of `E`, and every `c > 0`, `‖u (c ·)‖_{\dot W^{s,p}} = c^{s - n/p} ‖u‖_{\dot W^{s,p}}`. -/
theorem norm_dilationEquiv (he : ∀ x, e x = c • x) (hc : 0 < c) (hp : p ≠ ∞)
    (hs : s < finrank ℝ E * p.toReal⁻¹) (u : HomogeneousSobolevSpace F φ s p) :
    ‖dilationEquiv F φ he hc hp hs u‖ = c ^ (s - finrank ℝ E / p.toReal) * ‖u‖ := by
  simp [dilationEquiv, norm_dilationEquivOfBump]

/-- The inverse of the dilation by `c` is the dilation by `c⁻¹`. -/
@[simp]
theorem dilationEquiv_symm (he : ∀ x, e x = c • x) (hc : 0 < c) (hp : p ≠ ∞)
    (hs : s < finrank ℝ E * p.toReal⁻¹) :
    (dilationEquiv F φ he hc hp hs).symm =
      dilationEquiv F φ (e.symm_apply_of_eq_smul he) (inv_pos.2 hc) hp hs :=
  ContinuousLinearEquiv.ext <| funext fun _ ↦
    (ContinuousLinearEquiv.symm_apply_eq _).2 (ext (by simp))

variable (F φ s p) in
/-- **Dyadic dilations of `\dot W^{s,p}`.** If `e` is the dilation `x ↦ 2^k x`, `k ∈ ℤ`, then
`u ↦ u (2^k ·)` is a continuous linear automorphism of `\dot W^{s,p}`, for all `s ∈ ℝ` and
`1 ≤ p ≤ ∞`. -/
def dyadicDilationEquiv {k : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ k • x) :
    HomogeneousSobolevSpace F φ s p ≃L[ℂ] HomogeneousSobolevSpace F φ s p :=
  (bumpEquivOfEq F s p (vanishingAtLowFrequencies_eq_of_two_zpow_smul (F := F)
    (φ.dilate_inv_apply (zpow_pos two_pos k))).symm).toContinuousLinearEquiv.trans
    (dilationEquivOfBump F s p he (zpow_pos two_pos k) (φ.dilate_inv_apply (zpow_pos two_pos k)))

/-- The distribution of the dilate is the pullback `u (2^k ·)`. -/
@[simp]
theorem toDistr_dyadicDilationEquiv {k : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ k • x)
    (u : HomogeneousSobolevSpace F φ s p) : (dyadicDilationEquiv F φ s p he u).toDistr =
      compCLMOfContinuousLinearEquiv F e u.toDistr := by
  simp [dyadicDilationEquiv]

/-- The Riesz derivative of the dilate, `|D|^s (u (2^k ·)) = (2^k)^s (|D|^s u) (2^k ·)`. -/
theorem rieszDeriv_dyadicDilationEquiv_ae_eq {k : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ k • x)
    (u : HomogeneousSobolevSpace F φ s p) :
    (dyadicDilationEquiv F φ s p he u).rieszDeriv =ᵐ[volume]
      fun x ↦ ((((2 : ℝ) ^ k) ^ s : ℝ) : ℂ) • u.rieszDeriv ((2 : ℝ) ^ k • x) := by
  have hφ := φ.dilate_inv_apply (zpow_pos (two_pos (α := ℝ)) k)
  simpa [dyadicDilationEquiv] using rieszDeriv_dilationEquivOfBump_ae_eq he (zpow_pos two_pos k) hφ
    (bumpEquivOfEq F s p (vanishingAtLowFrequencies_eq_of_two_zpow_smul (F := F) hφ).symm u)

/-- **The dyadic dilation law of `\dot W^{s,p}`.** For all `s ∈ ℝ`, `1 ≤ p ≤ ∞` and `k ∈ ℤ`,
`‖u (2^k ·)‖_{\dot W^{s,p}} = (2^k)^{s - n/p} ‖u‖_{\dot W^{s,p}}`, where `n` is the dimension of `E`
and `n/∞ = 0`. -/
theorem norm_dyadicDilationEquiv {k : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ k • x)
    (u : HomogeneousSobolevSpace F φ s p) :
    ‖dyadicDilationEquiv F φ s p he u‖ =
      ((2 : ℝ) ^ k) ^ (s - finrank ℝ E / p.toReal) * ‖u‖ := by
  simp [dyadicDilationEquiv, norm_dilationEquivOfBump]

/-- The inverse of the dilation by `2^k` is the dilation by `2^{-k}`. -/
@[simp]
theorem dyadicDilationEquiv_symm {k : ℤ} (he : ∀ x, e x = (2 : ℝ) ^ k • x) :
    (dyadicDilationEquiv F φ s p he).symm =
      dyadicDilationEquiv F φ s p (e := e.symm) (k := -k)
        (fun x ↦ by rw [zpow_neg, e.symm_apply_of_eq_smul he]) :=
  ContinuousLinearEquiv.ext <| funext fun _ ↦
    (ContinuousLinearEquiv.symm_apply_eq _).2 (ext (by simp))

end Dilation

end HomogeneousSobolevSpace

end TauCeti
