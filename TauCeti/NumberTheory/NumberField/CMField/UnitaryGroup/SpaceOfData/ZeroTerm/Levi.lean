/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Parabolic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Integrable
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.AdelicChar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Levi.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Levi.Phase
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Prod
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# The Levi formula for the zero term and the slices

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `θ` a
bounded form on `𝒮(V)` invariant under the rational vectors of `V`, `θ₀` a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, and `μ` a right-invariant
probability measure on `𝔸^p / E^p`, with `E` containing primitive fourth and seventh roots of
unity. The adelic Levi element `m(a, g₀)` transforms the zero term by the inverse of the adelic
character `χ_𝔸 = υ |·|^{−1/2}` of the Weil data at `det a`:
`ev_D(ω(m(a, g₀)) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, and on the slices
`(ω(m(a, g₀)) f)[x] = χ_𝔸(det a)⁻¹ · ω₀(g₀)(f[a* x])`. With the unipotent invariance, a parabolic
element `n(c, b) m(a, g₀)` transforms the zero term in the same way.

## Main results

* `TauCeti.IsotropicSplitting.exists_pos_integral_innerSL_slice`: for `θ ≠ 0` the form of the
  slices is `C ⟨·, ·⟩` with `C > 0`.
* `TauCeti.IsotropicSplitting.norm_sq_eq_ideleNorm_of_zeroTerm_dataWeilRep_adelicLevi`: the scalar
  `c` of a Levi element has `|c|² = |det a|`.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_adelicLevi`: the Levi formula for the zero
  term.
* `TauCeti.IsotropicSplitting.slice_dataWeilRep_adelicLevi`: the Levi formula for the slices.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_adelicUnipotent_mul_adelicLevi`: the formula
  for the parabolic elements `n(c, b) m(a, g₀)`.

## References

Ported from `New.Space.Splitting.zeroTerm_omega_levi`, `New.Space.Splitting.slice_omega_levi`,
`New.Space.Splitting.zeroTerm_omega` and the private
`New.Space.Splitting.exists_norm_sq_and_phase_of_zeroTerm_omega_levi` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The scalar of the Levi element is read off
from the form of the slices of an adapted translate of the vacuum and of its image: its modulus
from the change of variables `x ↦ a* x`, its phase from the vacuum coefficient of the conjugated
Levi element.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate ComplexOrder

namespace TauCeti

open ReproducingModel WeilData GlobalNumberFields

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)

variable (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

/-- The adelic Levi element `m(a, g₀)` moves `x⁻¹ l (a* ξ)` to `x⁻¹ l ξ`. -/
theorem adelicLevi_smul_lVec_adelicMulVec_conjTranspose
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.lVec (Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E))ᴴ,
      (x.1.2 : Matrix p p 𝔸ᶠ[E])ᴴ) ξ) = D.lVec ξ := by
  simp [mulVec_mulVec, ← conjTranspose_mul, ← coe_units_inv, ← Units.val_mul]

omit [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure ν₀]
  [ν₀.IsAddRightInvariant] in
variable {D W μ} in
/-- If the adelic Levi element `m(a, g₀)` transforms the zero term by
`ev_D(ω(m(a, g₀)) f) = c · ω₀(g₀) ev_D(f)`, it acts on the slices by
`(ω(m(a, g₀)) f)[ξ] = c · ω₀(g₀)(f[a* ξ])`. -/
theorem slice_dataWeilRep_adelicLevi_of_zeroTerm
    {x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀} {c : ℂ}
    (hc : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      c • W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f))
    (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ ξ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      c • W.dataWeilRep s₀ h₄ h₇ x.2 (D.slice W μ θ θ₀ (Prod.adelicMulVec
        ((x.1.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (x.1.2 : Matrix p p 𝔸ᶠ[E])ᴴ) ξ) f) := by
  rw [slice_apply, slice_apply, ← hc, dataWeilRep_dataHeisenbergRep,
    adelicLevi_smul_lVec_adelicMulVec_conjTranspose]

include h₄ h₇ in
/-- There is an element `γ` of the adelic unitary group adapted to `D` at `t = 1` such that the Weil
multiplier of every conjugated Levi element is `Δ(γ⁻¹ m(a, g₀) γ) = r Δ(g₀)` for some `r` with
`r υ(det a) ≥ 0`, where `υ` is the splitting character of the Weil data and `det a` the idele
`(det a_∞, det a_f)`. Here `E` contains primitive fourth and seventh roots of unity. -/
theorem exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul :
    ∃ γ : adelicUnitaryGroup E s, D.IsAdapted γ 1 ∧
      ∀ x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀, ∃ r : ℂ,
        W.weilMultiplier (γ⁻¹ * D.adelicLevi x * γ) = r * W.weilMultiplier x.2 ∧
        0 ≤ r * (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ) := by
  -- The adapted point whose frame is `diag(x_H, 1)` for the hyperbolic space `H_p` of an integral
  -- pair `c`, `ε`; the factor `r` is the multiplier of the Levi element of `H_p`.
  obtain ⟨c, hc⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  have hc' := IsCMField.coe_star_mul_self_eq_neg_one hc
  have hcO := (c : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).property
  obtain ⟨γ, hγ, e, hs, hγ₁, hγ₂⟩ := D.exists_isAdapted hc' hε hcO
    W.algebraMap_traceOne_mem_integralAdeles 1
  rw [adelicFramesAt_one_one] at hγ₁ hγ₂
  exact ⟨γ, hγ, fun x ↦ ⟨_, D.weilMultiplier_inv_mul_adelicLevi_mul_hyperbolic W hc' hε
    (FramedHermitianSpace.standard E Empty) hs hγ₁ hγ₂ x,
    weilMultiplier_adelicLevi_hyperbolic_mul_upsilon_nonneg hc' hε _ W hcO
      W.algebraMap_traceOne_mem_integralAdeles x.1⟩⟩

include hθ h₄ h₇ hθ₀ in
/-- If `θ ≠ 0`, the form of the slices is a positive multiple of the scalar product:
`∫ ⟨f[ξ], f'[ξ]⟩ dξ = C ⟨f, f'⟩` with `C > 0`, for the Haar measure of `𝔸^p` normalised by the
vacuum. Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of
`V₀` for a right-invariant probability measure on the core quotient, `μ` is a right-invariant
probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of
unity. -/
theorem exists_pos_integral_innerSL_slice (h_ne : θ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f f' : W.spaceOfData s,
      ∫ ξ, innerSL (D.slice W μ θ θ₀ ξ f) (D.slice W μ θ θ₀ ξ f') ∂W.vacuumMeasure p =
        C * innerSL f f' := by
  set ν := W.vacuumMeasure p
  have hT := D.isMixedLaw_slice W μ hθ hθ₀
  obtain ⟨C, hC⟩ := hT.exists_integral_innerSL_apply_eq_mul W h₄ h₇ ν
  -- `C` is the form of `u = ω(γ) vac` for an adapted `γ`, whose slices are `w φ(ξ) vac₀` with
  -- `φ(ξ) = |vac(ξ)|²`, so `C = |w|² ∫ φ²`.
  obtain ⟨γ, hγ, -⟩ := D.exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul W h₄ h₇
  set u := W.dataWeilRep s h₄ h₇ γ (W.dataVacuum s)
  set φ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → ℝ := fun ξ ↦ ‖W.adelicVacuum p ξ‖ ^ 2
  obtain ⟨w, hw, hu⟩ : ∃ w ≠ (0 : ℂ), ∀ ξ, D.slice W μ θ θ₀ ξ u = (w * φ ξ) • W.dataVacuum s₀ := by
    obtain ⟨w, hw, hu⟩ := hγ.exists_ne_zero_slice_dataWeilRep_dataVacuum D W μ hθ h₄ h₇ hθ₀ h_ne
    exact ⟨w, hw, fun ξ ↦ by simpa [φ] using hu ξ⟩
  have hvac₀ : innerSL (W.dataVacuum s₀) (W.dataVacuum s₀) = 1 := by
    simp [(W.isVacuum_adelicVacuum s₀).apply_zero]
  have h_uu (ξ) : innerSL (D.slice W μ θ θ₀ ξ u) (D.slice W μ θ θ₀ ξ u) =
      ((‖w‖ ^ 2 * (φ ξ * φ ξ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    simp [hu, hvac₀]
    ring
  have hφφ : Integrable (fun ξ ↦ φ ξ * φ ξ) ν := by
    refine ((hT.integrable_innerSL_apply W h₄ h₇ ν u u).norm.const_mul (‖w‖ ^ 2)⁻¹).congr
      (.of_forall fun ξ ↦ ?_)
    simp only [h_uu, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), inv_mul_cancel_left₀ (by simpa using hw)]
  have hφc : Continuous φ := ((W.isVacuum_adelicVacuum (1 : p → ℤˣ)).continuous).norm.pow 2
  have hI : 0 < ∫ ξ, φ ξ * φ ξ ∂ν := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (hφc.mul hφc) hφφ
      (fun ξ ↦ by positivity) ?_
    simp [φ, (W.isVacuum_adelicVacuum (1 : p → ℤˣ)).apply_zero]
  have hCu : C = ((‖w‖ ^ 2 * ∫ ξ, φ ξ * φ ξ ∂ν : ℝ) : ℂ) := by
    have h := hC u u
    rw [integral_congr_ae (.of_forall h_uu), integral_complex_ofReal, integral_const_mul] at h
    simpa [u, innerSL_dataWeilRep, (W.isVacuum_adelicVacuum s).apply_zero] using h.symm
  exact ⟨‖w‖ ^ 2 * ∫ ξ, φ ξ * φ ξ ∂ν, by positivity, fun f f' ↦ by rw [hC, hCu]⟩

include hθ h₄ h₇ hθ₀ in
/-- If the adelic Levi element `m(a, g₀)` transforms the zero term by
`ev_D(ω(m(a, g₀)) f) = c · ω₀(g₀) ev_D(f)` and `θ ≠ 0`, then `|c|² = |det a|`, the norm of the
idele `(det a_∞, det a_f)`. Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a
theta functional of `V₀` for a right-invariant probability measure on the core quotient, `μ` is a
right-invariant probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh
roots of unity. -/
theorem norm_sq_eq_ideleNorm_of_zeroTerm_dataWeilRep_adelicLevi (h_ne : θ ≠ 0)
    {x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀} {c : ℂ}
    (hc : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      c • W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f)) :
    ‖c‖ ^ 2 = ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : NNReal) : ℝ) := by
  set S := D.slice W μ θ θ₀
  set f := W.dataVacuum s
  set N : ℝ := ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
    IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : NNReal) : ℝ) with hN
  obtain ⟨C, hC0, hC⟩ := D.exists_pos_integral_innerSL_slice W μ hθ h₄ h₇ hθ₀ h_ne
  have hvac : innerSL f f = 1 := by simp [f, (W.isVacuum_adelicVacuum s).apply_zero]
  -- The change of variables `ξ ↦ a* ξ` scales the form of the slices by `|det a|⁻¹`.
  have h_scale := Measure.integral_comp_adelicMulVec (W.vacuumMeasure p) (star x.1.1, star x.1.2)
    fun ξ ↦ innerSL (S ξ f) (S ξ f)
  simp only [Units.coe_star, star_eq_conjTranspose, GeneralLinearGroup.det_star,
    ofInfiniteIdele_star, ofFiniteIdele_star, ← smul_mul', ideleNorm_smul,
    Prod.adelicMulVec_apply, ← hN]
    at h_scale
  have h := hC (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f)
  simp only [slice_dataWeilRep_adelicLevi_of_zeroTerm h₄ h₇ hc, Prod.adelicMulVec_apply,
    ContinuousLinearMap.map_smulₛₗ, map_smul, _root_.smul_apply, innerSL_dataWeilRep, smul_eq_mul,
    integral_const_mul, hvac, mul_one] at h
  rw [h_scale, hC, hvac, mul_one] at h
  -- `C = |c|² |det a|⁻¹ C` with `C > 0`.
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact_mod_cast Units.ne_zero _
  have hcC : ‖c‖ ^ 2 * N⁻¹ * C = 1 * C := by
    rw [one_mul]
    have h' : ((‖c‖ ^ 2 * N⁻¹ * C : ℝ) : ℂ) = C := by
      rw [← h, Complex.real_smul]
      push_cast
      rw [← Complex.conj_mul']
      ring
    exact_mod_cast h'
  exact (mul_inv_eq_one₀ hN0).1 (mul_right_cancel₀ hC0.ne' hcC)

include hθ h₄ h₇ hθ₀ in
/-- If the adelic Levi element `m(a, g₀)` transforms the zero term by
`ev_D(ω(m(a, g₀)) f) = c · ω₀(g₀) ev_D(f)` and `θ ≠ 0`, there is `m` with `c conj(m) > 0` and
`m υ(det a) ≥ 0`, where `υ` is the splitting character of the Weil data and `det a` the idele
`(det a_∞, det a_f)`. Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta
functional of `V₀` for a right-invariant probability measure on the core quotient, `μ` is a
right-invariant probability measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh
roots of unity. -/
theorem exists_phase_of_zeroTerm_dataWeilRep_adelicLevi (h_ne : θ ≠ 0)
    {x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀} {c : ℂ}
    (hc : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      c • W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f)) :
    ∃ m : ℂ, 0 < c * conj m ∧
      0 ≤ m * (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ) := by
  -- The phase is read off from the slices of `u = ω(γ) vac` for an adapted `γ` and of `ω(m) u`,
  -- with `Δ(γ⁻¹ m γ) = r Δ(g₀)`.
  obtain ⟨γ, hγ, hΔ⟩ := D.exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul W h₄ h₇
  obtain ⟨r, hΔ, h_sign⟩ := hΔ x
  obtain ⟨C, hC0, hC⟩ := D.exists_pos_integral_innerSL_slice W μ hθ h₄ h₇ hθ₀ h_ne
  set ω := W.dataWeilRep s h₄ h₇
  set S := D.slice W μ θ θ₀
  set u := ω γ (W.dataVacuum s)
  set φ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → ℝ := fun ξ ↦ ‖W.adelicVacuum p ξ‖ ^ 2
  obtain ⟨w, hw, hu⟩ : ∃ w ≠ (0 : ℂ), ∀ ξ, S ξ u = (w * φ ξ) • W.dataVacuum s₀ := by
    obtain ⟨w, hw, hu⟩ := hγ.exists_ne_zero_slice_dataWeilRep_dataVacuum D W μ hθ h₄ h₇ hθ₀ h_ne
    exact ⟨w, hw, fun ξ ↦ by simpa [φ] using hu ξ⟩
  set A := Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E))ᴴ,
    (x.1.2 : Matrix p p 𝔸ᶠ[E])ᴴ)
  set ν := W.vacuumMeasure p
  have pair (f f' : W.spaceOfData s) {r : ℂ} {F : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → ℝ}
      (h : ∀ ξ, innerSL (S ξ f) (S ξ f') = r * F ξ) :
      r * ((∫ ξ, F ξ ∂ν : ℝ) : ℂ) = C * innerSL f f' := by
    rw [← hC, ← integral_complex_ofReal, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ (h ξ).symm)
  -- The pairings `⟨u, u⟩` and `⟨u, ω(m) u⟩`, with `I = ∫ φ²` and `J = ∫ φ(a* ξ) φ(ξ)`.
  set I : ℝ := ∫ ξ, φ ξ * φ ξ ∂ν
  set J : ℝ := ∫ ξ, φ (A ξ) * φ ξ ∂ν
  have h_uu : conj w * w * (I : ℂ) = C := by
    refine (pair u u (F := fun ξ ↦ φ ξ * φ ξ) fun ξ ↦ ?_).trans
      (by simp [ω, u, (W.isVacuum_adelicVacuum s).apply_zero])
    simp [hu, (W.isVacuum_adelicVacuum s₀).apply_zero]
    ring
  have h_uv : conj w * w * c * (conj (W.weilMultiplier x.2))⁻¹ * (J : ℂ) =
      C * (conj (r * W.weilMultiplier x.2))⁻¹ := by
    have h_coeff : innerSL u (ω (D.adelicLevi x) u) =
        (conj (W.weilMultiplier (γ⁻¹ * D.adelicLevi x * γ)))⁻¹ := by
      have h_move :
          ω (D.adelicLevi x) u = ω γ (ω (γ⁻¹ * D.adelicLevi x * γ) (W.dataVacuum s)) := by
        simp only [ω, u, map_mul, mul_apply_eq_comp, dataWeilRep_dataWeilRep_inv]
      rw [h_move, innerSL_dataWeilRep, innerSL_dataVacuum_dataWeilRep_dataVacuum]
    have hvc :
        W.dataWeilRep s₀ h₄ h₇ x.2 (W.dataVacuum s₀) 0 = (conj (W.weilMultiplier x.2))⁻¹ := by
      rw [← innerSL_dataVacuum, innerSL_dataVacuum_dataWeilRep_dataVacuum]
    rw [← hΔ, ← h_coeff]
    refine pair u _ (F := fun ξ ↦ φ (A ξ) * φ ξ) fun ξ ↦ ?_
    have hv : S ξ (ω (D.adelicLevi x) u) = c • W.dataWeilRep s₀ h₄ h₇ x.2 (S (A ξ) u) :=
      slice_dataWeilRep_adelicLevi_of_zeroTerm h₄ h₇ hc ξ u
    simp [hu, hv, hvc]
    ring
  have hI : 0 < I := by
    rw [Complex.conj_mul'] at h_uu
    exact pos_of_mul_pos_right (hC0.trans_eq (by exact_mod_cast h_uu.symm)) (by positivity)
  -- `c J = I conj(r)⁻¹`, so `c conj(J r) = I > 0`, and `J ≥ 0`.
  refine ⟨J * r, ?_, ?_⟩
  · have hww : conj w * w ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hw) hw
    have hr : conj r ≠ 0 :=
      (map_ne_zero _).2 fun h ↦ W.weilMultiplier_ne_zero _ (by rw [hΔ, h, zero_mul])
    have h0 : conj (W.weilMultiplier x.2) ≠ 0 := (map_ne_zero _).2 (W.weilMultiplier_ne_zero _)
    rw [← h_uu, map_mul, mul_inv] at h_uv
    have h1 : c * J = I * (conj r)⁻¹ := by
      refine mul_right_cancel₀ (inv_ne_zero h0) (mul_left_cancel₀ hww ?_)
      linear_combination h_uv
    rw [map_mul, Complex.conj_ofReal, ← mul_assoc, h1, mul_assoc, inv_mul_cancel₀ hr, mul_one]
    exact Complex.zero_lt_real.2 hI
  · rw [mul_assoc]
    exact mul_nonneg (Complex.zero_le_real.2 (integral_nonneg fun ξ ↦ by positivity)) h_sign

include hθ h₄ h₇ hθ₀ in
/-- **The Levi formula for the zero term**: the adelic Levi element `m(a, g₀)` transforms the zero
term by `ev_D(ω(m(a, g₀)) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, where `χ_𝔸 = υ |·|^{−1/2}` is the
adelic character of the Weil data and `det a` the idele `(det a_∞, det a_f)`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a
right-invariant probability measure on the core quotient, `μ` is a right-invariant probability
measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem zeroTerm_dataWeilRep_adelicLevi
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      (W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f) := by
  by_cases h_ne : θ = 0
  · subst h_ne
    have h0 : D.HasZeroTermValues W μ 0 θ₀ 0 := (D.hasZeroTermValues_iff ..).2 fun f y ↦ by simp
    simp [← D.eq_zeroTerm W μ hθ₀ h0]
  obtain ⟨c, hc⟩ := D.exists_zeroTerm_dataWeilRep_adelicLevi_eq_smul W μ hθ h₄ h₇ hθ₀ x
  obtain ⟨m, h_phase, h_sign⟩ :=
    D.exists_phase_of_zeroTerm_dataWeilRep_adelicLevi W μ hθ h₄ h₇ hθ₀ h_ne hc
  rw [hc, W.eq_inv_adelicChar_of_norm_sq_of_phase _ ?_ h_phase h_sign]
  rw [← QuotientGroup.mk_mul, ideleClassNorm_mk]
  exact D.norm_sq_eq_ideleNorm_of_zeroTerm_dataWeilRep_adelicLevi W μ hθ h₄ h₇ hθ₀ h_ne hc

include hθ h₄ h₇ hθ₀ in
/-- **The Levi formula for the slices**: the adelic Levi element `m(a, g₀)` acts on the slices by
`(ω(m(a, g₀)) f)[ξ] = χ_𝔸(det a)⁻¹ · ω₀(g₀)(f[a* ξ])`, where `χ_𝔸 = υ |·|^{−1/2}` is the adelic
character of the Weil data and `det a` the idele `(det a_∞, det a_f)`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a
right-invariant probability measure on the core quotient, `μ` is a right-invariant probability
measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem slice_dataWeilRep_adelicLevi
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (ξ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ ξ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      (W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ x.2 (D.slice W μ θ θ₀ (Prod.adelicMulVec
          ((x.1.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (x.1.2 : Matrix p p 𝔸ᶠ[E])ᴴ) ξ) f) :=
  slice_dataWeilRep_adelicLevi_of_zeroTerm h₄ h₇
    (D.zeroTerm_dataWeilRep_adelicLevi W μ hθ h₄ h₇ hθ₀ x) ξ f

variable {j : Eˣ} (hj : star (j : E) = -j)

include hθ h₄ h₇ hθ₀ in
/-- **The parabolic formula for the zero term**: the element `n(c, b) m(a, g₀)` of the parabolic
subgroup of `D` transforms the zero term by
`ev_D(ω(n(c, b) m(a, g₀)) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, where `χ_𝔸 = υ |·|^{−1/2}` is the
adelic character of the Weil data and `det a` the idele `(det a_∞, det a_f)`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a
right-invariant probability measure on the core quotient, `μ` is a right-invariant probability
measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem zeroTerm_dataWeilRep_adelicUnipotent_mul_adelicLevi
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicUnipotent hj c b * D.adelicLevi x) f) =
      (W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f) := by
  rw [map_mul, mul_apply_eq_comp, D.zeroTerm_dataWeilRep_adelicUnipotent W μ hθ h₄ h₇ hθ₀ hj,
    D.zeroTerm_dataWeilRep_adelicLevi W μ hθ h₄ h₇ hθ₀]

end IsotropicSplitting

end TauCeti
