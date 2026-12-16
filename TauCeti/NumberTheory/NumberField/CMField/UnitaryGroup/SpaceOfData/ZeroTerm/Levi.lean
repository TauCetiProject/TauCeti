/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Parabolic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Integrable
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.AdelicChar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Levi.Adapted
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Prod
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Invariance

/-!
# The Levi formula for the zero term and the slices

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `θ` a
bounded form on `𝒮(V)` invariant under the rational vectors of `V`, `θ₀` a theta functional of
`V₀` for a finite right-invariant measure on the core quotient, and `μ` a right-invariant
measure on `𝔸^p / E^p`, with `E` containing primitive fourth and seventh roots of unity. The
adelic Levi element `m(a, g₀)` transforms the zero term by the inverse of the adelic character
`χ_𝔸 = υ |·|^{−1/2}` of the Weil data at `det a`:
`ev_D(ω(m(a, g₀)) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, and on the slices
`(ω(m(a, g₀)) f)[x] = χ_𝔸(det a)⁻¹ · ω₀(g₀)(f[a* x])`. With the unipotent invariance, a parabolic
element `n(c, b) m(a, g₀)` transforms the zero term in the same way, and so does every `g ∈ G(s)`
that maps the adelic frame `k` to `k a` and acts on the core modulo `k` by `g₀`, since such a `g`
is `n(c, b) m(a, g₀)` for some `c`, `b`.

## Main results

* `TauCeti.IsotropicSplitting.norm_sq_eq_ideleNorm_of_zeroTerm_dataWeilRep_adelicLevi`: the scalar
  `c` of a Levi element has `|c|² = |det a|`.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_adelicLevi`: the Levi formula for the zero
  term.
* `TauCeti.IsotropicSplitting.slice_dataWeilRep_adelicLevi`: the Levi formula for the slices.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_adelicUnipotent_mul_adelicLevi`: the formula
  for the parabolic elements `n(c, b) m(a, g₀)`.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_of_smul_kVec`: the formula for every element
  mapping `k` to `k a` with core block `g₀`.

## References

Ported from `New.Space.Splitting.zeroTerm_omega_levi`, `New.Space.Splitting.slice_omega_levi`,
`New.Space.Splitting.zeroTerm_omega` and the private
`New.Space.Splitting.exists_norm_sq_and_phase_of_zeroTerm_omega_levi` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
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
  [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

omit [μ.IsAddRightInvariant] [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant] in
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

include hθ h₄ h₇ hθ₀ in
/-- If the adelic Levi element `m(a, g₀)` transforms the zero term by
`ev_D(ω(m(a, g₀)) f) = c · ω₀(g₀) ev_D(f)` and the zero term is nonzero, then `|c|² = |det a|`,
the norm of the idele `(det a_∞, det a_f)`. Here `θ` is invariant under the rational vectors of
`V`, `θ₀` is a theta functional of `V₀` for a finite right-invariant measure on the core quotient,
`μ` is a right-invariant measure on `𝔸^p / E^p` and `E` contains primitive fourth and seventh
roots of unity. -/
theorem norm_sq_eq_ideleNorm_of_zeroTerm_dataWeilRep_adelicLevi (h_ne : D.zeroTerm W μ θ θ₀ ≠ 0)
    {x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀} {c : ℂ}
    (hc : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      c • W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f)) :
    ‖c‖ ^ 2 = ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
      IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : NNReal) : ℝ) := by
  set S := D.slice W μ θ θ₀
  set f := W.dataVacuum s
  set N : ℝ := ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
    IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : NNReal) : ℝ) with hN
  obtain ⟨C, hC0, hC⟩ := (D.isMixedLaw_slice W μ hθ hθ₀).exists_pos_integral_innerSL_apply_eq_mul
    W h₄ h₇ (W.vacuumMeasure p) (by rwa [slice_zero])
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
`ev_D(ω(m(a, g₀)) f) = c · ω₀(g₀) ev_D(f)` and the zero term is nonzero, there is `m` with
`c conj(m) > 0` and `m υ(det a) ≥ 0`, where `υ` is the splitting character of the Weil data and
`det a` the idele `(det a_∞, det a_f)`. -/
private theorem exists_phase_of_zeroTerm_dataWeilRep_adelicLevi (h_ne : D.zeroTerm W μ θ θ₀ ≠ 0)
    {x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀} {c : ℂ}
    (hc : ∀ f, D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      c • W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f)) :
    ∃ m : ℂ, 0 < c * conj m ∧
      0 ≤ m * (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ) := by
  -- Read the phase off the slices of `u = ω(γ) vac` and `ω(m) u`, `Δ(γ⁻¹ m γ) = r Δ(g₀)`.
  obtain ⟨γ, hγ, hΔ⟩ := D.exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul W h₄ h₇
  obtain ⟨r, hΔ, h_sign⟩ := hΔ x
  have hT := D.isMixedLaw_slice W μ hθ hθ₀
  have hT0 : D.slice W μ θ θ₀ 0 ≠ 0 := by rwa [slice_zero]
  obtain ⟨C, hC0, hC⟩ := hT.exists_pos_integral_innerSL_apply_eq_mul W h₄ h₇ (W.vacuumMeasure p) hT0
  set ω := W.dataWeilRep s h₄ h₇
  set S := D.slice W μ θ θ₀
  set u := ω γ (W.dataVacuum s)
  set φ : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]) → ℝ := fun ξ ↦ ‖W.adelicVacuum p ξ‖ ^ 2
  obtain ⟨w, hw, hu⟩ : ∃ w ≠ (0 : ℂ), ∀ ξ, S ξ u = (w * φ ξ) • W.dataVacuum s₀ := by
    obtain ⟨w, hu⟩ := hγ.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
    exact ⟨w, hT.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇ hT0 hu,
      fun ξ ↦ by simpa [φ] using hu ξ⟩
  set A := Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E))ᴴ,
    (x.1.2 : Matrix p p 𝔸ᶠ[E])ᴴ)
  set J : ℝ := ∫ ξ, φ (A ξ) * φ ξ ∂W.vacuumMeasure p
  -- `⟨u, ω(m) u⟩ = conj(Δ(γ⁻¹ m γ))⁻¹`, computed through the slices, with `J = ∫ φ(a* ξ) φ(ξ)`.
  have h_uv : conj w * w * c * (conj (W.weilMultiplier x.2))⁻¹ * (J : ℂ) =
      C * (conj (r * W.weilMultiplier x.2))⁻¹ := by
    have h_coeff : innerSL u (ω (D.adelicLevi x) u) =
        (conj (W.weilMultiplier (γ⁻¹ * D.adelicLevi x * γ)))⁻¹ := by
      have h_move :
          ω (D.adelicLevi x) u = ω γ (ω (γ⁻¹ * D.adelicLevi x * γ) (W.dataVacuum s)) := by
        simp only [ω, u, map_mul, mul_apply_eq_comp, dataWeilRep_dataWeilRep_inv]
      rw [h_move, innerSL_dataWeilRep, innerSL_dataVacuum_dataWeilRep_dataVacuum]
    rw [← hΔ, ← h_coeff, ← hC, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hv : S ξ (ω (D.adelicLevi x) u) = c • W.dataWeilRep s₀ h₄ h₇ x.2 (S (A ξ) u) :=
      slice_dataWeilRep_adelicLevi_of_zeroTerm h₄ h₇ hc ξ u
    simp [hu, hv, -innerSL_dataVacuum, innerSL_dataVacuum_dataWeilRep_dataVacuum]
    ring
  -- Hence `c conj(|w|² J r) = C > 0`, and `|w|² J r υ(det a) ≥ 0` as `J ≥ 0`.
  have hr : conj r ≠ 0 :=
    (map_ne_zero _).2 fun h ↦ W.weilMultiplier_ne_zero _ (by rw [hΔ, h, zero_mul])
  have h1 : conj w * w * c * J = C * (conj r)⁻¹ := by
    refine mul_right_cancel₀ (inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).2
      (W.weilMultiplier_ne_zero x.2))) ?_
    rw [map_mul, mul_inv] at h_uv
    linear_combination h_uv
  have h2 : c * conj (((‖w‖ ^ 2 * J : ℝ) : ℂ) * r) = C := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    calc _ = conj w * w * c * J * conj r := by ring
      _ = C := by rw [h1, inv_mul_cancel_right₀ hr]
  refine ⟨((‖w‖ ^ 2 * J : ℝ) : ℂ) * r, by rw [h2]; exact_mod_cast hC0, ?_⟩
  rw [mul_assoc]
  exact mul_nonneg (Complex.zero_le_real.2
    (mul_nonneg (by positivity) (integral_nonneg fun ξ ↦ by positivity))) h_sign

include hθ h₄ h₇ hθ₀ in
/-- **The Levi formula for the zero term**: the adelic Levi element `m(a, g₀)` transforms the zero
term by `ev_D(ω(m(a, g₀)) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, where `χ_𝔸 = υ |·|^{−1/2}` is the
adelic character of the Weil data and `det a` the idele `(det a_∞, det a_f)`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a
finite right-invariant measure on the core quotient, `μ` is a right-invariant measure on
`𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem zeroTerm_dataWeilRep_adelicLevi
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ (D.adelicLevi x) f) =
      (W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ x.2 (D.zeroTerm W μ θ θ₀ f) := by
  by_cases h_ne : D.zeroTerm W μ θ θ₀ = 0
  · simp [h_ne]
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
finite right-invariant measure on the core quotient, `μ` is a right-invariant measure on
`𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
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
finite right-invariant measure on the core quotient, `μ` is a right-invariant measure on
`𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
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

include hθ h₄ h₇ hθ₀ in
/-- **The parabolic law for the zero term**: if `g ∈ G(s)` maps the adelic frame `k` to `k a`,
that is `g (x⁻¹ k v) = x⁻¹ k (a v)` for all `v`, with `a ∈ GL_p(𝔸)`, and acts on the core modulo
`k` by `g₀`, that is `g (x⁻¹ ι x₀ w) = x⁻¹ ι x₀ (g₀ w)` plus a vector of `k`, then
`ev_D(ω(g) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, where `χ_𝔸 = υ |·|^{−1/2}` is the adelic character
of the Weil data and `det a` the idele `(det a_∞, det a_f)`.
Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a
finite right-invariant measure on the core quotient, `μ` is a right-invariant measure on
`𝔸^p / E^p` and `E` contains primitive fourth and seventh roots of unity. -/
theorem zeroTerm_dataWeilRep_of_smul_kVec {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} {g₀ : adelicUnitaryGroup E s₀}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
        (a.2 : Matrix p p 𝔸ᶠ[E])) v))
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g f) =
      (W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.2)) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ g₀ (D.zeroTerm W μ θ θ₀ f) := by
  -- A unit `j` of `E` with `star j = -j` names the unipotent elements.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  -- `u = g m(a, g₀)⁻¹` fixes `k` and moves the core by vectors of `k`, so it is unipotent.
  set m := D.adelicLevi (a, g₀)
  have hmk (v) : m⁻¹ • D.kVec v = D.kVec (Prod.adelicMulVec
      (((a.1⁻¹ : GL p (InfiniteAdeleRing E)) : Matrix p p (InfiniteAdeleRing E)),
        ((a.2⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E])) v) := by
    rw [inv_smul_eq_iff, adelicLevi_smul_kVec]
    simp [Prod.adelicMulVec_apply, mulVec_mulVec]
  have hmcore (w) : m⁻¹ • D.coreVec w = D.coreVec (g₀⁻¹ • w) := by
    rw [inv_smul_eq_iff, adelicLevi_smul_coreVec, smul_inv_smul]
  obtain ⟨c, b, hu⟩ := (D.exists_eq_adelicUnipotent_iff hj (g * m⁻¹)).2
    ⟨fun v ↦ by simp [mul_smul, hmk, hk, Prod.adelicMulVec_apply, mulVec_mulVec],
      fun w ↦ (hcore (g₀⁻¹ • w)).imp fun b hb ↦ by rw [mul_smul, hmcore, hb, smul_inv_smul]⟩
  rw [mul_inv_eq_iff_eq_mul.mp hu,
    D.zeroTerm_dataWeilRep_adelicUnipotent_mul_adelicLevi W μ hθ h₄ h₇ hθ₀ hj]

end IsotropicSplitting

end TauCeti
