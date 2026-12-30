/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Pi
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# The mirabolic Eisenstein series

Let `K` be a number field with adeles `𝔸`, let `ι` be a finite type with `n` elements, `Φ` a
function on the row vectors `𝔸^ι`, `η` a Hecke character of `K` and `ν` a Haar measure on the idele
class group. The **mirabolic Eisenstein series** is the function

`E(g, s) = |det g| ^ s ∫_{K^× \ 𝔸^×} (∑_{ξ ∈ K^ι ∖ {0}} Φ (a ξ g)) |a| ^ (n s) η (a) d^×a`

of `g ∈ GL_ι(𝔸)` and `s ∈ ℂ` (`mirabolicEisenstein`): up to the factor `|det g| ^ s`, it is the
Mellin transform of the theta function `adelePiTheta` of `x ↦ Φ (x g)`. For `Φ ∈ S(𝔸^ι)` and `η`
unitary the integral converges absolutely for `Re s > 1`
(`integrable_mirabolicEisenstein_integrand_of_unitary`). For a general `η`, with
`|η (a)| = |a| ^ σ`, the condition is `n < σ + n Re s`
(`integrable_mirabolicEisenstein_integrand`).

The series is invariant under `GL_ι(K)` on the left (`mirabolicEisenstein_map_mul`), and the centre
`𝔸^×` acts by `η⁻¹` (`mirabolicEisenstein_scalar_mul`), so it is a function on
`GL_ι(K) \ GL_ι(𝔸)` with central character `η⁻¹`. These two identities hold without any
convergence hypothesis.

These series are used in the Rankin–Selberg integrals for `GL_n × GL_n`; their unfolding, as a sum
over the rational points of a maximal parabolic subgroup, is in
`TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Unfolding`.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicEisenstein ν η Φ s g`: the series `E(g, s)`.

## Main results

* `TauCeti.GlobalNumberFields.integrable_mirabolicEisenstein_integrand`,
  `TauCeti.GlobalNumberFields.integrable_mirabolicEisenstein_integrand_of_unitary`: absolute
  convergence.
* `TauCeti.GlobalNumberFields.mirabolicEisenstein_add`: additivity in `Φ`.
* `TauCeti.GlobalNumberFields.mirabolicEisenstein_scalar_mul`: `E(z g, s) = η (z)⁻¹ E(g, s)`.
* `TauCeti.GlobalNumberFields.mirabolicEisenstein_map_mul`: `E(γ g, s) = E(g, s)` for
  `γ ∈ GL_ι(K)`.
* `TauCeti.GlobalNumberFields.mirabolicEisenstein_mul`: translating `g` on the right by `h`
  replaces `Φ` by `x ↦ Φ (x h)` and multiplies by `|det h| ^ s`.

## References

* J. W. Cogdell, *Lectures on `L`-functions, converse theorems, and functoriality for `GL_n`*,
  in *Lectures on Automorphic `L`-functions*, Fields Institute Monographs 20 (2004).
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable [MeasurableSpace (IdeleClassGroup (𝓞 K) K)]

/-- **The mirabolic Eisenstein series** of a function `Φ` on `𝔸^ι` and a Hecke character `η`, for a
measure `ν` on the idele class group: with `n = #ι`,
`E(g, s) = |det g| ^ s ∫ (∑_{ξ ∈ K^ι ∖ {0}} Φ (a ξ g)) |a| ^ (n s) η (a) dν(a)`. -/
def mirabolicEisenstein (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K)
    (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (g : GL ι 𝔸[K]) : ℂ :=
  (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
    ∫ c, ((η * HeckeCharacter.normPow K (Fintype.card ι * s)) c : ℂ) *
      adelePiTheta K (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) c ∂ν

theorem mirabolicEisenstein_def (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K)
    (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisenstein ν η Φ s g =
      (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
        ∫ c, ((η * HeckeCharacter.normPow K (Fintype.card ι * s)) c : ℂ) *
          adelePiTheta K (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) c ∂ν :=
  (rfl)

/-! ### Convergence -/

section Convergence

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {η : HeckeCharacter K}
  {Φ : (ι → 𝔸[K]) → ℂ} {s : ℂ}

/-- **Absolute convergence of the mirabolic Eisenstein series.** For `Φ ∈ S(𝔸^ι)`, `n = #ι` and a
Hecke character `η` with `|η (a)| = |a| ^ σ`, the integral defining `E(g, s)` converges absolutely
when `n < σ + n Re s`. -/
theorem integrable_mirabolicEisenstein_integrand (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hs : Fintype.card ι < η.shift + Fintype.card ι * s.re) (g : GL ι 𝔸[K]) :
    Integrable (fun c ↦ ((η * HeckeCharacter.normPow K (Fintype.card ι * s)) c : ℂ) *
      adelePiTheta K (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) c) ν :=
  integrable_mul_adelePiTheta (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ) ν (by simpa using hs)

/-- For a unitary Hecke character and nonempty `ι`, the integral defining `E(g, s)` converges
absolutely for `Re s > 1`. -/
theorem integrable_mirabolicEisenstein_integrand_of_unitary [Nonempty ι] (hη : ∀ c, ‖(η c : ℂ)‖ = 1)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hs : 1 < s.re) (g : GL ι 𝔸[K]) :
    Integrable (fun c ↦ ((η * HeckeCharacter.normPow K (Fintype.card ι * s)) c : ℂ) *
      adelePiTheta K (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) c) ν :=
  integrable_mirabolicEisenstein_integrand ν hΦ (by
    rw [(HeckeCharacter.shift_eq_zero_iff η).2 hη, zero_add]
    exact lt_mul_of_one_lt_right (Nat.cast_pos.2 Fintype.card_pos) hs) g

/-- The mirabolic Eisenstein series is additive in `Φ ∈ S(𝔸^ι)`, in the range of absolute
convergence. -/
theorem mirabolicEisenstein_add {Φ' : (ι → 𝔸[K]) → ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (hΦ' : Φ' ∈ adelePiSchwartzBruhat K ι)
    (hs : Fintype.card ι < η.shift + Fintype.card ι * s.re) (g : GL ι 𝔸[K]) :
    mirabolicEisenstein ν η (Φ + Φ') s g =
      mirabolicEisenstein ν η Φ s g + mirabolicEisenstein ν η Φ' s g := by
  have hθ := adelePiTheta_add (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ)
    (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ')
  rw [Pi.add_def] at hθ
  simp only [mirabolicEisenstein_def, Pi.add_apply, hθ, mul_add]
  rw [integral_add (integrable_mirabolicEisenstein_integrand ν hΦ hs g)
    (integrable_mirabolicEisenstein_integrand ν hΦ' hs g), mul_add]

end Convergence

/-! ### Dependence on `Φ` and transformation laws -/

variable (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ)
  (s : ℂ)

/-- The mirabolic Eisenstein series of `Φ = 0` is `0`. -/
@[simp]
theorem mirabolicEisenstein_zero : mirabolicEisenstein ν η (0 : (ι → 𝔸[K]) → ℂ) s = 0 := by
  ext g
  have h : adelePiTheta K (fun _ : ι → 𝔸[K] ↦ 0) = 0 := by rw [← Pi.zero_def, adelePiTheta_zero]
  simp [mirabolicEisenstein_def, h]

/-- The mirabolic Eisenstein series is homogeneous in `Φ`. -/
theorem mirabolicEisenstein_const_mul (r : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisenstein ν η (fun x ↦ r * Φ x) s g = r * mirabolicEisenstein ν η Φ s g := by
  simp only [mirabolicEisenstein_def, adelePiTheta_const_mul, mul_left_comm _ r,
    integral_const_mul]

/-- **Right translation of the mirabolic Eisenstein series**: `E(g h, s)` for `Φ` is
`|det h| ^ s E(g, s)` for `x ↦ Φ (x h)`. -/
theorem mirabolicEisenstein_mul (g h : GL ι 𝔸[K]) :
    mirabolicEisenstein ν η Φ s (g * h) =
      (((ideleNorm (GeneralLinearGroup.det h) : ℝ≥0) : ℝ) : ℂ) ^ s *
        mirabolicEisenstein ν η (fun x ↦ Φ (x ᵥ* (h : Matrix ι ι 𝔸[K]))) s g := by
  simp only [mirabolicEisenstein_def, GeneralLinearGroup.ideleNorm_det_mul_cpow, Units.val_mul,
    vecMul_vecMul]
  ring

/-- **The mirabolic Eisenstein series is left invariant under `GL_ι(K)`.** -/
@[simp]
theorem mirabolicEisenstein_map_mul (γ : GL ι K) (g : GL ι 𝔸[K]) :
    mirabolicEisenstein ν η Φ s (γ.map (algebraMap K 𝔸[K]) * g) =
      mirabolicEisenstein ν η Φ s g := by
  have hθ := adelePiTheta_comp_vecMul_map (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) γ
  simp only [vecMul_vecMul] at hθ
  simp only [mirabolicEisenstein_def, GeneralLinearGroup.ideleNorm_det_mul_cpow,
    GeneralLinearGroup.ideleNorm_det_map, Units.val_mul, hθ,
    Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow, one_mul]

/-- **The central character of the mirabolic Eisenstein series is `η⁻¹`**: for an idele `z`,
`E(z g, s) = η (z)⁻¹ E(g, s)`. -/
theorem mirabolicEisenstein_scalar_mul [MeasurableMul (IdeleClassGroup (𝓞 K) K)]
    [ν.IsMulLeftInvariant] (z : IdeleGroup (𝓞 K) K) (g : GL ι 𝔸[K]) :
    mirabolicEisenstein ν η Φ s (GeneralLinearGroup.scalar ι z * g) =
      (η (z : IdeleClassGroup (𝓞 K) K) : ℂ)⁻¹ * mirabolicEisenstein ν η Φ s g := by
  set χ := η * HeckeCharacter.normPow K (Fintype.card ι * s) with hχ
  set θ := adelePiTheta K fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])) with hθ
  -- scaling by `z` translates the theta function, and `χ` is multiplicative
  have hθz : adelePiTheta K (fun x ↦
      Φ (x ᵥ* ((GeneralLinearGroup.scalar ι z * g : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]))) =
        fun c ↦ θ (z * c) := by
    ext c
    rw [hθ, ← adelePiTheta_comp_smul]
    refine congrArg (adelePiTheta K · c) (funext fun x ↦ congrArg Φ ?_)
    rw [Units.val_mul, ← vecMul_vecMul, GeneralLinearGroup.coe_scalar]
    congr 1
    ext j
    simp [Units.smul_def, mul_comm]
  have hint : ∫ c, (χ c : ℂ) * θ (z * c) ∂ν = (χ z : ℂ)⁻¹ * ∫ c, (χ c : ℂ) * θ c ∂ν := by
    rw [← integral_mul_left_eq_self (fun c ↦ (χ c : ℂ) * θ c) z, ← integral_const_mul]
    simp [mul_assoc]
  have hdet : (((ideleNorm (GeneralLinearGroup.det (GeneralLinearGroup.scalar ι z)) : ℝ≥0) : ℝ) :
      ℂ) ^ s = (HeckeCharacter.normPow K (Fintype.card ι * s) z : ℂ) := by
    -- `|z ^ n| ^ s = |z| ^ (n s)`, since `normPow K s` is multiplicative
    calc _ = (HeckeCharacter.normPow K s ((z : IdeleClassGroup (𝓞 K) K) ^ Fintype.card ι) : ℂ) := by
          rw [HeckeCharacter.normPow_apply, ← QuotientGroup.mk_pow, ideleClassNorm_mk,
            GeneralLinearGroup.det_scalar]
      _ = _ := by
          simp only [map_pow, Units.val_pow_eq_pow_val, HeckeCharacter.normPow_apply,
            Complex.cpow_nat_mul]
  have hχz : (χ z : ℂ) = (η z : ℂ) * (HeckeCharacter.normPow K (Fintype.card ι * s) z : ℂ) := by
    rw [hχ, mul_apply, Units.val_mul]
  have h0 := (HeckeCharacter.normPow K (Fintype.card ι * s) z).ne_zero
  rw [mirabolicEisenstein_def, mirabolicEisenstein_def, ← hχ, ← hθ, hθz, hint,
    GeneralLinearGroup.ideleNorm_det_mul_cpow, hdet, hχz]
  field_simp

end TauCeti.GlobalNumberFields
