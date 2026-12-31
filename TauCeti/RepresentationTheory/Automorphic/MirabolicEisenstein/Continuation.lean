/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Mellin
public import TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Radial
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# Continuation, functional equation and residues of mirabolic Eisenstein series

Let `K` be a number field with adeles `𝔸`, `ι` a finite type with `n` elements, `Φ ∈ S(𝔸^ι)`, `η` a
Hecke character and `ν` a Haar measure on the idele class group. The mirabolic Eisenstein series
`E(g, s) = mirabolicEisenstein ν η Φ s g` is defined by an integral which converges for `Re s > 1`
if `η` is unitary. This file defines its continuation to all `s ∈ ℂ`
(`mirabolicEisensteinContinuation`) and proves:

* the continuation is a meromorphic function of `s`, with the functional equation
  `E(g, s, Φ, η) = E(ᵗg⁻¹, 1 - s, 𝓕 Φ, η⁻¹)`, where `𝓕 Φ` is the self-dual Fourier transform;
* if `η` is nontrivial on the norm-one idele classes, it is entire;
* if `η = ‖·‖ ^ w`, its only possible poles are simple poles at `s = -w / n` and `s = 1 - w / n`,
  and the polar part is
  `κ |det g| ^ (s - 1) 𝓕 Φ (0) / (w + n s - n) - κ |det g| ^ s Φ (0) / (w + n s)`,
  where `κ = ideleClassNormVolume ν` is the volume of the norm-one classes. The residues are
  `-κ |det g| ^ (-w / n) Φ (0) / n` and `κ |det g| ^ (-w / n) 𝓕 Φ (0) / n`.

By the theorem `HeckeCharacter.forall_apply_normOne_eq_one_iff` one of the last two cases always
holds. For a unitary `η = ‖·‖ ^ (-i n σ)` the poles are at `i σ` and `1 + i σ`; for `η = 1` they are
at `0` and `1`.

The transform `𝓕 = adelePiFourier K ι` has the kernel `ψ (-⟨x, y⟩)`. The transform with kernel
`ψ (⟨x, y⟩)` is `y ↦ 𝓕 Φ (-y)`, and by `mirabolicEisensteinContinuation_comp_neg` it gives the same
Eisenstein series.

Everything is deduced from the corresponding facts on the Mellin transform `adelePiThetaMellin` of
the theta function of `x ↦ Φ (x g)`.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation ν η Φ s g`: the continued series.

## Main results

* `TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation_eq`,
  `TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation_eq_of_unitary`: it is the Eisenstein
  series in the range of absolute convergence.
* `TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation_inverseTranspose`: the functional
  equation.
* `TauCeti.GlobalNumberFields.meromorphic_mirabolicEisensteinContinuation`,
  `TauCeti.GlobalNumberFields.differentiable_mirabolicEisensteinContinuation`,
  `TauCeti.GlobalNumberFields.differentiable_mirabolicEisensteinContinuation_sub`: the analytic
  properties above.
* `TauCeti.GlobalNumberFields.tendsto_mul_mirabolicEisensteinContinuation_neg_div`,
  `TauCeti.GlobalNumberFields.tendsto_mul_mirabolicEisensteinContinuation_one_sub_div`: the
  residues.
* `TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation_map_mul`,
  `TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation_scalar_mul`: left invariance under
  `GL_ι(K)`, and the central character `η⁻¹` away from the poles.

## References

* J. W. Cogdell, *Lectures on `L`-functions, converse theorems, and functoriality for `GL_n`*,
  in *Lectures on Automorphic `L`-functions*, Fields Institute Monographs 20 (2004).
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups Topology

namespace TauCeti.GlobalNumberFields

open HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (IdeleClassGroup (𝓞 K) K)]

/-- **The continued mirabolic Eisenstein series** `E(g, s)` of a function `Φ` on `𝔸^ι` and a Hecke
character `η`, for a measure `ν` on the idele class group: with `n = #ι`, it is `|det g| ^ s` times
the continued Mellin transform at `η ‖·‖ ^ (n s)` of the theta function of `x ↦ Φ (x g)`. At its
poles the value has no meaning. -/
def mirabolicEisensteinContinuation (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K)
    (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (g : GL ι 𝔸[K]) : ℂ :=
  (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
    adelePiThetaMellin ν (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])))
      (η * normPow K (Fintype.card ι * s))

theorem mirabolicEisensteinContinuation_def (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s g =
      (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
        adelePiThetaMellin ν (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])))
          (η * normPow K (Fintype.card ι * s)) :=
  (rfl)

/-! ### Dependence on `Φ` and transformation laws -/

section Algebra

variable (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ)
  (s : ℂ)

/-- The continued mirabolic Eisenstein series is homogeneous in `Φ`. -/
theorem mirabolicEisensteinContinuation_const_mul (r : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η (fun x ↦ r * Φ x) s g =
      r * mirabolicEisensteinContinuation ν η Φ s g := by
  simp only [mirabolicEisensteinContinuation_def]
  rw [adelePiThetaMellin_const_mul ν r fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])), mul_left_comm]

/-- The continued mirabolic Eisenstein series for `Φ` and `x ↦ Φ (-x)` agree. In particular
the series for the Fourier transform of `Φ` does not depend on the sign in its kernel. -/
theorem mirabolicEisensteinContinuation_comp_neg :
    mirabolicEisensteinContinuation ν η (fun x ↦ Φ (-x)) s =
      mirabolicEisensteinContinuation ν η Φ s := by
  ext g
  simp only [mirabolicEisensteinContinuation_def, ← neg_vecMul]
  rw [adelePiThetaMellin_comp_neg ν fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))]

/-- **Right translation of the continued Eisenstein series**: `E(g h, s)` for `Φ` is
`|det h| ^ s E(g, s)` for `x ↦ Φ (x h)`. -/
theorem mirabolicEisensteinContinuation_mul (g h : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s (g * h) =
      (((ideleNorm (GeneralLinearGroup.det h) : ℝ≥0) : ℝ) : ℂ) ^ s *
        mirabolicEisensteinContinuation ν η (fun x ↦ Φ (x ᵥ* (h : Matrix ι ι 𝔸[K]))) s g := by
  simp only [mirabolicEisensteinContinuation_def, GeneralLinearGroup.ideleNorm_det_mul_cpow,
    Units.val_mul, vecMul_vecMul]
  ring

/-- **The continued mirabolic Eisenstein series is left invariant under `GL_ι(K)`.** -/
@[simp]
theorem mirabolicEisensteinContinuation_map_mul (γ : GL ι K) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s (γ.map (algebraMap K 𝔸[K]) * g) =
      mirabolicEisensteinContinuation ν η Φ s g := by
  have h := adelePiThetaMellin_comp_vecMul_map ν (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) γ
  simp only [vecMul_vecMul] at h
  simp only [mirabolicEisensteinContinuation_def, GeneralLinearGroup.ideleNorm_det_mul_cpow,
    GeneralLinearGroup.ideleNorm_det_map, Units.val_mul, h, Units.val_one, NNReal.coe_one,
    Complex.ofReal_one, Complex.one_cpow, one_mul]

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The transform of `x ↦ Φ (x g)` is `|det g|⁻¹` times `y ↦ 𝓕 Φ (y ᵗg⁻¹)`. -/
private theorem adelePiFourier_comp_vecMul_eq (g : GL ι 𝔸[K]) :
    adelePiFourier K ι (fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K]))) = fun y ↦
      (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ)⁻¹ *
        adelePiFourier K ι Φ (y ᵥ* (GeneralLinearGroup.inverseTranspose g : Matrix ι ι 𝔸[K])) := by
  ext y
  rw [adelePiFourier_comp_vecMul, GeneralLinearGroup.coe_inverseTranspose, vecMul_transpose,
    Complex.real_smul, Complex.ofReal_inv]

variable {Φ} in
/-- **The functional equation of mirabolic Eisenstein series.** For `Φ ∈ S(𝔸^ι)`, its self-dual
transform `𝓕 Φ` and every `s`, `E(ᵗg⁻¹, 1 - s, 𝓕 Φ, η⁻¹) = E(g, s, Φ, η)`. -/
theorem mirabolicEisensteinContinuation_inverseTranspose (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η⁻¹ (adelePiFourier K ι Φ) (1 - s)
        (GeneralLinearGroup.inverseTranspose g) =
      mirabolicEisensteinContinuation ν η Φ s g := by
  have hd : (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (coe_ideleNorm_pos _).ne'
  have hχ : (η * normPow K (Fintype.card ι * s))⁻¹ * normPow K (Fintype.card ι) =
      η⁻¹ * normPow K (Fintype.card ι * (1 - s)) := by
    rw [mul_inv η, ← normPow_neg, mul_assoc η⁻¹, ← normPow_add]
    congr 2
    ring
  rw [mirabolicEisensteinContinuation_def ν η, ← adelePiThetaMellin_adelePiFourier ν
    (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ), adelePiFourier_comp_vecMul_eq,
    adelePiThetaMellin_const_mul ν _ fun y ↦ adelePiFourier K ι Φ
      (y ᵥ* (GeneralLinearGroup.inverseTranspose g : Matrix ι ι 𝔸[K])), hχ,
    mirabolicEisensteinContinuation_def, GeneralLinearGroup.det_inverseTranspose, ← mul_assoc]
  congr 1
  rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg, Real.pi_ne_zero.symm]),
    ← Complex.cpow_neg, neg_sub, Complex.cpow_sub _ _ hd, Complex.cpow_one, div_eq_mul_inv]

end Algebra

/-! ### Continuation -/

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {Φ : (ι → 𝔸[K]) → ℂ}

/-- The continued series is the mirabolic Eisenstein series in the range of absolute convergence
`n < σ + n Re s`, where `|η (a)| = |a| ^ σ` and `n = #ι`. -/
theorem mirabolicEisensteinContinuation_eq {η : HeckeCharacter K} {s : ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hs : Fintype.card ι < η.shift + Fintype.card ι * s.re)
    (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s g = mirabolicEisenstein ν η Φ s g := by
  rw [mirabolicEisensteinContinuation_def, mirabolicEisenstein_def,
    integral_mul_adelePiTheta ν (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ) (by simpa using hs)]

/-- For a unitary Hecke character the continued series is the mirabolic Eisenstein series for
`Re s > 1`. -/
theorem mirabolicEisensteinContinuation_eq_of_unitary {η : HeckeCharacter K} {s : ℂ}
    (hη : ∀ c, ‖(η c : ℂ)‖ = 1) (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hs : 1 < s.re)
    (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s g = mirabolicEisenstein ν η Φ s g := by
  cases isEmpty_or_nonempty ι
  · simp [mirabolicEisensteinContinuation_def, mirabolicEisenstein_def,
      adelePiThetaMellin_of_isEmpty, adelePiTheta_of_isEmpty]
  · refine mirabolicEisensteinContinuation_eq ν hΦ ?_ g
    rw [(shift_eq_zero_iff η).2 hη, zero_add]
    exact lt_mul_of_one_lt_right (Nat.cast_pos.2 Fintype.card_pos) hs

/-- The continued mirabolic Eisenstein series is additive in `Φ ∈ S(𝔸^ι)`. -/
theorem mirabolicEisensteinContinuation_add (η : HeckeCharacter K) {Φ' : (ι → 𝔸[K]) → ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (hΦ' : Φ' ∈ adelePiSchwartzBruhat K ι) (s : ℂ)
    (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η (Φ + Φ') s g =
      mirabolicEisensteinContinuation ν η Φ s g + mirabolicEisensteinContinuation ν η Φ' s g := by
  have h := adelePiThetaMellin_add ν (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ)
    (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ') (η * normPow K (Fintype.card ι * s))
  rw [Pi.add_def] at h
  simp only [mirabolicEisensteinContinuation_def, Pi.add_apply, h, mul_add]

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The factor `|a| ^ s` is entire in `s`. -/
private theorem differentiable_ideleNorm_cpow (a : IdeleGroup (𝓞 K) K) :
    Differentiable ℂ fun s : ℂ ↦ (((ideleNorm a : ℝ≥0) : ℝ) : ℂ) ^ s :=
  differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 (coe_ideleNorm_pos a).ne'))

/-- The continued mirabolic Eisenstein series is holomorphic at every `s` for which neither
`η ‖·‖ ^ (n s)` nor `η ‖·‖ ^ (n s - n)` is trivial. -/
theorem differentiableAt_mirabolicEisensteinContinuation {η : HeckeCharacter K} {s : ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (h0 : η * normPow K (Fintype.card ι * s) ≠ 1)
    (h1 : η * normPow K (Fintype.card ι * s - Fintype.card ι) ≠ 1) (g : GL ι 𝔸[K]) :
    DifferentiableAt ℂ (fun s ↦ mirabolicEisensteinContinuation ν η Φ s g) s :=
  (differentiable_ideleNorm_cpow _ s).mul ((differentiableAt_adelePiThetaMellin ν
    (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ) h0 h1).comp s (differentiableAt_id.const_mul _))

/-- **If `η` is nontrivial on the norm-one idele classes, the mirabolic Eisenstein series is
entire.** -/
theorem differentiable_mirabolicEisensteinContinuation {η : HeckeCharacter K}
    (hη : ∃ x : IdeleClassGroup.normOne K, η x ≠ 1) (hΦ : Φ ∈ adelePiSchwartzBruhat K ι)
    (g : GL ι 𝔸[K]) :
    Differentiable ℂ fun s ↦ mirabolicEisensteinContinuation ν η Φ s g := by
  obtain ⟨x, hx⟩ := hη
  have h (t : ℂ) : η * normPow K t ≠ 1 := fun h ↦ hx <| by
    simpa using DFunLike.congr_fun h (x : IdeleClassGroup (𝓞 K) K)
  exact fun s ↦ differentiableAt_mirabolicEisensteinContinuation ν hΦ (h _) (h _) g

/-- **The polar part of mirabolic Eisenstein series.** For `η = ‖·‖ ^ w`, `n = #ι`, and `κ` the
volume `ideleClassNormVolume ν` of the norm-one classes, the difference of `E(g, s)` and
`κ |det g| ^ (s - 1) 𝓕 Φ (0) / (w + n s - n) - κ |det g| ^ s Φ (0) / (w + n s)` is entire. -/
theorem differentiable_mirabolicEisensteinContinuation_sub (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (g : GL ι 𝔸[K]) :
    Differentiable ℂ fun s ↦ mirabolicEisensteinContinuation ν (normPow K w) Φ s g -
      (ideleClassNormVolume ν *
          (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) *
          adelePiFourier K ι Φ 0 / (w + Fintype.card ι * s - Fintype.card ι) -
        ideleClassNormVolume ν * (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
          Φ 0 / (w + Fintype.card ι * s)) := by
  have hd : (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (coe_ideleNorm_pos _).ne'
  have h := (differentiable_ideleNorm_cpow (GeneralLinearGroup.det g)).mul
    ((differentiable_adelePiThetaMellin_sub ν (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ)
      (normPow K w)).comp (differentiable_id.const_mul (Fintype.card ι : ℂ)))
  convert h using 2
  simp only [Pi.mul_apply, Function.comp_apply, id_eq, mirabolicEisensteinContinuation_def,
    ← normPow_add, polarTerm_normPow, adelePiFourier_comp_vecMul_eq, zero_vecMul,
    Complex.cpow_sub _ _ hd, Complex.cpow_one, ← add_sub_assoc]
  ring

/-- **The continued mirabolic Eisenstein series is meromorphic** in `s`. -/
theorem meromorphic_mirabolicEisensteinContinuation (η : HeckeCharacter K)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (g : GL ι 𝔸[K]) :
    Meromorphic fun s ↦ mirabolicEisensteinContinuation ν η Φ s g := by
  by_cases h : ∃ x : IdeleClassGroup.normOne K, η x ≠ 1
  · exact fun s ↦
      ((differentiable_mirabolicEisensteinContinuation ν h hΦ g).analyticAt s).meromorphicAt
  · push Not at h
    obtain ⟨w, rfl⟩ := (forall_apply_normOne_eq_one_iff η).1 h
    have hE : Meromorphic _ := fun s ↦
      ((differentiable_mirabolicEisensteinContinuation_sub ν w hΦ g).analyticAt s).meromorphicAt
    have hd := differentiable_ideleNorm_cpow (GeneralLinearGroup.det g)
    have h1 : Meromorphic _ := fun s ↦ (hd.analyticAt s).meromorphicAt
    have h2 : Meromorphic fun s : ℂ ↦
        (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ (s - 1) := fun s ↦
      ((hd.comp (differentiable_id.sub_const 1)).analyticAt s).meromorphicAt
    refine fun s ↦ ((hE s).add (g := fun s ↦ _ / _ - _ / _) ?_).congr
      (.of_forall fun _ ↦ sub_add_cancel _ _)
    have h1 := h1 s
    have h2 := h2 s
    fun_prop

/-- **The central character of the continued mirabolic Eisenstein series is `η⁻¹`**: for an idele
`z`, `E(z g, s) = η (z)⁻¹ E(g, s)` whenever neither `η ‖·‖ ^ (n s)` nor `η ‖·‖ ^ (n s - n)` is
trivial, that is, away from the possible poles. -/
theorem mirabolicEisensteinContinuation_scalar_mul {η : HeckeCharacter K} {s : ℂ}
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (h0 : η * normPow K (Fintype.card ι * s) ≠ 1)
    (h1 : η * normPow K (Fintype.card ι * s - Fintype.card ι) ≠ 1) (z : IdeleGroup (𝓞 K) K)
    (g : GL ι 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s (GeneralLinearGroup.scalar ι z * g) =
      (η (z : IdeleClassGroup (𝓞 K) K) : ℂ)⁻¹ * mirabolicEisensteinContinuation ν η Φ s g := by
  have h := adelePiThetaMellin_comp_smul ν (comp_vecMul_mem_adelePiSchwartzBruhat g hΦ) z h0
    (by rwa [mul_assoc η, ← normPow_add, ← sub_eq_add_neg])
  have hz : (((ideleNorm z : ℝ≥0) : ℝ) : ℂ) ^ (Fintype.card ι * s) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff]
  have hzg (x : ι → 𝔸[K]) : x ᵥ* ((GeneralLinearGroup.scalar ι z * g : GL ι 𝔸[K]) :
      Matrix ι ι 𝔸[K]) = (z • x) ᵥ* (g : Matrix ι ι 𝔸[K]) := by
    rw [GeneralLinearGroup.coe_scalar_mul, vecMul_smul, Units.smul_def, smul_vecMul]
  simp only [mirabolicEisensteinContinuation_def, GeneralLinearGroup.ideleNorm_det_mul_cpow,
    GeneralLinearGroup.ideleNorm_det_scalar_cpow, hzg, h]
  rw [mul_apply, Units.val_mul, normPow_apply, ideleClassNorm_mk]
  field_simp

/-! ### Residues -/

section Residue

/-- If `F = H + C / (n (s - a))` with `H` and `C` continuous at `a`, then `(s - a) F s` tends to
`C a / n` as `s → a`. -/
private theorem tendsto_sub_mul_of_eq_add_div {F H C : ℂ → ℂ} {a n : ℂ} (hH : ContinuousAt H a)
    (hC : ContinuousAt C a) (h : ∀ s, F s = H s + C s / (n * (s - a))) :
    Tendsto (fun s ↦ (s - a) * F s) (𝓝[≠] a) (𝓝 (C a / n)) := by
  have hlim : ContinuousAt (fun s ↦ (s - a) * H s + C s / n) a := by fun_prop
  have h0 : (a - a) * H a + C a / n = C a / n := by ring
  refine h0 ▸ (hlim.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - a ≠ 0 := sub_ne_zero.2 hs
  rw [h, mul_add]
  congr 1
  rw [mul_comm n, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hs']

/-- **The residue at `s = -w / n`** of the mirabolic Eisenstein series for `η = ‖·‖ ^ w`, with
`n = #ι` and `κ = ideleClassNormVolume ν`, is `-κ |det g| ^ (-w / n) Φ (0) / n`. For `η = 1` the
pole is at `0` and the residue is `-κ Φ (0) / n`. -/
theorem tendsto_mul_mirabolicEisensteinContinuation_neg_div (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (g : GL ι 𝔸[K]) :
    Tendsto (fun s ↦ (s - -w / Fintype.card ι) *
        mirabolicEisensteinContinuation ν (normPow K w) Φ s g) (𝓝[≠] (-w / Fintype.card ι))
      (𝓝 (-(ideleClassNormVolume ν *
        (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ (-w / Fintype.card ι) * Φ 0 /
          Fintype.card ι))) := by
  cases isEmpty_or_nonempty ι
  · simp [mirabolicEisensteinContinuation_def, adelePiThetaMellin_of_isEmpty]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hE := (differentiable_mirabolicEisensteinContinuation_sub ν w hΦ g).continuous
  have hd := (differentiable_ideleNorm_cpow (GeneralLinearGroup.det g)).continuous
  set a := (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ)
  set n : ℂ := (Fintype.card ι : ℂ)
  have hw (s : ℂ) : w + n * s = n * (s - -w / n) := by field_simp; ring
  rw [← neg_div]
  refine tendsto_sub_mul_of_eq_add_div (H := fun s ↦ _ + ideleClassNormVolume ν * a ^ (s - 1) *
      adelePiFourier K ι Φ 0 / (w + n * s - n))
    (C := fun s ↦ -(ideleClassNormVolume ν * a ^ s * Φ 0)) (hE.continuousAt.add ?_) (by fun_prop)
    fun s ↦ ?_
  · refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa [hw] using hn
  · rw [← hw]
    ring

/-- **The residue at `s = 1 - w / n`** of the mirabolic Eisenstein series for `η = ‖·‖ ^ w`, with
`n = #ι` and `κ = ideleClassNormVolume ν`, is `κ |det g| ^ (-w / n) 𝓕 Φ (0) / n`. For `η = 1` the
pole is at `1` and the residue is `κ 𝓕 Φ (0) / n`. -/
theorem tendsto_mul_mirabolicEisensteinContinuation_one_sub_div (w : ℂ)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (g : GL ι 𝔸[K]) :
    Tendsto (fun s ↦ (s - (1 - w / Fintype.card ι)) *
        mirabolicEisensteinContinuation ν (normPow K w) Φ s g) (𝓝[≠] (1 - w / Fintype.card ι))
      (𝓝 (ideleClassNormVolume ν *
        (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ (-w / Fintype.card ι) *
          adelePiFourier K ι Φ 0 / Fintype.card ι)) := by
  cases isEmpty_or_nonempty ι
  · simp [mirabolicEisensteinContinuation_def, adelePiThetaMellin_of_isEmpty]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hE := (differentiable_mirabolicEisensteinContinuation_sub ν w hΦ g).continuous
  have hd := (differentiable_ideleNorm_cpow (GeneralLinearGroup.det g)).continuous
  set a := (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ)
  set n : ℂ := (Fintype.card ι : ℂ)
  have hw (s : ℂ) : w + n * s - n = n * (s - (1 - w / n)) := by field_simp; ring
  have hw' : w + n * (1 - w / n) = n := by field_simp; ring
  have h1 : -w / n = 1 - w / n - 1 := by ring
  rw [h1]
  refine tendsto_sub_mul_of_eq_add_div (H := fun s ↦ _ -
      ideleClassNormVolume ν * a ^ s * Φ 0 / (w + n * s))
    (C := fun s ↦ ideleClassNormVolume ν * a ^ (s - 1) * adelePiFourier K ι Φ 0)
    (hE.continuousAt.sub ?_) (by fun_prop) fun s ↦ ?_
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (hw'.symm ▸ hn)
  · rw [← hw]
    ring

end Residue

end TauCeti.GlobalNumberFields
