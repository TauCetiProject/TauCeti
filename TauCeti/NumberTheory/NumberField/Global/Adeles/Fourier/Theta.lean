/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Dilation
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

/-!
# Dilated Poisson summation and the adelic theta function

Let `K` be a number field, `f ∈ S(𝔸_K)` an adelic Schwartz–Bruhat function and
`𝓕 f (y) = ∫ ψ (-x y) f (x) dμ_𝔸 (x)` its Fourier transform for the standard character and the
normalized Haar measure `μ_𝔸`. For an idele `a` with idele norm `‖a‖`, this file proves the
**dilated Poisson summation formula**

`∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ |d_K|^(-1/2) ∑_{ξ ∈ K} 𝓕 f (a⁻¹ ξ)`

(`tsum_comp_mul_algebraMap`), which in the self-dual normalization `f̂ = |d_K|^(-1/2) 𝓕 f`
reads `∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ ∑_{ξ ∈ K} f̂ (a⁻¹ ξ)`. It is Poisson summation
(`tsum_adeleFourier_algebraMap`) for the dilated function `f (a ·)`, whose transform is
`‖a‖⁻¹ 𝓕 f (a⁻¹ ·)` (`adeleFourier_comp_mul`).

The **adelic theta function** `θ_f (a) = ∑_{ξ ∈ K^×} f (a ξ)` depends only on the idele class
of `a` (`adelicTheta`). Splitting off the term `ξ = 0` on both sides of the dilated formula gives
the **adelic Riemann–Roch theorem**

`θ_f (c) = ‖c‖⁻¹ |d_K|^(-1/2) (θ_{𝓕 f} (c⁻¹) + 𝓕 f (0)) - f (0)`

for every idele class `c` (`adelicTheta_riemannRoch`), that is
`θ_f (c) = ‖c‖⁻¹ θ_{f̂} (c⁻¹) + ‖c‖⁻¹ f̂ (0) - f (0)` for the self-dual transform
(`adelicTheta_riemannRoch_selfDual`).

## Main definitions

* `TauCeti.GlobalNumberFields.adelicTheta`: the theta function `θ_f (c) = ∑_{ξ ∈ K^×} f (a ξ)`
  of a function `f` on `𝔸_K`, on the idele class group, for any representative `a` of `c`.

## Main results

* `TauCeti.GlobalNumberFields.tsum_comp_mul_algebraMap`: dilated Poisson summation for the
  normalized measure.
* `TauCeti.GlobalNumberFields.tsum_comp_mul_algebraMap_eq_inv_ideleNorm_mul_tsum`: the same in
  the self-dual normalization.
* `TauCeti.GlobalNumberFields.adelicTheta_riemannRoch`: the adelic Riemann–Roch theorem for the
  normalized measure.
* `TauCeti.GlobalNumberFields.adelicTheta_riemannRoch_selfDual`: the same in the self-dual
  normalization.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2 (Theorem 4.2.1).
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
* The theta function and the Riemann–Roch identity follow `adelicTheta` and
  `adelicTheta_riemannRoch` (Definition 2.2.3.1 and Theorem 2.2.3.2 of the formalised text) in the
  Riemann–Masullo formalisation, https://github.com/mccorvie/riemann-masullo,
  `Ch02_AdelicTheta/Sec2a.lean`, which works on Bruhat's intrinsic Schwartz–Bruhat space with the
  additive Tamagawa measure.
-/

public section
noncomputable section

open NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Dilated Poisson summation -/

/-- For `f ∈ S(𝔸_K)` and an idele `a`, the function `ξ ↦ f (a ξ)` is summable over `K`. -/
theorem summable_comp_mul_algebraMap (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    Summable fun ξ : K ↦ f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) :=
  summable_algebraMap_of_mem_adeleSchwartzBruhat (comp_mul_mem_adeleSchwartzBruhat a hf)

/-- For `f ∈ S(𝔸_K)` and an idele `a`, the function `ξ ↦ 𝓕 f (a ξ)` is summable over `K`. -/
theorem summable_adeleFourier_mul_algebraMap (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    Summable fun ξ : K ↦ adeleFourier K f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  have h := summable_adeleFourier_algebraMap (comp_mul_mem_adeleSchwartzBruhat a⁻¹ hf)
  simp only [adeleFourier_comp_mul, inv_inv, Complex.real_smul] at h
  refine (summable_mul_left_iff ?_).1 h
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (NNReal.coe_ne_zero.2 (Units.ne_zero _)))

/-- **Dilated Poisson summation on the adeles.** For `f ∈ S(𝔸_K)`, its transform `𝓕 f` for the
normalized measure and an idele `a` with idele norm `‖a‖`,
`∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ |d_K|^(-1/2) ∑_{ξ ∈ K} 𝓕 f (a⁻¹ ξ)`; both series converge
(`summable_comp_mul_algebraMap`, `summable_adeleFourier_mul_algebraMap`). -/
theorem tsum_comp_mul_algebraMap (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' ξ : K, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) =
      (((ideleNorm a : ℝ≥0) : ℝ) : ℂ)⁻¹ * (√|(discr K : ℝ)| : ℂ)⁻¹ *
        ∑' ξ : K, adeleFourier K f ((↑a⁻¹ : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  have h := tsum_adeleFourier_algebraMap (comp_mul_mem_adeleSchwartzBruhat a hf)
  simp only [adeleFourier_comp_mul, Complex.real_smul, Complex.ofReal_inv, tsum_mul_left] at h
  have hd : (√|(discr K : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero K)))
  rw [mul_comm _ (√|(discr K : ℝ)| : ℂ)⁻¹, mul_assoc, h, inv_mul_cancel_left₀ hd]

/-- **Dilated Poisson summation in the self-dual normalization.** For the self-dual measure
`|d_K|^(-1/2) μ_𝔸` the transform is `f̂ = |d_K|^(-1/2) 𝓕 f`, and for an idele `a`,
`∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ ∑_{ξ ∈ K} f̂ (a⁻¹ ξ)`. -/
theorem tsum_comp_mul_algebraMap_eq_inv_ideleNorm_mul_tsum (a : IdeleGroup (𝓞 K) K)
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' ξ : K, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) =
      (((ideleNorm a : ℝ≥0) : ℝ) : ℂ)⁻¹ *
        ∑' ξ : K, (√|(discr K : ℝ)| : ℂ)⁻¹ *
          adeleFourier K f ((↑a⁻¹ : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  rw [tsum_comp_mul_algebraMap a hf, tsum_mul_left, mul_assoc]

/-! ### The adelic theta function -/

/-- Multiplying the argument by a principal idele permutes the nonzero elements of `K`, so the
sum over `K^×` of `f (a ξ)` depends only on the idele class of `a`. -/
private theorem tsum_units_comp_mul_eq_of_leftRel (f : 𝔸[K] → ℂ) {a b : IdeleGroup (𝓞 K) K}
    (h : a⁻¹ * b ∈ IdeleGroup.principalSubgroup (𝓞 K) K) :
    ∑' ξ : Kˣ, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) =
      ∑' ξ : Kˣ, f ((b : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  obtain ⟨γ, hγ⟩ := h
  have hb : b = a * IdeleGroup.unitEmbedding (𝓞 K) K γ := by
    rw [hγ, mul_inv_cancel_left]
  rw [← (Equiv.mulLeft γ).tsum_eq]
  refine tsum_congr fun ξ ↦ ?_
  rw [hb, Equiv.coe_mulLeft, Units.val_mul, Units.val_mul, IdeleGroup.val_unitEmbedding_apply,
    map_mul, mul_assoc]

variable (K) in
/-- **The adelic theta function** of a function `f` on `𝔸_K`: on the class of an idele `a`,
`θ_f (a) = ∑_{ξ ∈ K^×} f (a ξ)` (`adelicTheta_mk`). It is well defined on the idele class group
because multiplication by `γ ∈ K^×` permutes `K^×`. -/
def adelicTheta (f : 𝔸[K] → ℂ) : IdeleClassGroup (𝓞 K) K → ℂ :=
  Quotient.lift (fun a : IdeleGroup (𝓞 K) K ↦ ∑' ξ : Kˣ, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ))
    fun _ _ h ↦ tsum_units_comp_mul_eq_of_leftRel f (QuotientGroup.leftRel_apply.1 h)

/-- The adelic theta function at the class of an idele `a` is `∑_{ξ ∈ K^×} f (a ξ)`. -/
@[simp]
theorem adelicTheta_mk (f : 𝔸[K] → ℂ) (a : IdeleGroup (𝓞 K) K) :
    adelicTheta K f a = ∑' ξ : Kˣ, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) :=
  (rfl)

/-- The adelic theta function is homogeneous: `θ_{r f} = r θ_f`. -/
theorem adelicTheta_const_mul (r : ℂ) (f : 𝔸[K] → ℂ) (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K (fun x ↦ r * f x) c = r * adelicTheta K f c := by
  induction c using QuotientGroup.induction_on with
  | H a => simp only [adelicTheta_mk, tsum_mul_left]

omit [NumberField K] in
/-- A summable series over `K` is its term at `0` plus the series over `K^×`. -/
private theorem tsum_eq_add_tsum_units {g : K → ℂ} (hg : Summable g) :
    ∑' x : K, g x = g 0 + ∑' u : Kˣ, g u := by
  classical
  rw [hg.tsum_eq_add_tsum_ite 0]
  congr 1
  have h : (fun u : Kˣ ↦ g u) = fun u : Kˣ ↦ (fun x ↦ if x = 0 then 0 else g x) (u : K) := by
    ext u
    simp [u.ne_zero]
  rw [h]
  refine (Units.val_injective.tsum_eq (f := fun x ↦ if x = 0 then 0 else g x) ?_).symm
  intro x hx
  exact ⟨Units.mk0 x fun h0 ↦ hx (by simp [h0]), rfl⟩

/-- For `f ∈ S(𝔸_K)` and an idele `a`, `∑_{ξ ∈ K} f (a ξ) = f (0) + θ_f (a)`. -/
theorem tsum_comp_mul_algebraMap_eq_add_adelicTheta (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' ξ : K, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) = f 0 + adelicTheta K f a := by
  rw [tsum_eq_add_tsum_units (summable_comp_mul_algebraMap a hf), map_zero, mul_zero,
    adelicTheta_mk]

/-- **The adelic Riemann–Roch theorem.** For `f ∈ S(𝔸_K)`, its transform `𝓕 f` for the
normalized measure and an idele class `c` with idele norm `‖c‖`,
`θ_f (c) = ‖c‖⁻¹ |d_K|^(-1/2) (θ_{𝓕 f} (c⁻¹) + 𝓕 f (0)) - f (0)`. -/
theorem adelicTheta_riemannRoch {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K f c =
      (((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ)⁻¹ * (√|(discr K : ℝ)| : ℂ)⁻¹ *
        (adelicTheta K (adeleFourier K f) c⁻¹ + adeleFourier K f 0) - f 0 := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    have h := tsum_comp_mul_algebraMap a hf
    rw [tsum_comp_mul_algebraMap_eq_add_adelicTheta a hf,
      tsum_eq_add_tsum_units (summable_adeleFourier_mul_algebraMap a⁻¹ hf), map_zero, mul_zero]
      at h
    rw [← adelicTheta_mk] at h
    rw [ideleClassNorm_mk, ← QuotientGroup.mk_inv, add_comm (adelicTheta _ _ _), ← h,
      add_sub_cancel_left]

/-- **The adelic Riemann–Roch theorem in the self-dual normalization.** For the self-dual
measure `|d_K|^(-1/2) μ_𝔸` the transform is `f̂ = |d_K|^(-1/2) 𝓕 f`, and for `f ∈ S(𝔸_K)` and an
idele class `c`, `θ_f (c) = ‖c‖⁻¹ θ_{f̂} (c⁻¹) + ‖c‖⁻¹ f̂ (0) - f (0)`. -/
theorem adelicTheta_riemannRoch_selfDual {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K f c =
      (((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ)⁻¹ *
          adelicTheta K (fun x ↦ (√|(discr K : ℝ)| : ℂ)⁻¹ * adeleFourier K f x) c⁻¹ +
        (((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ)⁻¹ *
          ((√|(discr K : ℝ)| : ℂ)⁻¹ * adeleFourier K f 0) - f 0 := by
  rw [adelicTheta_riemannRoch hf, adelicTheta_const_mul, mul_assoc, mul_add, mul_add]

end TauCeti.GlobalNumberFields
