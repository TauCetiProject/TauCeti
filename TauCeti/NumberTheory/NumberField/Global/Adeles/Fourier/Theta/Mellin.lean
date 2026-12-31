/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Pi
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PolarTerm
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Radial
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# The continued Mellin transform of a theta function on `𝔸_K^ι`

Let `K` be a number field with adeles `𝔸`, `ι` a finite type with `n` elements, `f ∈ S(𝔸^ι)` and
`ν` a Haar measure on the idele class group. For a Hecke character `χ` with `|χ (c)| = ‖c‖ ^ σ` and
`σ > n`, the Mellin integral `∫ χ (c) θ_f (c) dν(c)` of the theta function `θ_f = adelePiTheta K f`
converges absolutely. This file continues it to all `χ`, by Riemann's method.

The part of the integral over `‖c‖ ≥ 1` converges for every `χ`, and is an entire function of `s`
along the family `χ ‖·‖ ^ s` (`adelePiThetaMellinTail`,
`differentiable_adelePiThetaMellinTail`). On `‖c‖ < 1` the Riemann–Roch theorem
`θ_f (c) = ‖c‖ ^ (-n) (𝓕 f (0) + θ_{𝓕 f} (c⁻¹)) - f (0)` and the substitution `c ↦ c⁻¹` give the
same kind of integral for the transform `𝓕 f`, and two integrals of characters over `‖c‖ < 1`, which
are the polar terms of `HeckeCharacter.polarTerm`. The resulting expression

`Λ(f, χ) = T(f, χ) + T(𝓕 f, χ⁻¹ ‖·‖ ^ n) + 𝓕 f (0) P(χ ‖·‖ ^ (-n)) - f (0) P(χ)`,

with `T` the integral over `‖c‖ ≥ 1` and `P` the polar term, is defined for every `χ`
(`adelePiThetaMellin`). It satisfies `Λ(𝓕 f, χ⁻¹ ‖·‖ ^ n) = Λ(f, χ)`.

## Main definitions

* `TauCeti.GlobalNumberFields.adelePiThetaMellinTail`: the integral over `‖c‖ ≥ 1`.
* `TauCeti.GlobalNumberFields.adelePiThetaMellin`: the continued Mellin transform `Λ(f, χ)`.

## Main results

* `TauCeti.GlobalNumberFields.integral_mul_adelePiTheta`: `Λ(f, χ) = ∫ χ θ_f dν` for `σ > n`.
* `TauCeti.GlobalNumberFields.adelePiThetaMellin_adelePiFourier`: the functional equation.
* `TauCeti.GlobalNumberFields.differentiable_adelePiThetaMellin_sub`: along `χ ‖·‖ ^ s`, the
  difference of `Λ` and its polar terms is entire.
* `TauCeti.GlobalNumberFields.meromorphic_adelePiThetaMellin`,
  `TauCeti.GlobalNumberFields.differentiableAt_adelePiThetaMellin`: `Λ(f, χ ‖·‖ ^ s)` is
  meromorphic in `s`, and holomorphic where neither `χ ‖·‖ ^ s` nor `χ ‖·‖ ^ (s - n)` is trivial.
* `TauCeti.GlobalNumberFields.adelePiThetaMellin_comp_neg`,
  `TauCeti.GlobalNumberFields.adelePiThetaMellin_comp_vecMul_map`,
  `TauCeti.GlobalNumberFields.adelePiThetaMellin_comp_smul`: the effect on `Λ` of `-1`, of
  `GL_ι(K)` and of a scaling by an idele.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.4 (Theorem 4.4.1), for `n = 1`.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

noncomputable section

open MeasureTheory NumberField Filter
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

open HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
  [MeasurableSpace (IdeleClassGroup (𝓞 K) K)]

/-! ### The part of the integral over `‖c‖ ≥ 1` -/

/-- The part `∫_{‖c‖ ≥ 1} χ (c) θ_f (c) dν(c)` of the Mellin integral of the theta function of `f`.
For `f ∈ S(𝔸^ι)` it converges for every Hecke character `χ` (`integrableOn_mul_adelePiTheta`). -/
def adelePiThetaMellinTail (ν : Measure (IdeleClassGroup (𝓞 K) K)) (f : (ι → 𝔸[K]) → ℂ)
    (χ : HeckeCharacter K) : ℂ :=
  ∫ c in {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}, (χ c : ℂ) * adelePiTheta K f c ∂ν

theorem adelePiThetaMellinTail_def (ν : Measure (IdeleClassGroup (𝓞 K) K)) (f : (ι → 𝔸[K]) → ℂ)
    (χ : HeckeCharacter K) :
    adelePiThetaMellinTail ν f χ =
      ∫ c in {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}, (χ c : ℂ) * adelePiTheta K f c ∂ν :=
  (rfl)

/-- The integral over `‖c‖ ≥ 1` is homogeneous in `f`. -/
theorem adelePiThetaMellinTail_const_mul (ν : Measure (IdeleClassGroup (𝓞 K) K)) (r : ℂ)
    (f : (ι → 𝔸[K]) → ℂ) (χ : HeckeCharacter K) :
    adelePiThetaMellinTail ν (fun x ↦ r * f x) χ = r * adelePiThetaMellinTail ν f χ := by
  simp only [adelePiThetaMellinTail, adelePiTheta_const_mul, mul_left_comm _ r, integral_const_mul]

section Tail

variable [Fintype ι] [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {f : (ι → 𝔸[K]) → ℂ}

private theorem measurableSet_one_le_ideleClassNorm :
    MeasurableSet {c : IdeleClassGroup (𝓞 K) K | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)} :=
  measurableSet_le measurable_const continuous_coe_ideleClassNorm.measurable

/-- For `f ∈ S(𝔸^ι)` and every Hecke character `χ`, the function `χ θ_f` is integrable over the
idele classes of norm at least one. -/
theorem integrableOn_mul_adelePiTheta (hf : f ∈ adelePiSchwartzBruhat K ι) (χ : HeckeCharacter K) :
    IntegrableOn (fun c ↦ (χ c : ℂ) * adelePiTheta K f c)
      {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)} ν := by
  -- on `‖c‖ ≥ 1` the integrand is dominated by its product with a large power of `‖c‖`
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ Fintype.card ι < χ.shift + t :=
    ⟨|(Fintype.card ι : ℝ) - χ.shift| + 1, by positivity, by
      linarith [le_abs_self ((Fintype.card ι : ℝ) - χ.shift)]⟩
  have h := integrable_mul_adelePiTheta hf ν (χ := χ * normPow K t) (by simpa using ht)
  refine Integrable.mono h.integrableOn ((Units.continuous_val.comp χ.continuous).mul
    (continuous_adelePiTheta hf)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_one_le_ideleClassNorm).2 (.of_forall fun c hc ↦ ?_))
  rw [norm_mul, norm_mul, norm_apply_eq_rpow_shift, norm_apply_eq_rpow_shift]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hc (by simpa using ht0))
    (norm_nonneg _)

/-- The integral over `‖c‖ ≥ 1` is an entire function of `s` along each family `χ ‖·‖ ^ s`. -/
theorem differentiable_adelePiThetaMellinTail (hf : f ∈ adelePiSchwartzBruhat K ι)
    (χ : HeckeCharacter K) :
    Differentiable ℂ fun s ↦ adelePiThetaMellinTail ν f (χ * normPow K s) := by
  have heq (s : ℂ) (c : IdeleClassGroup (𝓞 K) K) :
      ((χ * normPow K s) c : ℂ) * adelePiTheta K f c =
        (χ c : ℂ) * adelePiTheta K f c * (((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ) ^ s := by
    rw [mul_apply, Units.val_mul, normPow_apply, mul_right_comm]
  have hint (σ : ℝ) : Integrable (fun c ↦ (χ c : ℂ) * adelePiTheta K f c *
      ((((ideleClassNorm c : ℝ≥0) : ℝ) ^ σ : ℝ) : ℂ))
      (ν.restrict {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}) := by
    simpa only [IntegrableOn, heq, ← Complex.ofReal_cpow (coe_ideleClassNorm_pos _).le] using
      integrableOn_mul_adelePiTheta ν hf (χ * normPow K σ)
  simp only [adelePiThetaMellinTail, heq]
  exact (integrable_and_differentiable_integral_mul_cpow coe_ideleClassNorm_pos
    (Frequently.of_forall hint) (Frequently.of_forall hint)).2

/-- The integral over `‖c‖ ≥ 1` is additive in `f ∈ S(𝔸^ι)`. -/
theorem adelePiThetaMellinTail_add {g : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (hg : g ∈ adelePiSchwartzBruhat K ι) (χ : HeckeCharacter K) :
    adelePiThetaMellinTail ν (f + g) χ =
      adelePiThetaMellinTail ν f χ + adelePiThetaMellinTail ν g χ := by
  simp only [adelePiThetaMellinTail, adelePiTheta_add hf hg, Pi.add_apply, mul_add]
  exact integral_add (integrableOn_mul_adelePiTheta ν hf χ) (integrableOn_mul_adelePiTheta ν hg χ)

end Tail

/-! ### The continued Mellin transform -/

variable [Fintype ι]

/-- **The continued Mellin transform `Λ(f, χ)`** of the theta function of `f` on `𝔸^ι`, for a
measure `ν` on the idele class group and a Hecke character `χ`. For `f ∈ S(𝔸^ι)` and `χ` of shift
greater than `n = #ι` it is the convergent integral `∫ χ θ_f dν` (`integral_mul_adelePiTheta`). The
only possible poles are `χ = 1` and `χ = ‖·‖ ^ n`, where the value has no meaning. -/
def adelePiThetaMellin (ν : Measure (IdeleClassGroup (𝓞 K) K)) (f : (ι → 𝔸[K]) → ℂ)
    (χ : HeckeCharacter K) : ℂ :=
  adelePiThetaMellinTail ν f χ +
    adelePiThetaMellinTail ν (adelePiFourier K ι f) (χ⁻¹ * normPow K (Fintype.card ι)) +
    (adelePiFourier K ι f 0 * polarTerm ν (χ * normPow K (-Fintype.card ι)) -
      f 0 * polarTerm ν χ)

theorem adelePiThetaMellin_def (ν : Measure (IdeleClassGroup (𝓞 K) K)) (f : (ι → 𝔸[K]) → ℂ)
    (χ : HeckeCharacter K) :
    adelePiThetaMellin ν f χ = adelePiThetaMellinTail ν f χ +
      adelePiThetaMellinTail ν (adelePiFourier K ι f) (χ⁻¹ * normPow K (Fintype.card ι)) +
      (adelePiFourier K ι f 0 * polarTerm ν (χ * normPow K (-Fintype.card ι)) -
        f 0 * polarTerm ν χ) :=
  (rfl)

/-- The continued Mellin transform is homogeneous in `f`. -/
theorem adelePiThetaMellin_const_mul (ν : Measure (IdeleClassGroup (𝓞 K) K)) (r : ℂ)
    (f : (ι → 𝔸[K]) → ℂ) (χ : HeckeCharacter K) :
    adelePiThetaMellin ν (fun x ↦ r * f x) χ = r * adelePiThetaMellin ν f χ := by
  have h : adelePiFourier K ι (fun x ↦ r * f x) = fun y ↦ r * adelePiFourier K ι f y :=
    adelePiFourier_smul r f
  simp only [adelePiThetaMellin, h, adelePiThetaMellinTail_const_mul]
  ring

/-- For empty `ι` the continued Mellin transform is `0`: the two polar terms cancel. -/
theorem adelePiThetaMellin_of_isEmpty [IsEmpty ι] (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (f : (ι → 𝔸[K]) → ℂ) (χ : HeckeCharacter K) : adelePiThetaMellin ν f χ = 0 := by
  simp [adelePiThetaMellin, adelePiThetaMellinTail, adelePiFourier_of_isEmpty,
    adelePiTheta_of_isEmpty, mul_one χ]

section Haar

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {f : (ι → 𝔸[K]) → ℂ}

/-- The continued Mellin transform is additive in `f ∈ S(𝔸^ι)`. -/
theorem adelePiThetaMellin_add {g : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (hg : g ∈ adelePiSchwartzBruhat K ι) (χ : HeckeCharacter K) :
    adelePiThetaMellin ν (f + g) χ = adelePiThetaMellin ν f χ + adelePiThetaMellin ν g χ := by
  simp only [adelePiThetaMellin, adelePiThetaMellinTail_add ν hf hg,
    adelePiFourier_add (integrable_of_mem_adelePiSchwartzBruhat hf)
      (integrable_of_mem_adelePiSchwartzBruhat hg),
    adelePiThetaMellinTail_add ν (adelePiFourier_mem_adelePiSchwartzBruhat hf)
      (adelePiFourier_mem_adelePiSchwartzBruhat hg), Pi.add_apply]
  ring

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- **The functional equation of the Mellin transform of a theta function**: for `f ∈ S(𝔸^ι)`, its
self-dual transform `𝓕 f`, `n = #ι` and every Hecke character `χ`,
`Λ(𝓕 f, χ⁻¹ ‖·‖ ^ n) = Λ(f, χ)`. -/
theorem adelePiThetaMellin_adelePiFourier (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (hf : f ∈ adelePiSchwartzBruhat K ι) (χ : HeckeCharacter K) :
    adelePiThetaMellin ν (adelePiFourier K ι f) (χ⁻¹ * normPow K (Fintype.card ι)) =
      adelePiThetaMellin ν f χ := by
  have hff : adelePiFourier K ι (adelePiFourier K ι f) = fun x ↦ f (-x) :=
    funext (adelePiFourier_adelePiFourier hf)
  have h1 : (χ⁻¹ * normPow K (Fintype.card ι))⁻¹ * normPow K (Fintype.card ι) = χ := by
    rw [mul_inv χ⁻¹, inv_inv χ, inv_mul_cancel_right χ]
  have h2 : χ⁻¹ * normPow K (Fintype.card ι) * normPow K (-Fintype.card ι) = χ⁻¹ := by
    rw [normPow_neg, mul_inv_cancel_right χ⁻¹]
  have h3 : χ⁻¹ * normPow K (Fintype.card ι) = (χ * normPow K (-Fintype.card ι))⁻¹ := by
    rw [mul_inv χ, normPow_neg, inv_inv (normPow K _)]
  have hneg : adelePiThetaMellinTail ν (fun x ↦ f (-x)) χ = adelePiThetaMellinTail ν f χ := by
    simp only [adelePiThetaMellinTail, adelePiTheta_comp_neg]
  rw [adelePiThetaMellin, adelePiThetaMellin, h1, h2, hff, hneg, h3, polarTerm_inv, polarTerm_inv]
  simp only [neg_zero]
  ring

/-- Inversion carries the integral over `‖c‖ < 1` to that over `‖c‖ ≥ 1`. -/
private theorem setIntegral_lt_one_comp_inv (F : IdeleClassGroup (𝓞 K) K → ℂ) :
    ∫ c in {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}ᶜ, F c⁻¹ ∂ν =
      ∫ c in {c | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}, F c ∂ν := by
  have : ν.Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hpre : {c : IdeleClassGroup (𝓞 K) K | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}ᶜ =
      Inv.inv ⁻¹' {c | 1 < ((ideleClassNorm c : ℝ≥0) : ℝ)} := by
    ext c
    simp
  rw [hpre, (Measure.measurePreserving_inv ν).setIntegral_preimage_emb
    (MeasurableEquiv.inv (IdeleClassGroup (𝓞 K) K)).measurableEmbedding]
  -- the two sets differ by the null set of norm-one classes
  refine setIntegral_congr_set ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_normOne ν)] with c hc
  have hc1 : (1 : ℝ) ≠ ((ideleClassNorm c : ℝ≥0) : ℝ) := fun h ↦
    hc (IdeleClassGroup.mem_normOne_iff.2 (Units.ext (NNReal.coe_injective h.symm)))
  exact ⟨fun h ↦ le_of_lt h, fun h ↦ lt_of_le_of_ne h hc1⟩

/-- **In the range of absolute convergence `Λ(f, χ)` is the Mellin integral of the theta function**:
for `f ∈ S(𝔸^ι)` and `χ` of shift greater than `n = #ι`, `∫ χ θ_f dν = Λ(f, χ)`. -/
theorem integral_mul_adelePiTheta (hf : f ∈ adelePiSchwartzBruhat K ι) {χ : HeckeCharacter K}
    (hχ : Fintype.card ι < χ.shift) :
    ∫ c, (χ c : ℂ) * adelePiTheta K f c ∂ν = adelePiThetaMellin ν f χ := by
  set n : ℕ := Fintype.card ι
  set U := {c : IdeleClassGroup (𝓞 K) K | 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)}
  have hU : MeasurableSet U := measurableSet_one_le_ideleClassNorm
  have hUc : Uᶜ = {c | ((ideleClassNorm c : ℝ≥0) : ℝ) < 1} := by ext; simp [U]
  let G (c : IdeleClassGroup (𝓞 K) K) : ℂ :=
    ((χ⁻¹ * normPow K n) c : ℂ) * adelePiTheta K (adelePiFourier K ι f) c
  have hint := integrable_mul_adelePiTheta hf ν hχ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 0 < χ.shift := hn.trans_lt hχ
  have h2 : 0 < (χ * normPow K (-n)).shift := by simpa using hχ
  have i1 := (integrableOn_setOf_ideleClassNorm_lt_one ν h1).const_mul (f 0)
  have i2 := (integrableOn_setOf_ideleClassNorm_lt_one ν h2).const_mul (adelePiFourier K ι f 0)
  have hG (c : IdeleClassGroup (𝓞 K) K) : (χ c : ℂ) * adelePiTheta K f c = G c⁻¹ +
      (adelePiFourier K ι f 0 * ((χ * normPow K (-n)) c : ℂ) - f 0 * (χ c : ℂ)) := by
    have hinv : ((χ⁻¹ * normPow K n) c⁻¹ : ℂˣ) = (χ * normPow K (-n)) c := by
      rw [map_inv, normPow_neg]
      simp [mul_comm]
    simp only [G, hinv]
    rw [adelePiTheta_riemannRoch hf, mul_apply, Units.val_mul, normPow_apply,
      Complex.cpow_neg, Complex.cpow_natCast]
    ring
  rw [← hUc] at i1 i2
  have i3 : IntegrableOn (fun c ↦ G c⁻¹) Uᶜ ν :=
    (hint.integrableOn.sub (i2.sub i1)).congr (.of_forall fun c ↦ by
      simp only [Pi.sub_apply, hG]; ring)
  rw [← integral_add_compl hU hint, adelePiThetaMellin, adelePiThetaMellinTail, add_assoc]
  congr 1
  simp only [hG]
  rw [integral_add i3 (by exact i2.sub i1), integral_sub i2 i1, integral_const_mul,
    integral_const_mul, setIntegral_lt_one_comp_inv, hUc, setIntegral_ideleClassNorm_lt_one ν h1,
    setIntegral_ideleClassNorm_lt_one ν h2]
  -- the integral of `G` over `‖c‖ ≥ 1` is the tail for `𝓕 f` by definition
  rfl

/-! ### Dependence on the character -/

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
private theorem mul_normPow_inv_mul (χ : HeckeCharacter K) (s t : ℂ) :
    (χ * normPow K s)⁻¹ * normPow K t = χ⁻¹ * normPow K t * normPow K (-s) := by
  rw [mul_inv χ, normPow_neg, mul_right_comm χ⁻¹]

/-- **The polar part of the Mellin transform.** Along the family `χ ‖·‖ ^ s`, the function `Λ` minus
its two polar terms is entire in `s`. -/
theorem differentiable_adelePiThetaMellin_sub (hf : f ∈ adelePiSchwartzBruhat K ι)
    (χ : HeckeCharacter K) :
    Differentiable ℂ fun s ↦ adelePiThetaMellin ν f (χ * normPow K s) -
      (adelePiFourier K ι f 0 * polarTerm ν (χ * normPow K (s - Fintype.card ι)) -
        f 0 * polarTerm ν (χ * normPow K s)) := by
  have h := (differentiable_adelePiThetaMellinTail ν hf χ).add
    ((differentiable_adelePiThetaMellinTail ν (adelePiFourier_mem_adelePiSchwartzBruhat hf)
      (χ⁻¹ * normPow K (Fintype.card ι))).comp differentiable_neg)
  convert h using 2 with s
  rw [adelePiThetaMellin, mul_normPow_inv_mul, mul_assoc χ, ← normPow_add, ← sub_eq_add_neg,
    add_sub_cancel_right]
  -- only the composition with negation is left to evaluate
  rfl

/-- `Λ(f, χ ‖·‖ ^ s)` is a meromorphic function of `s`. -/
theorem meromorphic_adelePiThetaMellin (hf : f ∈ adelePiSchwartzBruhat K ι)
    (χ : HeckeCharacter K) :
    Meromorphic fun s ↦ adelePiThetaMellin ν f (χ * normPow K s) := by
  -- the translated polar term is that of `χ ‖·‖ ^ (-n)`
  have hsub (s : ℂ) : χ * normPow K (s - Fintype.card ι) =
      χ * normPow K (-Fintype.card ι) * normPow K s := by
    rw [mul_assoc χ, ← normPow_add, neg_add_eq_sub]
  have h (s : ℂ) := ((differentiable_adelePiThetaMellin_sub ν hf χ).analyticAt s).meromorphicAt.add
    (((MeromorphicAt.const (adelePiFourier K ι f 0) s).mul
      (meromorphic_polarTerm_mul_normPow ν (χ * normPow K (-Fintype.card ι)) s)).sub
      ((MeromorphicAt.const (f 0) s).mul (meromorphic_polarTerm_mul_normPow ν χ s)))
  refine fun s ↦ (h s).congr (.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, ← hsub, sub_add_cancel]

/-- `Λ(f, χ ‖·‖ ^ s)` is holomorphic at every `s` for which neither `χ ‖·‖ ^ s` nor
`χ ‖·‖ ^ (s - n)` is trivial. -/
theorem differentiableAt_adelePiThetaMellin (hf : f ∈ adelePiSchwartzBruhat K ι)
    {χ : HeckeCharacter K} {s : ℂ} (h0 : χ * normPow K s ≠ 1)
    (h1 : χ * normPow K (s - Fintype.card ι) ≠ 1) :
    DifferentiableAt ℂ (fun s ↦ adelePiThetaMellin ν f (χ * normPow K s)) s := by
  have h := ((differentiable_adelePiThetaMellin_sub ν hf χ) s).add
    ((((differentiableAt_polarTerm_mul_normPow ν h1).comp s
      (differentiableAt_id.sub_const _)).const_mul (adelePiFourier K ι f 0)).sub
      ((differentiableAt_polarTerm_mul_normPow ν h0).const_mul (f 0)))
  exact h.congr_of_eventuallyEq (.of_forall fun s ↦ (sub_add_cancel _ _).symm)

/-! ### Symmetries -/

omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The Mellin transforms for `f` and `x ↦ f (-x)` agree. So `Λ(𝓕 f, χ)` does not depend on the sign
in the kernel of the Fourier transform. -/
theorem adelePiThetaMellin_comp_neg (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (f : (ι → 𝔸[K]) → ℂ) (χ : HeckeCharacter K) :
    adelePiThetaMellin ν (fun x ↦ f (-x)) χ = adelePiThetaMellin ν f χ := by
  simp only [adelePiThetaMellin, adelePiThetaMellinTail, funext (adelePiFourier_comp_neg f),
    adelePiTheta_comp_neg, neg_zero]

open Matrix in
omit [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- The Mellin transform is unchanged when `f` is composed with right multiplication by an element
of `GL_ι(K)`. -/
theorem adelePiThetaMellin_comp_vecMul_map [DecidableEq ι] (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (f : (ι → 𝔸[K]) → ℂ) (γ : Matrix.GeneralLinearGroup ι K) (χ : HeckeCharacter K) :
    adelePiThetaMellin ν (fun x ↦ f (x ᵥ* (γ.map (algebraMap K 𝔸[K]) : Matrix ι ι 𝔸[K]))) χ =
      adelePiThetaMellin ν f χ := by
  have hF : adelePiFourier K ι
      (fun x ↦ f (x ᵥ* (γ.map (algebraMap K 𝔸[K]) : Matrix ι ι 𝔸[K]))) = fun y ↦
        adelePiFourier K ι f (y ᵥ* ((GeneralLinearGroup.inverseTranspose γ).map
          (algebraMap K 𝔸[K]) : Matrix ι ι 𝔸[K])) := by
    ext y
    rw [adelePiFourier_comp_vecMul, GeneralLinearGroup.ideleNorm_det_map,
      GeneralLinearGroup.map_inverseTranspose, GeneralLinearGroup.coe_inverseTranspose,
      vecMul_transpose]
    simp
  simp only [adelePiThetaMellin, adelePiThetaMellinTail, hF, adelePiTheta_comp_vecMul_map,
    zero_vecMul]

omit [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)] in
/-- At most one twist of `χ` by a power of the norm is trivial. -/
private theorem subsingleton_setOf_mul_normPow_eq_one (χ : HeckeCharacter K) :
    {s | χ * normPow K s = 1}.Subsingleton := fun _ hs _ ht ↦ normPow_injective
  ((eq_inv_of_mul_eq_one_right hs).trans (eq_inv_of_mul_eq_one_right ht).symm)

/-- `adelePiThetaMellin_comp_smul` in the range of absolute convergence. -/
private theorem adelePiThetaMellin_comp_smul_of_lt (hf : f ∈ adelePiSchwartzBruhat K ι)
    (z : IdeleGroup (𝓞 K) K) {χ : HeckeCharacter K} (hχ : Fintype.card ι < χ.shift) :
    adelePiThetaMellin ν (fun x ↦ f (z • x)) χ =
      (χ (z : IdeleClassGroup (𝓞 K) K) : ℂ)⁻¹ * adelePiThetaMellin ν f χ := by
  have hz : (fun x ↦ f (z • x)) ∈ adelePiSchwartzBruhat K ι :=
    comp_linearEquiv_mem_adelePiSchwartzBruhat (LinearEquiv.smulOfUnit z) hf
  rw [← integral_mul_adelePiTheta ν hz hχ, ← integral_mul_adelePiTheta ν hf hχ,
    ← integral_mul_left_eq_self (fun c ↦ (χ c : ℂ) * adelePiTheta K f c)
      (z : IdeleClassGroup (𝓞 K) K), ← integral_const_mul]
  simp [adelePiTheta_comp_smul, mul_assoc]

/-- **Scaling `f` by an idele `z`** multiplies the Mellin transform by `χ (z)⁻¹`, for `f ∈ S(𝔸^ι)`
and every Hecke character `χ` other than the possible poles `1` and `‖·‖ ^ n`. -/
theorem adelePiThetaMellin_comp_smul (hf : f ∈ adelePiSchwartzBruhat K ι)
    (z : IdeleGroup (𝓞 K) K) {χ : HeckeCharacter K} (h0 : χ ≠ 1)
    (h1 : χ * normPow K (-Fintype.card ι) ≠ 1) :
    adelePiThetaMellin ν (fun x ↦ f (z • x)) χ =
      (χ (z : IdeleClassGroup (𝓞 K) K) : ℂ)⁻¹ * adelePiThetaMellin ν f χ := by
  set n : ℕ := Fintype.card ι
  have hz : (fun x ↦ f (z • x)) ∈ adelePiSchwartzBruhat K ι :=
    comp_linearEquiv_mem_adelePiSchwartzBruhat (LinearEquiv.smulOfUnit z) hf
  -- both sides are holomorphic along `χ ‖·‖ ^ s` away from the at most two poles
  let P : Set ℂ := {s | χ * normPow K s = 1} ∪ {s | χ * normPow K (s - n) = 1}
  have hP : P.Finite := (subsingleton_setOf_mul_normPow_eq_one χ).finite.union
    ((subsingleton_setOf_mul_normPow_eq_one χ).preimage sub_left_injective).finite
  have hU : IsOpen Pᶜ := hP.isClosed.isOpen_compl
  have hd {F : (ι → 𝔸[K]) → ℂ} (hF : F ∈ adelePiSchwartzBruhat K ι) :
      DifferentiableOn ℂ (fun s ↦ adelePiThetaMellin ν F (χ * normPow K s)) Pᶜ := fun s hs ↦
    (differentiableAt_adelePiThetaMellin ν hF (fun h ↦ hs (.inl h))
      fun h ↦ hs (.inr h)).differentiableWithinAt
  have hv : Differentiable ℂ fun s ↦ (((χ * normPow K s) z : ℂˣ) : ℂ)⁻¹ := by
    have hz0 : (((ideleClassNorm (z : IdeleClassGroup (𝓞 K) K) : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (coe_ideleClassNorm_pos _).ne'
    simp only [mul_apply, Units.val_mul, normPow_apply]
    intro s
    refine ((differentiableAt_id.const_cpow (.inl hz0)).const_mul _).inv ?_
    exact mul_ne_zero (Units.ne_zero _) (by simp [Complex.cpow_eq_zero_iff])
  obtain ⟨t, ht⟩ : ∃ t : ℝ, n < χ.shift + t := ⟨n - χ.shift + 1, by linarith⟩
  have key : Set.EqOn (fun s ↦ adelePiThetaMellin ν (fun x ↦ f (z • x)) (χ * normPow K s))
      (fun s ↦ (((χ * normPow K s) z : ℂˣ) : ℂ)⁻¹ * adelePiThetaMellin ν f (χ * normPow K s))
      Pᶜ := by
    have hlt {s : ℂ} (hs : t ≤ s.re) : (n : ℝ) < (χ * normPow K s).shift := by
      rw [shift_mul, shift_normPow]; linarith
    have hne {s : ℂ} (hs : t < s.re) : s ∈ Pᶜ := by
      rintro (h | h) <;> have := congrArg shift h <;> simp at this <;>
        have := n.cast_nonneg (α := ℝ) <;> linarith
    refine ((hd hz).analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      ((hv.differentiableOn.mul (hd hf)).analyticOnNhd hU)
      (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hP.countable).isPreconnected
      (z₀ := (t + 1 : ℝ)) (hne (by simp)) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show t < ((t + 1 : ℝ) : ℂ).re by simp)] with s hs
    exact adelePiThetaMellin_comp_smul_of_lt ν hf z (hlt (le_of_lt hs))
  have h := key (x := 0) (by
    rintro (h | h)
    · exact h0 (by rwa [Set.mem_ofPred_eq, normPow_zero, mul_one χ] at h)
    · exact h1 (by rwa [Set.mem_ofPred_eq, zero_sub] at h))
  simpa only [normPow_zero, mul_one χ] using h

end Haar

end TauCeti.GlobalNumberFields
