/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Sobolev
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Composition of quantizations

For a symbol `a` of order `m'` and a symbol `b` of order `m` with compact spatial support, this file
shows that the quantization `Op(a # b)` of the composition symbol `a # b` (`TauCeti.Symbol.sharp`,
constructed in `TauCeti.Analysis.Pseudodifferential.Composition.Basic`) equals the composition
`Op(a) ∘ Op(b)` of the quantizations, and derives the main operator-level and symbol-level
consequences of this identity.

## Main results

* `TauCeti.Symbol.quantizeSchwartzValue_sharp`: **composition of quantizations**. For a Schwartz
  function `u`, `Op(a # b) u (x) = ∫ exp(2πi ⟪ζ, x⟫) a(x, 2πζ) (𝓕 (Op(b) u) ζ) dζ`, the Fourier
  integral defining `Op(a)` applied to the function `Op(b) u`.
* `TauCeti.Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue`: `Op(a # b) u = Op(a) w`
  for the test function `w = Op(b) u`, and
  `TauCeti.Symbol.coefficient_eq_sharp_of_forall_quantizeSchwartzValue_eq`: `a # b` is the only
  symbol, of any order, whose quantization is `Op(a) ∘ Op(b)`.
* `TauCeti.Symbol.smul_quantizeSchwartzValue_sharp_eq_add`: a symbol identity
  `ψ(x) (c # b) = ψ(x) (1 + R)` gives the operator identity
  `ψ · Op(c) (Op(b) u) = ψ · u + Op(ψ R) u`, the form of a local right parametrix.
* `TauCeti.Symbol.quantizeUniformCLM_sharp`: for `a` uniform in the position,
  `Op(a # b) = Op(a) ∘ Op(b)` as continuous operators on Schwartz space.
* `TauCeti.Symbol.coordSub_smul_coefficient_sharp`: **commutator with a coordinate function**,
  `(x - z)ⱼ (a # b) = a # ((y - z)ⱼ b) + i (∂_{ξⱼ} a) # b`, where `(y - z)ⱼ b` is the composition
  with the symbol `TauCeti.Symbol.coordSubSymbol z j` of multiplication by `(y - z)ⱼ`.
* `TauCeti.Symbol.sharp_assoc`: **associativity**, `(a # b) # c = a # (b # c)` for `b` and `c` with
  compact spatial support, since both are the symbol of `Op(a) ∘ Op(b) ∘ Op(c)`.
* `TauCeti.Symbol.quantizeSobolev_sharp`: if `a` also has compact spatial support, then
  `Op(a # b) = Op(a) ∘ Op(b)` as operators between Bessel-potential spaces.

## Proof outline

The composition of quantizations follows from the formula
`𝓕 (Op(b) u) ζ' = ∫ b̂(ζ' - ζ, 2πζ) (𝓕 u ζ) dζ`
(`HasCompactSpatialSupport.fourier_quantizeSchwartzValue`), Fubini's theorem for an integrand
dominated by a convolution of integrable functions, and the change of frequency `ζ' = ζ + η`.
Uniqueness of the composition symbol then gives the commutator with a coordinate function and
associativity `(a # b) # c = a # (b # c)`, while density of Schwartz functions in Bessel-potential
spaces transfers the identity to `quantizeSobolev`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped ContDiff RealInnerProductSpace SchwartzMap

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-! ### The composition of the quantizations -/

section Operator

variable {a : Symbol n W U m'} {b : Symbol n V W m}

/-- The double integrand of `Op(a) (Op(b) u)`, after inserting the Fourier transform of `Op(b) u`
from `HasCompactSpatialSupport.fourier_quantizeSchwartzValue`, is integrable in both frequencies:
up to a phase it is `sharpIntegrand a b (2 * π) (x, 2πζ) (ζ' - ζ)` applied to `𝓕 u ζ`, so it is
dominated by a convolution-type product `h(ζ) k(ζ' - ζ)` of integrable functions. -/
private theorem integrable_composeIntegrand (hb : b.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ 𝐞 ⟪q.1, x⟫ •
      a.coefficient (x, (2 * π) • q.1)
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) (𝓕 u q.2)))
      (volume.prod volume) := by
  obtain ⟨C, -, hC⟩ := hb.exists_norm_sharpIntegrand_le
    (a.exists_bound_coefficient {x} isCompact_singleton) ((n : ℝ) + 1) (R := 2 * π)
    (by linarith [Real.two_le_pi])
  have hh : Integrable fun ζ : CoordinateSpace n ↦
      (1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m' + m) / 2) * ‖𝓕 u ζ‖ :=
    (𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) (m' + m)
  have hB : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) := by
    have h := hb.continuous_fourier_slice.comp (by fun_prop :
      Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1 - q.2, (2 * π) • q.2))
    simpa only [Function.comp_def] using h
  have hcont : Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦ 𝐞 ⟪q.1, x⟫ •
      a.coefficient (x, (2 * π) • q.1)
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) (𝓕 u q.2)) :=
    (Real.continuous_fourierChar.comp (by fun_prop)).smul
      (((a.contDiff_coefficient.continuous.comp (by fun_prop)).clm_apply
        (hB.clm_apply ((𝓕 u).continuous.comp continuous_snd))))
  refine ((hh.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    integrable_one_add_norm_sq_rpow_neg_succ_div_two).const_mul C).mono'
    hcont.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have hξ : (2 * π) • q.2 + (2 * π) • (q.1 - q.2) = (2 * π) • q.1 := by
    rw [← smul_add, add_sub_cancel]
  have h := hC (2 * π) (abs_of_pos Real.two_pi_pos).le x rfl ((2 * π) • q.2) (q.1 - q.2)
  rw [sharpIntegrand_apply, norm_smul, Circle.norm_coe, one_mul, hξ] at h
  rw [Circle.norm_smul, ContinuousLinearMap.mul_apply']
  calc ‖a.coefficient (x, (2 * π) • q.1)
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2) (𝓕 u q.2))‖
      ≤ ‖(a.coefficient (x, (2 * π) • q.1)).comp
          (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2))‖ * ‖𝓕 u q.2‖ :=
        ((a.coefficient (x, (2 * π) • q.1)).comp
          (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • q.2)) (q.1 - q.2))).le_opNorm (𝓕 u q.2)
    _ ≤ C * (1 + ‖(2 * π) • q.2‖ ^ 2) ^ ((m' + m) / 2) *
          (1 + ‖q.1 - q.2‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) * ‖𝓕 u q.2‖ := by gcongr
    _ = _ := by ring

/-- For fixed `ζ'`, the inner integrand `ζ ↦ b̂(ζ' - ζ, 2πζ) (𝓕 u ζ)` of `𝓕 (Op(b) u) ζ'` is
integrable. -/
private theorem integrable_fourier_slice_apply (hb : b.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (ζ' : CoordinateSpace n) :
    Integrable fun ζ ↦ 𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) (ζ' - ζ) (𝓕 u ζ) := by
  obtain ⟨Cb, _, hCb⟩ := hb.exists_norm_fourier_slice_le 0
  have hB : Continuous fun ζ : CoordinateSpace n ↦
      𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) (ζ' - ζ) := by
    have h := hb.continuous_fourier_slice.comp (by fun_prop :
      Continuous fun ζ : CoordinateSpace n ↦ (ζ' - ζ, (2 * π) • ζ))
    simpa only [Function.comp_def] using h
  refine (((𝓕 u).integrable_one_add_norm_smul_sq_rpow_mul_norm (2 * π) m).const_mul Cb).mono'
    (hB.clm_apply (𝓕 u).continuous).aestronglyMeasurable (.of_forall fun ζ ↦ ?_)
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  have h := hCb (ζ' - ζ) ((2 * π) • ζ)
  simp only [neg_zero, zero_div, Real.rpow_zero, mul_one] at h
  calc _ ≤ Cb * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖ := by gcongr
    _ = _ := by ring

/-- **Composition of quantizations.** For a symbol `b` with compact spatial support, the
quantization of the composition symbol `a # b` is
`Op(a # b) u (x) = ∫ exp(2πi ⟪ζ, x⟫) a(x, 2πζ) (𝓕 (Op(b) u) ζ) dζ`: the defining Fourier
integral of `quantizeSchwartzValue a.coefficient`, evaluated on the function `Op(b) u` in place of
a Schwartz function. -/
theorem quantizeSchwartzValue_sharp [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.sharp b hb).coefficient u x =
      ∫ ζ, 𝐞 ⟪ζ, x⟫ •
        a.coefficient (x, (2 * π) • ζ) (𝓕 (quantizeSchwartzValue b.coefficient u) ζ) := by
  set F : CoordinateSpace n → CoordinateSpace n → U := fun ζ' ζ ↦ 𝐞 ⟪ζ', x⟫ •
    a.coefficient (x, (2 * π) • ζ')
      (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) (ζ' - ζ) (𝓕 u ζ)) with hFdef
  have hF : Integrable (fun q : CoordinateSpace n × CoordinateSpace n ↦ F q.1 q.2)
      (volume.prod volume) := integrable_composeIntegrand hb u x
  have hR : (∫ ζ', 𝐞 ⟪ζ', x⟫ • a.coefficient (x, (2 * π) • ζ')
      (𝓕 (quantizeSchwartzValue b.coefficient u) ζ')) = ∫ ζ', ∫ ζ, F ζ' ζ := by
    refine integral_congr_ae (.of_forall fun ζ' ↦ ?_)
    beta_reduce
    rw [hb.fourier_quantizeSchwartzValue u ζ',
      ← (a.coefficient (x, (2 * π) • ζ')).integral_comp_comm
        (integrable_fourier_slice_apply hb u ζ')]
    simp only [hFdef, Circle.smul_def, integral_smul]
  rw [hR, integral_integral_swap hF, quantizeSchwartzValue_def]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  beta_reduce
  rw [← integral_add_right_eq_self (fun ζ' ↦ F ζ' ζ) ζ]
  have hint : Integrable (fun η ↦ (𝐞 ⟪η, x⟫ : ℂ) •
      (a.coefficient (x, (2 * π) • ζ + (2 * π) • η)).comp
        (𝓕 (fun y ↦ b.coefficient (y, (2 * π) • ζ)) η)) :=
    (hb.integrable_sharpIntegrand (a := a) (2 * π) (x, (2 * π) • ζ)).congr
      (.of_forall fun η ↦ sharpIntegrand_apply a b (2 * π) (x, (2 * π) • ζ) η)
  rw [coefficient_sharp, ContinuousLinearMap.integral_apply hint, Circle.smul_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  simp only [hFdef, add_sub_cancel_right, smul_add, smul_apply,
    ContinuousLinearMap.comp_apply, Circle.smul_def, smul_smul, inner_add_left,
    AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [add_comm ((2 * π) • η), mul_comm]

/-- **Composition of quantizations**, as operators: for a symbol `b` with compact spatial support,
`Op(b) u` is a test function `w` for every Schwartz function `u`, and `Op(a # b) u = Op(a) w`. -/
theorem quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue [CompleteSpace W] [CompleteSpace U]
    (hb : b.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a.sharp b hb).coefficient u x =
      quantizeSchwartzValue a.coefficient
        ((hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (b.contDiff_quantizeSchwartzValue u)) x := by
  have hw : ⇑((hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
      (b.contDiff_quantizeSchwartzValue u)) = quantizeSchwartzValue b.coefficient u :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  rw [quantizeSchwartzValue_sharp hb, quantizeSchwartzValue_def, SchwartzMap.fourier_coe, hw]

/-- **A right parametrix identity from a symbol identity.** If at the position `x` the
composition `c # b` with a compactly supported `b` is the identity plus `R` after multiplication
by `ψ(x)`, then `ψ · Op(c) (Op(b) u) = ψ · u + Op(ψ R) u` at `x`. -/
theorem smul_quantizeSchwartzValue_sharp_eq_add [CompleteSpace V] [CompleteSpace W]
    {c : Symbol n W V m'} (hb : b.HasCompactSpatialSupport) {m'' : ℝ} (R : Symbol n V V m'')
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n)
    (h : ∀ ξ, (ψ x : ℂ) • (c.sharp b hb).coefficient (x, ξ) =
      (ψ x : ℂ) • (ContinuousLinearMap.id ℂ V + R.coefficient (x, ξ))) :
    (ψ x : ℂ) • quantizeSchwartzValue c.coefficient
        ((hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (b.contDiff_quantizeSchwartzValue u)) x =
      (ψ x : ℂ) • u x + quantizeSchwartzValue ((ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp R).coefficient
          u x := by
  -- The identity as the coefficient of a symbol, so that the quantization is additive in it.
  have hId : (ofSpatial (n := n) (fun _ => ContinuousLinearMap.id ℂ V)
      contDiff_const).coefficient = fun _ => ContinuousLinearMap.id ℂ V :=
    funext fun p => coefficient_ofSpatial _ _ p
  calc _ = quantizeSchwartzValue ((ψ x : ℂ) • (c.sharp b hb).coefficient) u x := by
        rw [quantizeSchwartzValue_smul_left, quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]
    _ = quantizeSchwartzValue ((ψ x : ℂ) • ((ofSpatial (fun _ => ContinuousLinearMap.id ℂ V)
          contDiff_const).coefficient + R.coefficient)) u x :=
        quantizeSchwartzValue_congr_left (fun ξ => by simpa [hId] using h ξ) u
    _ = _ := by
        rw [quantizeSchwartzValue_smul_left, quantizeSchwartzValue_coefficient_add, hId,
          quantizeSchwartzValue_id, smul_add, ← quantizeSchwartzValue_smul_left]
        exact congrArg _ (quantizeSchwartzValue_congr_left (fun ξ ↦ by
          simp [coefficient_comp, ← Complex.coe_smul]) u)

/-- **Composition of uniform quantizations.** For a symbol `b` with compact spatial support,
`Op(a # b) = Op(a) ∘ Op(b)` on Schwartz space. -/
theorem quantizeUniformCLM_sharp [CompleteSpace W] [CompleteSpace U] (ha : a.IsUniform)
    (hb : b.HasCompactSpatialSupport) :
    quantizeUniformCLM (a.sharp b hb) (ha.sharp hb) =
      quantizeUniformCLM a ha ∘L quantizeUniformCLM b hb.isUniform := by
  ext u x
  rw [quantizeUniformCLM_apply, quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb,
    ContinuousLinearMap.comp_apply, quantizeUniformCLM_apply]
  congr 1
  ext y
  simp

/-- **Uniqueness of the composition symbol.** A symbol `c`, of any order, whose quantization is
`Op(a) ∘ Op(b)` on compactly supported Schwartz functions has the coefficient of `a # b`. -/
theorem coefficient_eq_sharp_of_forall_quantizeSchwartzValue_eq [CompleteSpace V] [CompleteSpace W]
    [CompleteSpace U] (hb : b.HasCompactSpatialSupport) {m'' : ℝ} {c : Symbol n V U m''}
    (h : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u → ∀ x,
      quantizeSchwartzValue c.coefficient u x = quantizeSchwartzValue a.coefficient
        ((hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (b.contDiff_quantizeSchwartzValue u)) x) :
    c.coefficient = (a.sharp b hb).coefficient :=
  coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u hu ↦ funext fun x ↦
    (h u hu x).trans (quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb u x).symm

end Operator

/-! ### Commutator with a coordinate function -/

section Commutator

/-- The symbol of order `0` of multiplication by the `j`-th coordinate `(y - z)ⱼ` of the
displacement of the position `y` from a point `z`. -/
def coordSubSymbol (z : CoordinateSpace n) (j : Fin n) : Symbol n W W 0 :=
  ofSpatial (fun y ↦ (y - z) j • ContinuousLinearMap.id ℂ W)
    (((EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.sub contDiff_const)).smul contDiff_const)

@[simp]
theorem coefficient_coordSubSymbol (z : CoordinateSpace n) (j : Fin n)
    (q : CoordinateSpace n × CoordinateSpace n) :
    (coordSubSymbol (W := W) z j).coefficient q = (q.1 - z) j • ContinuousLinearMap.id ℂ W :=
  coefficient_ofSpatial _ _ q

/-- Multiplying a symbol by `(y - z)ⱼ` before quantizing multiplies the quantization by
`(x - z)ⱼ`. -/
theorem quantizeSchwartzValue_coordSubSymbol_comp (b : Symbol n V W m) (z : CoordinateSpace n)
    (j : Fin n) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((coordSubSymbol z j).comp b).coefficient u x =
      ((x - z) j : ℂ) • quantizeSchwartzValue b.coefficient u x := by
  rw [quantizeSchwartzValue_congr_left (b := ((x - z) j : ℂ) • b.coefficient) (fun ξ ↦ by
      simp [coefficient_comp, ← Complex.coe_smul]), quantizeSchwartzValue_smul_left]

/-- **Commutator with a coordinate function.** For a symbol `b` with compact spatial support,
`(x - z)ⱼ (a # b) = a # ((y - z)ⱼ b) + i (∂_{ξⱼ} a) # b`: multiplying `Op(a) (Op(b) u)` by
`(x - z)ⱼ` either falls on `Op(b) u` or differentiates `a` in the frequency. -/
theorem coordSub_smul_coefficient_sharp [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]
    (a : Symbol n W U m') {b : Symbol n V W m} (hb : b.HasCompactSpatialSupport)
    (z : CoordinateSpace n) (j : Fin n) (x ξ : CoordinateSpace n) :
    ((x - z) j : ℂ) • (a.sharp b hb).coefficient (x, ξ) =
      (a.sharp ((coordSubSymbol z j).comp b) (hb.comp_left _)).coefficient (x, ξ) +
        Complex.I • ((frequencyDeriv j a).sharp b hb).coefficient (x, ξ) := by
  set L := (coordSubSymbol z j).comp (a.sharp b hb)
  set R := a.sharp ((coordSubSymbol z j).comp b) (hb.comp_left _) +
    Complex.I • inclusion (by linarith) ((frequencyDeriv j a).sharp b hb)
  have hLR : L.coefficient = R.coefficient := by
    refine coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun y ↦ ?_
    set w := (hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
      (b.contDiff_quantizeSchwartzValue u)
    have hb' := hb.comp_left (coordSubSymbol z j)
    set w' := (hb'.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
      (((coordSubSymbol z j).comp b).contDiff_quantizeSchwartzValue u)
    have hw : ∀ y', w y' = quantizeSchwartzValue b.coefficient u y' :=
      HasCompactSupport.toSchwartzMap_toFun _ _
    -- The test function `w' = Op((y - z)ⱼ b) u` is `yⱼ w - zⱼ w`.
    have hw' : w' = SchwartzMap.smulLeftCLM W (fun y' : CoordinateSpace n ↦ y' j) w -
        ((z j : ℝ) : ℂ) • w := by
      ext y'
      have hg : (fun y' : CoordinateSpace n ↦ y' j).HasTemperateGrowth :=
        (EuclideanSpace.proj j).hasTemperateGrowth
      rw [HasCompactSupport.toSchwartzMap_toFun, quantizeSchwartzValue_coordSubSymbol_comp,
        sub_apply, SchwartzMap.smulLeftCLM_apply_apply hg, smul_apply, hw, PiLp.sub_apply,
        Complex.ofReal_sub, sub_smul, Complex.coe_smul]
    obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice y
    -- The left side is `(y - z)ⱼ Op(a) w (y)`.
    have hL : quantizeSchwartzValue L.coefficient u y =
        ((y - z) j : ℂ) • quantizeSchwartzValue a.coefficient w y := by
      rw [quantizeSchwartzValue_coordSubSymbol_comp,
        quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb u y]
    -- The right side is `Op(a) w' (y) + i Op(∂_{ξⱼ} a) w (y)`.
    have hR : quantizeSchwartzValue R.coefficient u y =
        quantizeSchwartzValue a.coefficient w' y +
          Complex.I • quantizeSchwartzValue (frequencyDeriv j a).coefficient w y := by
      rw [coefficient_add, quantizeSchwartzValue_coefficient_add, coefficient_smul,
        quantizeSchwartzValue_smul_left, coefficient_inclusion,
        quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb' u y,
        quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb u y]
    -- Expand `Op(a) w'` and move the coordinate `yⱼ` out of `Op(a)`.
    have hw'y : quantizeSchwartzValue a.coefficient w' y =
        y j • quantizeSchwartzValue a.coefficient w y -
          Complex.I • quantizeSchwartzValue (frequencyDeriv j a).coefficient w y -
          ((z j : ℝ) : ℂ) • quantizeSchwartzValue a.coefficient w y := by
      rw [hw', sub_eq_add_neg (SchwartzMap.smulLeftCLM W _ w), ← neg_smul,
        quantizeSchwartzValue_add_right (a.continuous_coefficient_slice y).aestronglyMeasurable hC,
        quantizeSchwartzValue_smul_right, a.ofLp_smul_quantizeSchwartzValue j w y, neg_smul]
      abel
    rw [hL, hR, hw'y, PiLp.sub_apply, Complex.ofReal_sub, sub_smul, Complex.coe_smul]
    abel
  calc ((x - z) j : ℂ) • (a.sharp b hb).coefficient (x, ξ) = L.coefficient (x, ξ) := by
        simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    _ = R.coefficient (x, ξ) := congrFun hLR _
    _ = _ := by simp [R]

end Commutator

/-! ### Associativity -/

section Assoc

variable {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U'] [CompleteSpace V]
  [CompleteSpace W] [CompleteSpace U] [CompleteSpace U'] {m'' : ℝ}

/-- **Associativity of the composition symbol.** For symbols `b` and `c` with compact spatial
support, `(a # b) # c = a # (b # c)`, up to the identification of the orders
`(m'' + m') + m = m'' + (m' + m)`: both are the symbol of `Op(a) ∘ Op(b) ∘ Op(c)`. -/
theorem sharp_assoc (a : Symbol n U U' m'') {b : Symbol n W U m'} {c : Symbol n V W m}
    (hb : b.HasCompactSpatialSupport) (hc : c.HasCompactSpatialSupport) :
    (a.sharp b hb).sharp c hc =
      inclusion (add_assoc m'' m' m).ge (a.sharp (b.sharp c hc) (hb.sharp hc)) := by
  ext1
  rw [coefficient_inclusion]
  refine coefficient_eq_sharp_of_forall_quantizeSchwartzValue_eq (hb.sharp hc) fun u _ x ↦ ?_
  rw [quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hc,
    quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb]
  congr 1
  ext y
  simp only [HasCompactSupport.toSchwartzMap_toFun,
    quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hc]

end Assoc

/-! ### The composition on Bessel-potential spaces -/

section Sobolev

variable {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  {a : Symbol n W U m'} {b : Symbol n V W m}

/-- **Composition of quantizations on Bessel-potential spaces.** For symbols `a` and `b` with
compact spatial support, the operator `Op(a # b) : H^s → H^{s - (m' + m)}` is the composition of
`Op(b) : H^s → H^{s - m}` and `Op(a) : H^{s - m} → H^{s - m - m'}`. -/
theorem quantizeSobolev_sharp (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) (hab : (a.sharp b hb).HasCompactSpatialSupport) (s : ℝ) :
    (a.sharp b hb).quantizeSobolev hab s =
      BesselPotentialSpace.inclusion (by linarith) ∘L
        (a.quantizeSobolev ha (s - m) ∘L b.quantizeSobolev hb s) := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  -- On a Schwartz function `u`, `Op(b) u` is the test function `w`.
  set w := (hb.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
    (b.contDiff_quantizeSchwartzValue u)
  have hw : b.quantizeSobolev hb s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 w := by
    refine BesselPotentialSpace.ext ?_
    ext φ
    simp only [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toTemperedDistributionCLM_apply_apply, w, HasCompactSupport.toSchwartzMap_toFun]
  ext φ
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion, hw,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hb, w]

end Sobolev

end Symbol

end TauCeti
