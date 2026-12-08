/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# The Fock space as a space of entire functions

For signs `ε : ι → ℤˣ`, the Fock space `𝓕(ε)` (`TauCeti.Fock.FockSpace`) is a space of integrable
functions on `ι → ℂ`, reproduced by the Gaussian `e(x) = exp (-|x|² / 2)`, with the `L¹` norm for
the measure `μ = π^{-|ι|} dx`. With the holomorphic coordinates `ζ`, the *Bargmann map*

  `(𝔟 v)(z) = exp (|z|² / 2) v(ζ(z))`

identifies it with a space of entire functions:

* `𝔟 v` is entire. Indeed, the reproducing identity of `v` and the formula for the reproducing
  kernel of the Gaussian give
  `(𝔟 v)(z) = ∫ v(y) e(y) exp (∑ i, conj (ζ(y) i) z i) dμ(y)`, an integral of entire functions
  of `z` dominated, for `z` in a ball, by `‖v‖ exp (C |y|) |e(y)|`.
* `𝔟` is linear, and `∫ |𝔟 v (z)| exp (-|z|² / 2) dμ(z) = ‖v‖`, because `ζ` preserves `μ`.
  So `𝔟` is an injective linear isometry from `𝓕(ε)` into the entire functions `F` for which
  `|F(z)| exp (-|z|² / 2)` is integrable, normed by that integral.
* The inner product of `𝓕(ε)` is `⟨v, w⟩ = ∫ conj (𝔟 v (z)) 𝔟 w (z) exp (-|z|²) dμ(z)`.
* The polynomial vector `v_P` is sent to the polynomial `P`, and the vacuum to `1`.
* The Heisenberg operators become
  `𝔟 (ϱ(y) v)(z) = exp (∑ i, conj (ζ(y) i) z i - |y|² / 2) 𝔟 v (z - ζ(y))`.

## Main definitions

* `TauCeti.Fock.bargmann`: the Bargmann map `𝔟 : 𝓕(ε) → ((ι → ℂ) → ℂ)`, as a linear map.

## Main results

* `TauCeti.Fock.bargmann_eq_integral`, `TauCeti.Fock.differentiable_bargmann`: the integral
  formula for `𝔟 v`, and `𝔟 v` is entire.
* `TauCeti.Fock.integrable_norm_bargmann_mul_exp`, `TauCeti.Fock.integral_norm_bargmann_mul_exp`,
  `TauCeti.Fock.bargmann_injective`: `𝔟` is an injective isometry for the weighted `L¹` norm.
* `TauCeti.Fock.innerSL_eq_integral_bargmann`: the inner product as a Gaussian `L²` pairing.
* `TauCeti.Fock.bargmann_polyVector`, `TauCeti.Fock.bargmann_vacuum`: `𝔟 v_P = P` and `𝔟 e = 1`.
* `TauCeti.Fock.bargmann_heisenbergRep`: the Heisenberg operators in the Bargmann picture.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
* G. B. Folland, *Harmonic analysis in phase space*, Ann. of Math. Stud. 122 (1989), Chapter 1.
-/

public noncomputable section

open MeasureTheory Complex Finset MvPolynomial
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### The Bargmann map -/

variable (ε) in
/-- The *Bargmann map* `(𝔟 v)(z) = exp (|z|² / 2) v(ζ(z))` from the Fock space `𝓕(ε)` to the
functions on `ι → ℂ`, with `ζ` the holomorphic coordinates. Its values are entire functions
(`TauCeti.Fock.differentiable_bargmann`), and it is isometric for the norm
`∫ |F(z)| exp (-|z|² / 2) dμ(z)` (`TauCeti.Fock.integral_norm_bargmann_mul_exp`). -/
def bargmann : FockSpace ε →ₗ[ℂ] (ι → ℂ) → ℂ where
  toFun v z := cexp ((∑ i, (‖z i‖ : ℂ) ^ 2) / 2) * v (holomorphicCoord ε z)
  map_add' v w := by
    ext z
    simp [mul_add]
  map_smul' c v := by
    ext z
    simp only [ReproducingModel.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Definitional unfolding of `TauCeti.Fock.bargmann`. -/
theorem bargmann_apply (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z = cexp ((∑ i, (‖z i‖ : ℂ) ^ 2) / 2) * v (holomorphicCoord ε z) := (rfl)

/-- `𝔟 v (z) e(z) = v(ζ(z))`. -/
theorem bargmann_mul_gaussian (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z * gaussian ι z = v (holomorphicCoord ε z) := by
  rw [bargmann_apply, mul_right_comm, cexp_mul_gaussian, one_mul]

/-- `𝔟 v (z) = v(ζ(z)) / e(z)`. -/
theorem bargmann_apply_eq_div (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z = v (holomorphicCoord ε z) / gaussian ι z :=
  eq_div_of_mul_eq (gaussian_ne_zero z) (bargmann_mul_gaussian v z)

/-- **The polynomial vector `v_P` is the polynomial `P`**: `𝔟 v_P = P`. -/
@[simp]
theorem bargmann_polyVector (P : MvPolynomial ι ℂ) :
    bargmann ε (polyVector ε P) = fun z ↦ eval z P := by
  ext z
  rw [bargmann_apply, polyVector_apply, holomorphicCoord_holomorphicCoord,
    gaussian_holomorphicCoord, mul_left_comm, cexp_mul_gaussian, mul_one]

/-- The vacuum is sent to the constant function `1`. -/
@[simp]
theorem bargmann_vacuum : bargmann ε (ReproducingModel.vacuum : FockSpace ε) = fun _ ↦ 1 := by
  rw [← polyVector_one, bargmann_polyVector]
  simp

/-! ### Holomorphy -/

/-- **The integral formula for the Bargmann map**: by the reproducing identity,
`𝔟 v (z) = ∫ v(y) e(y) exp (∑ i, conj (ζ(y) i) z i) dμ(y)`. -/
theorem bargmann_eq_integral (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z = ∫ y, v y * gaussian ι y *
      cexp (∑ i, conj (holomorphicCoord ε y i) * z i) ∂measure ι := by
  have h := ReproducingModel.integral_mul_kernel v (holomorphicCoord ε z)
  simp_rw [heisenbergDatum_mul_gaussian, holomorphicCoord_holomorphicCoord,
    gaussian_holomorphicCoord] at h
  rw [bargmann_apply, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  linear_combination (v y * gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i)) *
    cexp_mul_gaussian z

/-- The integrand of `TauCeti.Fock.bargmann_eq_integral`, for `z` within distance `1` of `z₀`, is
bounded by `‖v‖ exp (|ι| (‖z₀‖ + 1) ‖y‖) |e(y)|`. -/
private theorem norm_bargmann_integrand_le (v : FockSpace ε) {z₀ z : ι → ℂ}
    (hz : z ∈ Metric.ball z₀ 1) (y : ι → ℂ) :
    ‖v y * gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i)‖ ≤
      ‖v‖ * (Real.exp (Fintype.card ι * (‖z₀‖ + 1) * ‖y‖) * ‖gaussian ι y‖) := by
  have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' z z₀
    rw [← dist_eq_norm] at this
    linarith [Metric.mem_ball.mp hz]
  rw [norm_mul, norm_mul, Complex.norm_exp, mul_assoc, mul_comm (Real.exp _)]
  gcongr
  · exact ReproducingModel.norm_apply_le v y
  · have h := norm_phase_le (ε := ε) y (holomorphicCoord ε z)
    rw [holomorphicCoord_holomorphicCoord] at h
    refine (re_le_norm _).trans (h.trans ?_)
    rw [norm_holomorphicCoord, mul_right_comm]
    gcongr

/-- **The Bargmann map takes values in entire functions.** -/
theorem differentiable_bargmann (v : FockSpace ε) : Differentiable ℂ (bargmann ε v) := by
  have h := analyticOnNhd_integral_of_dominated (μ := measure ι) isOpen_univ
    (F := fun z y ↦ v y * gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i))
    (fun z _ ↦ by fun_prop)
    (fun z₀ _ ↦ ⟨_, Metric.ball_mem_nhds z₀ one_pos, _,
      (integrable_exp_mul_norm_gaussian _).const_mul ‖v‖,
      .of_forall fun y z hz ↦ norm_bargmann_integrand_le v hz y⟩)
    (.of_forall fun y ↦ by fun_prop)
  rw [funext (bargmann_eq_integral v)]
  exact fun z ↦ (h z (Set.mem_univ z)).differentiableAt

/-! ### The norm and the inner product -/

/-- `|𝔟 v (z)| exp (-|z|² / 2) = |v(ζ(z))|`. -/
theorem norm_bargmann_mul_exp (v : FockSpace ε) (z : ι → ℂ) :
    ‖bargmann ε v z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) = ‖v (holomorphicCoord ε z)‖ := by
  rw [← norm_gaussian, ← norm_mul, bargmann_mul_gaussian]

/-- The Bargmann image of a Fock vector `v` satisfies the integrability condition
`∫ |𝔟 v (z)| exp (-|z|² / 2) dμ(z) < ∞`. -/
theorem integrable_norm_bargmann_mul_exp (v : FockSpace ε) :
    Integrable (fun z ↦ ‖bargmann ε v z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι) := by
  simp_rw [norm_bargmann_mul_exp]
  exact (measurePreserving_holomorphicCoord.integrable_comp_emb
    measurableEmbedding_holomorphicCoord).mpr v.integrable.norm

/-- **The Bargmann map is isometric**: `∫ |𝔟 v (z)| exp (-|z|² / 2) dμ(z) = ‖v‖`, for
`μ = π^{-|ι|} dx`. -/
theorem integral_norm_bargmann_mul_exp (v : FockSpace ε) :
    ∫ z, ‖bargmann ε v z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) ∂measure ι = ‖v‖ := by
  simp_rw [norm_bargmann_mul_exp]
  rw [measurePreserving_holomorphicCoord.integral_comp measurableEmbedding_holomorphicCoord
    (fun x ↦ ‖v x‖), ReproducingModel.norm_eq_integral_norm]

/-- The Bargmann map is injective. -/
theorem bargmann_injective : Function.Injective (bargmann ε) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ norm_eq_zero.1 ?_
  rw [← integral_norm_bargmann_mul_exp, hv]
  simp

/-- **The inner product in the Bargmann picture**:
`⟨v, w⟩ = ∫ conj (𝔟 v (z)) 𝔟 w (z) exp (-|z|²) dμ(z)`, for `μ = π^{-|ι|} dx`. -/
theorem innerSL_eq_integral_bargmann (v w : FockSpace ε) :
    ReproducingModel.innerSL v w =
      ∫ z, conj (bargmann ε v z) * bargmann ε w z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι := by
  have h (z : ι → ℂ) : conj (bargmann ε v z) * bargmann ε w z * Real.exp (-∑ i, ‖z i‖ ^ 2) =
      conj (v (holomorphicCoord ε z)) * w (holomorphicCoord ε z) := by
    rw [← bargmann_mul_gaussian, ← bargmann_mul_gaussian, ← conj_gaussian_mul_gaussian, map_mul]
    ring
  simp_rw [h]
  rw [measurePreserving_holomorphicCoord.integral_comp measurableEmbedding_holomorphicCoord
    (fun x ↦ conj (v x) * w x), ReproducingModel.innerSL_apply]

/-! ### The Heisenberg operators -/

/-- **The Heisenberg operators in the Bargmann picture**:
`𝔟 (ϱ(y) v)(z) = exp (∑ i, conj (ζ(y) i) z i - |y|² / 2) 𝔟 v (z - ζ(y))`. -/
theorem bargmann_heisenbergRep (y : ι → ℂ) (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε (ReproducingModel.heisenbergRep y v) z =
      cexp (∑ i, conj (holomorphicCoord ε y i) * z i - (∑ i, (‖y i‖ : ℂ) ^ 2) / 2) *
        bargmann ε v (z - holomorphicCoord ε y) := by
  have hk := heisenbergDatum_mul_gaussian (ε := ε) (holomorphicCoord ε z) y
  have hζ : holomorphicCoord ε (z - holomorphicCoord ε y) = holomorphicCoord ε z - y := by
    rw [holomorphicCoord_sub, holomorphicCoord_holomorphicCoord]
  rw [holomorphicCoord_holomorphicCoord, gaussian_holomorphicCoord, ← hζ,
    gaussian_holomorphicCoord] at hk
  have hE : cexp (∑ i, conj (holomorphicCoord ε y i) * z i - (∑ i, (‖y i‖ : ℂ) ^ 2) / 2) =
      gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i) := by
    rw [gaussian_apply, ← Complex.exp_add]
    congr 1
    ring
  -- Clear the Gaussian denominators of `𝔟 = v ∘ ζ / e`: what remains is `v(ζ(z) - y)` times `hk`.
  rw [bargmann_apply_eq_div, bargmann_apply_eq_div, ReproducingModel.heisenbergRep_apply, hE, hζ,
    mul_div_assoc', div_eq_div_iff (gaussian_ne_zero _) (gaussian_ne_zero _)]
  linear_combination v (holomorphicCoord ε z - y) * hk

end TauCeti.Fock
