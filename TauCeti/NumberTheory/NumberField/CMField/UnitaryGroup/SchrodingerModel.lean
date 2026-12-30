/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BoxFourier
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic
import TauCeti.Algebra.Algebra.NatCast

/-!
# The Schrödinger model above a set of places disjoint from its conjugate

Let `E` be a CM field with Weil data `W`, `𝔸_f` its finite adeles with complex conjugation
`a ↦ conj a`, `Ô` the integral finite adeles, and `ψ₀` the self-dual character of `𝔸_f`
(`TauCeti.WeilData.selfDualAddChar`). Let `e` be an idempotent of `𝔸_f`, such as the indicator
`e_S` of a set `S` of finite places
(`IsDedekindDomain.FiniteAdeleRing.indicatorOne S`), so that `conj e` is the indicator of the
conjugate set `conj S`. The set `S` is disjoint from `conj S` exactly when `e · conj e = 0`, and
then `e + conj e` is the indicator of `S ∪ conj S`.

For `y ∈ 𝔸_f^n`, the **Schrödinger operator** of `y` above `e`
(`TauCeti.WeilData.schrodingerAct`) acts on functions on `𝔸_f^n` by

`(ρ(y) Ψ)(x) = ψ₀(½ e · y* (2x + y)) · Ψ(x + y)`,

where `y* z = Σ_i conj y_i · z_i`. When `e · conj e = 0` these operators form the Schrödinger model
of the Heisenberg group of `𝔸_f^n` in the polarisation given by the components at `S` and at
`conj S`:

* they compose up to the finite Heisenberg datum `β_f(a, b) = ψ₀(½ b* a)` of the parts at
  `S ∪ conj S`: `ρ(y) ρ(y') = β_f(e' y, e' y') ρ(y + y')` with `e' = e + conj e`
  (`TauCeti.WeilData.schrodingerAct_mul_schrodingerAct`, applied to a function in
  `TauCeti.WeilData.schrodingerAct_schrodingerAct_apply`);
* corrected by the semicharacter `semi` of `e' y`, the operator of `y` is
  `Ψ ↦ (x ↦ ψ₀(y* e (x + c₀ y)) · Ψ(x + y))`, with `c₀ = (1 − j⁻¹)/2`
  (`TauCeti.WeilData.semichar_smul_schrodingerAct`), so the corrected operators of the vectors
  integral at `S ∪ conj S` fix the indicator of the box `B_S = {x : e_S x ∈ Ô^n}`
  (`TauCeti.WeilData.semichar_smul_schrodingerAct_indicator_integralBox`);
* for `e = e_S`, on a function `Ψ` depending only on its projection to `S`, a vector `e y` acts
  by translation, `ρ(e y) Ψ = Ψ(· + y)`, and a vector `conj e · y` at `conj S` by the character
  `x ↦ ψ₀(y* e x)` (`TauCeti.WeilData.schrodingerAct_smul`,
  `TauCeti.WeilData.schrodingerAct_star_smul`);
* the operators above `e_S` keep the functions that are Schwartz–Bruhat above `S`
  (`TauCeti.WeilData.isSchwartzBruhatAbove_schrodingerAct`);
* conversely, when `S` is disjoint from its conjugate, the functions that are Schwartz–Bruhat
  above `S` are exactly the finite combinations `Σ_y c_y ρ(y) 1_{B_S}` of Schrödinger translates
  of the box indicator (`TauCeti.WeilData.mem_range_schrodingerCombination_iff`).

The last statement reduces, through the coset criterion
`IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.mem_of_indicator_scaledIntegralBox_sub_mem`,
to the indicator of a coset `z + t B_S` of a scaled box, `t` an integral finite idele. On `B_S`
the indicator of `t B_S`
is an average of characters `w ↦ ψ₀(y* e_S w)` over the finite group `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`
(`TauCeti.WeilData.exists_finset_sum_selfDualAddChar_eq_ite_mem_scaledIntegralBox`), by
orthogonality and self-duality of `Ô` for `ψ₀`
(`TauCeti.WeilData.sum_quotient_out_selfDualAddChar_star_dotProduct_eq_ite`); the twisted box
indicators are character operators `ρ(conj e_S · y)` of the box. Evaluation at `x - z`
uses `ρ(-e_S z)`, moving the support to `z + t B_S`.

The box indicator is the vacuum of this model; these laws are the computations behind the vectors
of the space of data named by Schwartz–Bruhat functions. The phases are compared through the
triviality of `ψ₀` on the elements `z + conj z` (`TauCeti.WeilData.selfDualAddChar_add_star`).

## Main definitions

* `TauCeti.WeilData.schrodingerAct W e y`: the Schrödinger operator `ρ(y)` above `e`.
* `TauCeti.WeilData.schrodingerCombination`: the linear map from finitely supported
  coefficients to combinations of Schrödinger translates of the box indicator.

## Main results

* `TauCeti.WeilData.mem_range_schrodingerCombination`: for `S` disjoint from its conjugate, the
  Schrödinger translates of the box indicator span the Schwartz–Bruhat functions above `S`;
  `TauCeti.WeilData.isSchwartzBruhatAbove_schrodingerCombination` is the converse, for any `S`,
  and `TauCeti.WeilData.mem_range_schrodingerCombination_iff` combines them.
* `TauCeti.WeilData.range_schrodingerCombination`: the range of the coefficient map is the span
  of the Schrödinger translates of the box indicator.
* `TauCeti.WeilData.indicator_scaledIntegralBox_sub_mem_span`: for `S` disjoint from its
  conjugate, the indicator of every coset `z + t B_S` of a scaled box lies in that span.
* `TauCeti.WeilData.schrodingerCombination_single`: a single coefficient gives a multiple of one
  Schrödinger translate of the box indicator.
* `TauCeti.WeilData.comp_schrodingerAct` and `TauCeti.WeilData.comp_schrodingerCombination`: a ring
  endomorphism `σ` of `ℂ` with `σ(ψ₀(z)) = ψ₀(a * conj a * z)`, where `a` is `1` at the places of
  `S`, turns `ρ(y) Ψ` into `ρ(a y) (σ ∘ Ψ)` for `Ψ` depending only on its projection to `S`, and
  `Σ_y c_y ρ(y) 1_{B_S}` into `Σ_y σ(c_y) ρ(a y) 1_{B_S}`.
* `TauCeti.WeilData.schrodingerCombination_mul_comp`: along `e : n₁ ⊕ n₂ ≃ n`, the product
  `Ψ₁(x₁) Ψ₂(x₂)` of two combinations is the combination with the joined translates and the
  products of the coefficients (`TauCeti.WeilData.mul_comp_mem_range_schrodingerCombination`).

## Provenance

The operators and their laws correspond to `New.schrodingerAct`,
`New.schrodingerAct_schrodingerAct`, `New.semichar_smul_schrodingerAct`,
`New.schrodingerAct_boxIndicator`, `New.IsSchwartzBruhat.schrodingerAct_idem` and
`New.IsSchwartzBruhat.schrodingerAct_star_idem_smul`, and the spanning statement to
`New.Space.mem_range_schrodingerCombination`, in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Weil/MixedModel/SchwartzBruhat.lean`, which works with the indicator of a set of places
disjoint from its conjugate. Here the two composition laws are stated for any idempotent `e`
with `e · conj e = 0`, and the others for the indicator of a set of places; the proofs
follow grh-lean's, reducing each law to a scalar identity in `e`,
`conj e`, `½` and `c₀` and to the triviality of `ψ₀` on `Ô` and on the elements `z + conj z`.
For the spanning statement grh-lean evaluates the average over a coset by integrating the
character over `Ôⁿ`; here it is a finite sum over a quotient of `Ôⁿ`.

`TauCeti.WeilData.comp_schrodingerAct` generalizes `New.map_schrodingerAct_boxIndicator` in
`src/Lib/Weil/DualPair/GaloisLaw.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0;
it descends from https://github.com/lsernau/grh-lean) from the indicator of the box
to any function depending only on its projection to `S`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211 (the
  Heisenberg group of a symplectic space over a local field and its Schrödinger model).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Multiplicative

attribute [local instance] TauCeti.trivialMulDistribMulAction

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n]

private def schrodingerPairing (e : FiniteAdeleRing (𝓞 E) E) :
    (n → FiniteAdeleRing (𝓞 E) E) →ₗ[ℤ]
      (n → FiniteAdeleRing (𝓞 E) E) →ₗ[ℤ] FiniteAdeleRing (𝓞 E) E :=
  LinearMap.mk₂ ℤ (fun u v ↦ e * (star v ⬝ᵥ u))
    (by intros; simp [dotProduct_add, mul_add])
    (by intros; simp only [dotProduct_smul, mul_smul_comm])
    (by intros; simp [star_add, add_dotProduct, mul_add])
    (by intros; simp only [star_smul, star_trivial, smul_dotProduct, mul_smul_comm])

/-- The **Schrödinger operator** of `y ∈ 𝔸_f^n` above `e ∈ 𝔸_f`: the linear operator
`(ρ(y) Ψ)(x) = ψ₀(½ e · y* (2x + y)) · Ψ(x + y)` on functions on `𝔸_f^n`, where `ψ₀` is the
self-dual character of the Weil data and `y* z = Σ_i conj y_i · z_i`.
This specializes `LinearMap.polarizedSchroedinger` over `ℤ` with pairing
`B(u, v) = e · v* u` at the coordinates `(½ B(y, y), (y, y))`. -/
def schrodingerAct (e : FiniteAdeleRing (𝓞 E) E) (y : n → FiniteAdeleRing (𝓞 E) E) :
    Module.End ℂ ((n → FiniteAdeleRing (𝓞 E) E) → ℂ) :=
  (schrodingerPairing (n := n) e).polarizedSchroedinger
    (Circle.coeHom.compAddChar W.selfDualAddChar) ℂ
    ⟨Multiplicative.ofAdd (algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ *
      (schrodingerPairing (n := n) e) y y), Multiplicative.ofAdd (y, y)⟩

/-- The value of a Schrödinger operator. -/
@[simp]
theorem schrodingerAct_apply (e : FiniteAdeleRing (𝓞 E) E) (y : n → FiniteAdeleRing (𝓞 E) E)
    (Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ) (x : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerAct e y Ψ x = W.selfDualAddChar
      (algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ * e * (star y ⬝ᵥ (2 • x + y))) * Ψ (x + y) := by
  rw [schrodingerAct, LinearMap.polarizedSchroedinger_apply]
  -- Unwrap the composed character and scalar action to compare the two phase arguments.
  change (W.selfDualAddChar (_ + _) : ℂ) * Ψ (x + y) = _
  congr 2
  have h2 : 2 * algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ = 1 :=
    ofNat_mul_algebraMap_inv two_ne_zero
  congr 1
  -- Evaluate the private pairing after removing the character and Circle coercion.
  change algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ * (e * (star y ⬝ᵥ y)) +
    e * (star y ⬝ᵥ x) = _
  simp only [two_nsmul, dotProduct_add]
  linear_combination -(e * (star y ⬝ᵥ x)) * h2

/-- The Schrödinger operator of `0` is the identity. -/
@[simp]
theorem schrodingerAct_zero (e : FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerAct e (0 : n → FiniteAdeleRing (𝓞 E) E) = 1 := by
  refine LinearMap.ext fun Ψ ↦ funext fun x ↦ ?_
  simp

variable {e : FiniteAdeleRing (𝓞 E) E}

/-- **The Heisenberg law** of the Schrödinger model. For an idempotent `e` with `e · conj e = 0`,
the operators compose up to the finite Heisenberg datum `β_f(a, b) = ψ₀(½ b* a)` of the parts of
`y` and `y'` at `e' = e + conj e`: `ρ(y) ρ(y') = β_f(e' y, e' y') ρ(y + y')`. -/
theorem schrodingerAct_mul_schrodingerAct (he : IsIdempotentElem e) (hc : e * star e = 0)
    (y y' : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerAct e y * W.schrodingerAct e y' =
      (W.selfDualAddChar (algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ *
        (star ((e + star e) • y') ⬝ᵥ ((e + star e) • y))) : ℂ) •
        W.schrodingerAct e (y + y') := by
  refine LinearMap.ext fun Ψ ↦ funext fun x ↦ ?_
  set h := algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ with hh
  have hstar_h : star h = h := by rw [hh, ← algebraMap_star_comm, star_inv₀, star_ofNat]
  -- The two phases on the left are the phases on the right times `ψ₀(s + conj s)`, for
  -- `s = -½ e · y* y'`.
  have key : h * e * (star y ⬝ᵥ (2 • x + y)) + h * e * (star y' ⬝ᵥ (2 • (x + y) + y')) =
      (h * (star ((e + star e) • y') ⬝ᵥ ((e + star e) • y)) +
        h * e * (star (y + y') ⬝ᵥ (2 • x + (y + y')))) +
        (-(h * e * (star y ⬝ᵥ y')) + star (-(h * e * (star y ⬝ᵥ y')))) := by
    rw [star_neg, star_mul, star_mul, hstar_h, ← Matrix.star_dotProduct]
    simp only [star_add, star_smul, star_star, smul_dotProduct, dotProduct_smul, add_dotProduct,
      dotProduct_add, smul_add, two_nsmul, smul_eq_mul]
    linear_combination (-(h * (star y' ⬝ᵥ y))) * he.eq - (2 * h * (star y' ⬝ᵥ y)) * hc -
      (h * (star y' ⬝ᵥ y)) * he.star.eq
  have h2 : 2 * h = 1 := ofNat_mul_algebraMap_inv two_ne_zero
  have hphase : (h * (e * (star y ⬝ᵥ y)) + h * (e * (star y' ⬝ᵥ y')) +
      e * (star y' ⬝ᵥ y)) + e * (star (y + y') ⬝ᵥ x) =
      h * e * (star y ⬝ᵥ (2 • x + y)) +
        h * e * (star y' ⬝ᵥ (2 • (x + y) + y')) := by
    simp only [star_add, add_dotProduct, dotProduct_add, two_nsmul]
    linear_combination -(e * (star y ⬝ᵥ x) + e * (star y' ⬝ᵥ x) +
      e * (star y' ⬝ᵥ y)) * h2
  let ρ := (schrodingerPairing (n := n) e).polarizedSchroedinger
    (Circle.coeHom.compAddChar W.selfDualAddChar) ℂ
  let p (z : n → FiniteAdeleRing (𝓞 E) E) :
      (schrodingerPairing (n := n) e).polarizedForm.bilinearFactorSet.Extension :=
    ⟨Multiplicative.ofAdd (h * (schrodingerPairing (n := n) e) z z), Multiplicative.ofAdd (z, z)⟩
  -- Identify the specialized operators with their defining representation coordinates.
  change (ρ (p y) * ρ (p y')) Ψ x = _
  rw [← map_mul, LinearMap.polarizedSchroedinger_apply]
  simp only [TauCeti.FactorSet.Extension.mul_left, TauCeti.FactorSet.Extension.mul_right,
    TauCeti.trivialMulDistribMulAction_smul, LinearMap.BilinMap.bilinearFactorSet_apply,
    LinearMap.polarizedForm_apply, toAdd_mul, toAdd_ofAdd]
  -- Evaluate the private pairing and coordinates after the generic extension product.
  change (W.selfDualAddChar ((h * (e * (star y ⬝ᵥ y)) + h * (e * (star y' ⬝ᵥ y')) +
    e * (star y' ⬝ᵥ y)) + e * (star (y + y') ⬝ᵥ x)) : ℂ) * Ψ (x + (y + y')) = _
  rw [hphase, key, AddChar.map_add_eq_mul (x := _ + _),
    W.selfDualAddChar_add_star, mul_one, AddChar.map_add_eq_mul]
  simp only [Circle.coe_mul, LinearMap.smul_apply, schrodingerAct_apply, Pi.smul_apply,
    smul_eq_mul, mul_assoc, hh]

/-- **The Heisenberg law** of the Schrödinger model, applied to a function. For an idempotent `e`
with `e · conj e = 0` and `e' = e + conj e`, `ρ(y) (ρ(y') Ψ) = β_f(e' y, e' y') ρ(y + y') Ψ`. -/
theorem schrodingerAct_schrodingerAct_apply (he : IsIdempotentElem e) (hc : e * star e = 0)
    (y y' : n → FiniteAdeleRing (𝓞 E) E) (Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ) :
    W.schrodingerAct e y (W.schrodingerAct e y' Ψ) =
      (W.selfDualAddChar (algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ *
        (star ((e + star e) • y') ⬝ᵥ ((e + star e) • y))) : ℂ) •
        W.schrodingerAct e (y + y') Ψ := by
  have h := LinearMap.congr_fun (W.schrodingerAct_mul_schrodingerAct he hc y y') Ψ
  rwa [mul_apply_eq_comp, LinearMap.smul_apply] at h

/-- **The Schrödinger operators in the normalisation of the lattice.** For an idempotent `e` with
`e · conj e = 0`, the operator of `y` corrected by the semicharacter of `e' y`, `e' = e + conj e`,
is `Ψ ↦ (x ↦ ψ₀(y* e (x + c₀ y)) · Ψ(x + y))`, where `c₀ = (1 − j⁻¹)/2`. -/
theorem semichar_smul_schrodingerAct (he : IsIdempotentElem e) (hc : e * star e = 0)
    (y : n → FiniteAdeleRing (𝓞 E) E) (Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ) :
    (W.semichar ((e + star e) • y) : ℂ) • W.schrodingerAct e y Ψ = fun x ↦
      W.selfDualAddChar (star y ⬝ᵥ
        (e • (x + algebraMap E (FiniteAdeleRing (𝓞 E) E) W.traceOne • y))) * Ψ (x + y) := by
  refine funext fun x ↦ ?_
  set h := algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ with hh
  set c := algebraMap E (FiniteAdeleRing (𝓞 E) E) W.traceOne
  have hstar_h : star h = h := by rw [hh, ← algebraMap_star_comm, star_inv₀, star_ofNat]
  have h2 : 2 * h = 1 := ofNat_mul_algebraMap_inv two_ne_zero
  have hcc : c + star c = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  have hk : algebraMap E (FiniteAdeleRing (𝓞 E) E) (W.traceOne / 2) = c * h := by
    rw [div_eq_mul_inv, map_mul]
  -- The semicharacter is written with the sum `Σ_i conj z_i · z_i`, which is `z* z`.
  have hsum : ∑ i, star (((e + star e) • y) i) * ((e + star e) • y) i =
      star ((e + star e) • y) ⬝ᵥ ((e + star e) • y) := by
    simp only [dotProduct, Pi.star_apply]
  -- The two phases add up to the phase on the right plus `s + conj s`, for
  -- `s = c₀ ½ conj e · y* y`, on which `ψ₀` is trivial.
  have key : c * h * (star ((e + star e) • y) ⬝ᵥ ((e + star e) • y)) +
        h * e * (star y ⬝ᵥ (2 • x + y)) =
      star y ⬝ᵥ (e • (x + c • y)) +
        (c * h * star e * (star y ⬝ᵥ y) + star (c * h * star e * (star y ⬝ᵥ y))) := by
    have hY : star (star y ⬝ᵥ y) = star y ⬝ᵥ y := (Matrix.star_dotProduct y y).symm
    rw [star_mul, star_mul, star_mul, hstar_h, star_star, hY]
    simp only [star_add, star_smul, star_star, smul_dotProduct, dotProduct_smul, dotProduct_add,
      smul_add, two_nsmul, smul_eq_mul]
    linear_combination (c * h * (star y ⬝ᵥ y)) * he.eq + (c * h * (star y ⬝ᵥ y)) * he.star.eq +
      (2 * c * h * (star y ⬝ᵥ y)) * hc + (e * (star y ⬝ᵥ x) + e * (star y ⬝ᵥ y) * c) * h2 -
      (h * (star y ⬝ᵥ y) * e) * hcc
  rw [Pi.smul_apply, schrodingerAct_apply, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
    semichar_apply, ← AddChar.map_add_eq_mul, hk, hsum, key, AddChar.map_add_eq_mul,
    W.selfDualAddChar_add_star, mul_one]

/-- **The box indicator is the vacuum.** Let `e` be the indicator of a set `S` of places
with `e · conj e = 0`, and `y` a vector with `(e + conj e) y` integral. The Schrödinger operator
of `y`, corrected by the semicharacter of `(e + conj e) y`, fixes the indicator of the box
`B_S = {x : e x ∈ Ô^n}`. -/
theorem semichar_smul_schrodingerAct_indicator_integralBox {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {y : n → FiniteAdeleRing (𝓞 E) E}
    (hy : ∀ i, (indicatorOne (K := E) S + star (indicatorOne (K := E) S)) * y i ∈
      integralAdeles (𝓞 E) E) :
    (W.semichar ((indicatorOne (K := E) S + star (indicatorOne (K := E) S)) • y) : ℂ) •
        W.schrodingerAct (indicatorOne S) y
          (((integralBox (K := E) (ι := n) S).toAddSubgroup :
            Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1) =
      ((integralBox (K := E) (ι := n) S).toAddSubgroup :
        Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1 := by
  classical
  set e := indicatorOne (K := E) S
  have he : IsIdempotentElem e := isIdempotentElem_indicatorOne S
  have hmem (z : n → FiniteAdeleRing (𝓞 E) E) :
      z ∈ (integralBox (K := E) (ι := n) S).toAddSubgroup ↔ ∀ i, e * z i ∈ integralAdeles (𝓞 E) E :=
    (mem_integralBox_iff S z).trans <| by
      simp only [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul, e]
  -- `y` is integral at `S`, as `e = e (e + conj e)`.
  have hyS : y ∈ (integralBox (K := E) (ι := n) S).toAddSubgroup := (hmem y).2 fun i ↦ by
    have h := mul_mem (indicatorOne_mem_integralAdeles (K := E) S) (hy i)
    rwa [← mul_assoc, mul_add, he.eq, hc, add_zero] at h
  rw [W.semichar_smul_schrodingerAct he hc]
  refine funext fun x ↦ ?_
  simp only [Set.indicator_apply, SetLike.mem_coe, add_mem_cancel_right hyS]
  split_ifs with hx
  swap
  · rw [mul_zero]
  set c := algebraMap E (FiniteAdeleRing (𝓞 E) E) W.traceOne
  have hcint : c ∈ integralAdeles (𝓞 E) E :=
    (algebraMap_mem_integralAdeles_iff _).2
      ⟨⟨W.traceOne, W.isIntegral_traceOne⟩, RingOfIntegers.map_mk _ _⟩
  -- On the box, the phase is `ψ₀` of the pairing `(e' y)* e (x + c₀ y)` of two integral vectors.
  have hpair : star y ⬝ᵥ (e • (x + c • y)) = star ((e + star e) • y) ⬝ᵥ (e • (x + c • y)) := by
    simp only [star_smul, star_add, star_star, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    linear_combination (-(star y ⬝ᵥ (x + c • y))) * hc - (star y ⬝ᵥ (x + c • y)) * he.eq
  have hint : star y ⬝ᵥ (e • (x + c • y)) ∈ integralAdeles (𝓞 E) E := by
    rw [hpair]
    refine Subalgebra.sum_mem _ fun i _ ↦ mul_mem ?_ ?_
    · rw [Pi.star_apply, NumberField.IsCMField.star_mem_integralAdeles_iff]
      exact hy i
    · rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Pi.smul_apply, smul_eq_mul,
        mul_left_comm]
      exact add_mem ((hmem x).1 hx i) (mul_mem hcint ((hmem y).1 hyS i))
  -- `ψ₀` is trivial on `Ô`, which is self-dual for it.
  rw [(by simpa using (W.forall_selfDualAddChar_mul_eq_one_iff _).2 hint 1 (one_mem _) :
    W.selfDualAddChar _ = 1), Circle.coe_one, mul_one]

/-- Let `e` be the indicator of a set `S` of places with `e · conj e = 0`. On a function
depending only on its projection to `S`, a vector `e y` acts by **translation**:
`ρ(e y) Ψ = Ψ(· + y)`. -/
theorem schrodingerAct_smul {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} (hΨ : ∀ x, Ψ (projectPlaces S x) = Ψ x)
    (y : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerAct (indicatorOne S) (indicatorOne (K := E) S • y) Ψ =
      fun x ↦ Ψ (x + y) := by
  set e := indicatorOne (K := E) S
  have he : IsIdempotentElem e := isIdempotentElem_indicatorOne S
  have hΨe (x : n → FiniteAdeleRing (𝓞 E) E) : Ψ (e • x) = Ψ x := by
    rw [← projectPlaces_eq_smul, hΨ]
  refine funext fun x ↦ ?_
  have hphase : algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹ * e *
      (star (e • y) ⬝ᵥ (2 • x + e • y)) = 0 := by
    rw [star_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_assoc _ e, hc, mul_zero,
      zero_mul]
  rw [schrodingerAct_apply, hphase, AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
    ← hΨe, smul_add, smul_smul, he.eq, ← smul_add, hΨe]

/-- Let `e` be the indicator of a set `S` of places with `e · conj e = 0`. On a function
depending only on its projection to `S`, a vector `conj e · y` at the conjugate places acts by
**multiplication by a character**: `(ρ(conj e · y) Ψ)(x) = ψ₀(y* e x) · Ψ(x)`. -/
theorem schrodingerAct_star_smul {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} (hΨ : ∀ x, Ψ (projectPlaces S x) = Ψ x)
    (y : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerAct (indicatorOne S) (star (indicatorOne (K := E) S) • y) Ψ =
      fun x ↦ W.selfDualAddChar (star y ⬝ᵥ (indicatorOne (K := E) S • x)) * Ψ x := by
  set e := indicatorOne (K := E) S
  have he : IsIdempotentElem e := isIdempotentElem_indicatorOne S
  have hΨe (x : n → FiniteAdeleRing (𝓞 E) E) : Ψ (e • x) = Ψ x := by
    rw [← projectPlaces_eq_smul, hΨ]
  refine funext fun x ↦ ?_
  set h := algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹
  have h2 : 2 * h = 1 := ofNat_mul_algebraMap_inv two_ne_zero
  have hphase : h * e * (star (star e • y) ⬝ᵥ (2 • x + star e • y)) = star y ⬝ᵥ (e • x) := by
    simp only [star_smul, star_star, smul_dotProduct, dotProduct_smul, dotProduct_add,
      two_nsmul, smul_eq_mul]
    linear_combination (2 * h * (star y ⬝ᵥ x)) * he.eq + (e * (star y ⬝ᵥ x)) * h2 +
      (h * e * (star y ⬝ᵥ y)) * hc
  have hpart : Ψ (x + star e • y) = Ψ x := by
    rw [← hΨe, smul_add, smul_smul, hc, zero_smul, add_zero, hΨe]
  rw [schrodingerAct_apply, hphase, hpart]

/-- **Schrödinger operators under a ring endomorphism of `ℂ`.** Let `σ` satisfy
`σ(ψ₀(z)) = ψ₀(a * conj a * z)` for every `z ∈ 𝔸_f`, where `a ∈ 𝔸_f` is `1` at every place of `S`.
On a function `Ψ` depending only on its projection to `S`, `σ ∘ ρ(y) Ψ = ρ(a y) (σ ∘ Ψ)`. -/
theorem comp_schrodingerAct {S : Set (HeightOneSpectrum (𝓞 E))} {σ : ℂ →+* ℂ}
    {a : FiniteAdeleRing (𝓞 E) E}
    (hσ : ∀ z, σ (W.selfDualAddChar z) = W.selfDualAddChar (a * star a * z))
    (ha : indicatorOne S * a = indicatorOne S)
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} (hΨ : ∀ x, Ψ (projectPlaces S x) = Ψ x)
    (y : n → FiniteAdeleRing (𝓞 E) E) :
    σ ∘ W.schrodingerAct (indicatorOne S) y Ψ =
      W.schrodingerAct (indicatorOne S) (a • y) (σ ∘ Ψ) := by
  funext x
  set h := algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹
  have hphase : a * star a * (h * indicatorOne S * (star y ⬝ᵥ (2 • x + y))) =
      h * indicatorOne S * (star (a • y) ⬝ᵥ (2 • x + a • y)) := by
    simp only [star_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, two_nsmul, smul_eq_mul]
    linear_combination (h * star a * (star y ⬝ᵥ x + star y ⬝ᵥ x)) * ha
  -- `y` and `a y` agree at the places of `S`, the only ones that `Ψ` sees
  have hpart : Ψ (x + y) = Ψ (x + a • y) := by
    rw [← hΨ (x + y), ← hΨ (x + a • y), projectPlaces_add, projectPlaces_add,
      projectPlaces_eq_smul S (a • y), smul_smul, ha, ← projectPlaces_eq_smul]
  rw [Function.comp_apply, schrodingerAct_apply, schrodingerAct_apply, map_mul, hσ, hphase, hpart,
    Function.comp_apply]

/-- The Schrödinger operators above the indicator of a set `S` of places keep the
functions that are Schwartz–Bruhat above `S`. -/
theorem isSchwartzBruhatAbove_schrodingerAct {S : Set (HeightOneSpectrum (𝓞 E))}
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ)
    (y : n → FiniteAdeleRing (𝓞 E) E) :
    IsSchwartzBruhatAbove S (W.schrodingerAct (indicatorOne S) y Ψ) := by
  set e := indicatorOne (K := E) S
  have he : IsIdempotentElem e := isIdempotentElem_indicatorOne S
  set h := algebraMap E (FiniteAdeleRing (𝓞 E) E) 2⁻¹
  -- `ρ(y) Ψ` is a translate of `Ψ` times a locally constant phase that only sees `e x`.
  have hφ : IsLocallyConstant fun x : n → FiniteAdeleRing (𝓞 E) E ↦
      (W.selfDualAddChar (h * e * (star y ⬝ᵥ (2 • x + y))) : ℂ) := by
    simp only [selfDualAddChar_apply]
    exact (GlobalNumberFields.isLocallyConstant_finiteAdeleAddChar.comp_continuous
      (f := fun x ↦ (W.scaleIdele : FiniteAdeleRing (𝓞 E) E) * (h * e * (star y ⬝ᵥ (2 • x + y))))
      (by fun_prop)).comp _
  have hφe (x : n → FiniteAdeleRing (𝓞 E) E) :
      (W.selfDualAddChar (h * e * (star y ⬝ᵥ (2 • projectPlaces S x + y))) : ℂ) =
        W.selfDualAddChar (h * e * (star y ⬝ᵥ (2 • x + y))) := by
    congr 2
    simp only [projectPlaces_eq_smul, dotProduct_add, dotProduct_smul, two_nsmul, smul_eq_mul]
    linear_combination (2 * h * (star y ⬝ᵥ x)) * he.eq
  have hfun : W.schrodingerAct e y Ψ = fun x ↦
      (W.selfDualAddChar (h * e * (star y ⬝ᵥ (2 • x + y))) : ℂ) * Ψ (x + y) :=
    funext (W.schrodingerAct_apply e y Ψ)
  rw [hfun]
  exact (hΨ.comp_add y).mul_left hφ hφe

/-! ### Translates of the box indicator span the Schwartz–Bruhat functions -/

variable {S : Set (HeightOneSpectrum (𝓞 E))}

/-- Let `e` be the indicator of a set `S` of places with `e · conj e = 0`. On a function
depending only on its projection to `S`, the Schrödinger operator of `e z` after that of
`conj e · y` is the translate by `z` of the twist by the character `x ↦ ψ₀(y* e x)`. -/
private theorem schrodingerAct_smul_schrodingerAct_star_smul
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} (hΨ : ∀ x, Ψ (projectPlaces S x) = Ψ x)
    (y z : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerAct (indicatorOne S) (indicatorOne (K := E) S • z)
        (W.schrodingerAct (indicatorOne S) (star (indicatorOne (K := E) S) • y) Ψ) =
      fun x ↦ W.selfDualAddChar (star y ⬝ᵥ (indicatorOne (K := E) S • (x + z))) * Ψ (x + z) := by
  have hchar (x : n → FiniteAdeleRing (𝓞 E) E) :
      (fun x ↦ (W.selfDualAddChar (star y ⬝ᵥ (indicatorOne (K := E) S • x)) : ℂ) * Ψ x)
        (projectPlaces S x) =
          W.selfDualAddChar (star y ⬝ᵥ (indicatorOne (K := E) S • x)) * Ψ x := by
    dsimp only
    rw [hΨ, projectPlaces_eq_smul, smul_smul, (isIdempotentElem_indicatorOne S).eq]
  rw [W.schrodingerAct_star_smul hc hΨ y, W.schrodingerAct_smul hc hchar]

/-- Let `S` be a set of places disjoint from its conjugate, and `t B_S ⊆ B_S`. The
indicator of every coset `z + t B_S` of the scaled box lies in the span of the Schrödinger
translates `ρ(y) 1_{B_S}` of the box indicator. This is the step of the spanning theorem; the
public `indicator_scaledIntegralBox_sub_mem_span` drops the containment hypothesis. -/
private theorem indicator_scaledIntegralBox_sub_mem_span_of_subset
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {t : (FiniteAdeleRing (𝓞 E) E)ˣ}
    (ht : (scaledIntegralBox (K := E) (ι := n) S t : Set (n → FiniteAdeleRing (𝓞 E) E)) ⊆
      (integralBox (K := E) (ι := n) S : Set (n → FiniteAdeleRing (𝓞 E) E)))
    (z : n → FiniteAdeleRing (𝓞 E) E) :
    (fun x ↦ (scaledIntegralBox (K := E) (ι := n) S t : Set (n → FiniteAdeleRing (𝓞 E) E)).indicator
        (fun _ ↦ (1 : ℂ)) (x - z)) ∈
      Submodule.span ℂ (Set.range fun y ↦ W.schrodingerAct (indicatorOne S) y
        (((integralBox (K := E) (ι := n) S).toAddSubgroup :
          Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1)) := by
  classical
  set box := ((integralBox (K := E) (ι := n) S).toAddSubgroup :
    Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ (1 : ℂ)
  have hbox : ∀ x, box (projectPlaces S x) = box x :=
    (isSchwartzBruhatAbove_integralBox (K := E) (ι := n) S).project_eq
  obtain ⟨Y, hY, hYsum⟩ :=
    W.exists_finset_sum_selfDualAddChar_eq_ite_mem_scaledIntegralBox (n := n) t
  let F (y : n → FiniteAdeleRing (𝓞 E) E) :=
    W.schrodingerAct (indicatorOne S) (indicatorOne (K := E) S • -z)
      (W.schrodingerAct (indicatorOne S) (star (indicatorOne (K := E) S) • y) box)
  -- Each `F y` is a multiple of a single Schrödinger translate, by the Heisenberg law.
  have hF (y : n → FiniteAdeleRing (𝓞 E) E) :
      F y ∈ Submodule.span ℂ (Set.range fun y ↦ W.schrodingerAct (indicatorOne S) y box) := by
    dsimp only [F]
    rw [W.schrodingerAct_schrodingerAct_apply (isIdempotentElem_indicatorOne S) hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hcard : (Y.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hY.card_ne_zero
  suffices heq : (fun x ↦ (scaledIntegralBox (K := E) (ι := n) S t :
      Set (n → FiniteAdeleRing (𝓞 E) E)).indicator (fun _ ↦ (1 : ℂ)) (x - z)) =
        (Y.card : ℂ)⁻¹ • ∑ y ∈ Y, F y by
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ ↦ hF y)
  funext x
  simp only [F, schrodingerAct_smul_schrodingerAct_star_smul W hc hbox, ← sub_eq_add_neg,
    Pi.smul_apply, Finset.sum_apply, ← Finset.sum_mul, smul_eq_mul]
  by_cases hw : x - z ∈ integralBox (K := E) (ι := n) S
  · simp only [hYsum S _ hw, box, Set.indicator_apply, SetLike.mem_coe,
      OpenAddSubgroup.mem_toAddSubgroup, hw]
    split_ifs
    · simp only [mul_one]
      exact (inv_mul_cancel₀ hcard).symm
    · simp
  · -- Off the box both sides vanish by `t B_S ⊆ B_S`.
    have hw' : x - z ∉ scaledIntegralBox (K := E) (ι := n) S t := fun h ↦ hw (ht h)
    simp [box, hw, hw']

/-- The linear map sending finitely supported coefficients to the corresponding combination
of Schrödinger translates of the box indicator above `S`. -/
def schrodingerCombination (S : Set (HeightOneSpectrum (𝓞 E))) :
    ((n → FiniteAdeleRing (𝓞 E) E) →₀ ℂ) →ₗ[ℂ] ((n → FiniteAdeleRing (𝓞 E) E) → ℂ) :=
  Finsupp.linearCombination ℂ fun y ↦ W.schrodingerAct (indicatorOne S) y
    (((integralBox (K := E) (ι := n) S).toAddSubgroup :
      Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1)

/-- The range of the coefficient map is the span of the Schrödinger translates `ρ(y) 1_{B_S}` of
the box indicator. -/
theorem range_schrodingerCombination (S : Set (HeightOneSpectrum (𝓞 E))) :
    LinearMap.range (W.schrodingerCombination (n := n) S) =
      Submodule.span ℂ (Set.range fun y ↦ W.schrodingerAct (indicatorOne S) y
        (((integralBox (K := E) (ι := n) S).toAddSubgroup :
          Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1)) :=
  Finsupp.range_linearCombination _

/-- Evaluate a combination as a finite sum of the Schrödinger translates of the box. -/
theorem schrodingerCombination_apply (S : Set (HeightOneSpectrum (𝓞 E)))
    (c : (n → FiniteAdeleRing (𝓞 E) E) →₀ ℂ) (x : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerCombination S c x = c.sum (fun y a ↦ a * W.schrodingerAct (indicatorOne S) y
      (((integralBox (K := E) (ι := n) S).toAddSubgroup :
        Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1) x) := by
  simp [schrodingerCombination, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]

/-- A single coefficient `a` at `y` gives `a` times the Schrödinger translate `ρ(y) 1_{B_S}`. -/
@[simp]
theorem schrodingerCombination_single (S : Set (HeightOneSpectrum (𝓞 E)))
    (y : n → FiniteAdeleRing (𝓞 E) E) (a : ℂ) :
    W.schrodingerCombination S (Finsupp.single y a) = a • W.schrodingerAct (indicatorOne S) y
      (((integralBox (K := E) (ι := n) S).toAddSubgroup :
        Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1) :=
  Finsupp.linearCombination_single ℂ a y

/-- **Combinations of translates of the box under a ring endomorphism of `ℂ`.** Let `σ` satisfy
`σ(ψ₀(z)) = ψ₀(a * conj a * z)` for every `z ∈ 𝔸_f`, where `a ∈ 𝔸_f` is `1` at every place of `S`.
Then `σ ∘ Σ_y c_y ρ(y) 1_{B_S} = Σ_y σ(c_y) ρ(a y) 1_{B_S}`. -/
theorem comp_schrodingerCombination {σ : ℂ →+* ℂ} {a : FiniteAdeleRing (𝓞 E) E}
    (hσ : ∀ z, σ (W.selfDualAddChar z) = W.selfDualAddChar (a * star a * z))
    (ha : indicatorOne S * a = indicatorOne S) (c : (n → FiniteAdeleRing (𝓞 E) E) →₀ ℂ) :
    σ ∘ W.schrodingerCombination S c =
      W.schrodingerCombination S ((c.mapRange σ (map_zero σ)).mapDomain (a • ·)) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    funext x
    simp
  | add c d hc hd =>
    rw [Finsupp.mapRange_add (map_add σ), Finsupp.mapDomain_add, map_add, map_add, ← hc, ← hd]
    funext x
    simp
  | single y t =>
    have hbox : σ ∘ ((integralBox (K := E) (ι := n) S).toAddSubgroup :
        Set (n → FiniteAdeleRing (𝓞 E) E)).indicator (fun _ ↦ (1 : ℂ)) =
          ((integralBox (K := E) (ι := n) S).toAddSubgroup :
            Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1 := by
      rw [← Set.indicator_comp_of_zero (map_zero σ)]
      simp only [Function.comp_def, map_one]
    have hact := W.comp_schrodingerAct hσ ha (isSchwartzBruhatAbove_integralBox S).project_eq y
    rw [hbox] at hact
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, schrodingerCombination_single,
      schrodingerCombination_single, ← hact]
    funext x
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]

/-- **Schwartz–Bruhat functions are combinations of Schrödinger translates of the box.** Let `S`
be a set of places disjoint from its conjugate. Every function `Ψ` that is Schwartz–Bruhat above
`S` is a finite linear combination `Σ_y c_y ρ(y) 1_{B_S}` of the Schrödinger operators above
`e_S` applied to the indicator of the box `B_S`. -/
theorem mem_range_schrodingerCombination
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) :
    Ψ ∈ LinearMap.range (W.schrodingerCombination S) := by
  rw [range_schrodingerCombination]
  apply hΨ.mem_of_indicator_scaledIntegralBox_sub_mem
  intro _ _
  refine ⟨Set.univ, Filter.univ_mem, fun t z ht _ ↦ ?_⟩
  exact W.indicator_scaledIntegralBox_sub_mem_span_of_subset hc
    (fun _ hx ↦ TauCeti.scaledIntegralBox_le_integralBox (fun v _ ↦ mem_integralAdeles.mp ht v) hx)
    z

/-- Every combination of Schrödinger translates of the box indicator is Schwartz–Bruhat
above `S`. -/
@[simp]
theorem isSchwartzBruhatAbove_schrodingerCombination (S : Set (HeightOneSpectrum (𝓞 E)))
    (c : (n → FiniteAdeleRing (𝓞 E) E) →₀ ℂ) :
    IsSchwartzBruhatAbove S (W.schrodingerCombination S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa only [map_add] using hc.add hd
  | single y a =>
    rw [schrodingerCombination_single]
    exact (W.isSchwartzBruhatAbove_schrodingerAct (isSchwartzBruhatAbove_integralBox S) y).smul a

/-- **The Schwartz–Bruhat functions are the combinations of Schrödinger translates of the box.**
For a set `S` of places disjoint from its conjugate, a function is Schwartz–Bruhat above `S`
exactly when it is a finite linear combination `Σ_y c_y ρ(y) 1_{B_S}`. -/
theorem mem_range_schrodingerCombination_iff
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} :
    Ψ ∈ LinearMap.range (W.schrodingerCombination S) ↔ IsSchwartzBruhatAbove S Ψ := by
  refine ⟨?_, W.mem_range_schrodingerCombination hc⟩
  rintro ⟨c, rfl⟩
  exact W.isSchwartzBruhatAbove_schrodingerCombination S c

/-- **Cosets of scaled boxes.** Let `S` be a set of places disjoint from its conjugate. For every
finite idele `t`, the indicator of every coset `z + t B_S` of the scaled box lies in the span of
the Schrödinger translates `ρ(y) 1_{B_S}` of the box indicator. -/
theorem indicator_scaledIntegralBox_sub_mem_span
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (t : (FiniteAdeleRing (𝓞 E) E)ˣ) (z : n → FiniteAdeleRing (𝓞 E) E) :
    (fun x ↦ (scaledIntegralBox (K := E) (ι := n) S t : Set (n → FiniteAdeleRing (𝓞 E) E)).indicator
        (fun _ ↦ (1 : ℂ)) (x - z)) ∈
      Submodule.span ℂ (Set.range fun y ↦ W.schrodingerAct (indicatorOne S) y
        (((integralBox (K := E) (ι := n) S).toAddSubgroup :
          Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1)) := by
  have h := (isSchwartzBruhatAbove_scaledIntegralBox (K := E) (ι := n) S t).comp_add (-z)
  simp only [← sub_eq_add_neg] at h
  rw [← range_schrodingerCombination]
  exact W.mem_range_schrodingerCombination hc h

section Products

variable {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] {e : n₁ ⊕ n₂ ≃ n}

/-- Schrödinger operators act factorwise on products of functions: with `y = (y₁, y₂)` joined
along `e`, `ρ(y₁) Ψ₁ (x₁) · ρ(y₂) Ψ₂ (x₂) = ρ(y) (Ψ₁ ⊠ Ψ₂) (x)`. -/
theorem schrodingerAct_mul_schrodingerAct_comp (a : FiniteAdeleRing (𝓞 E) E)
    (y₁ : n₁ → FiniteAdeleRing (𝓞 E) E) (y₂ : n₂ → FiniteAdeleRing (𝓞 E) E)
    (Ψ₁ : (n₁ → FiniteAdeleRing (𝓞 E) E) → ℂ) (Ψ₂ : (n₂ → FiniteAdeleRing (𝓞 E) E) → ℂ)
    (x : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerAct a y₁ Ψ₁ (x ∘ e ∘ Sum.inl) * W.schrodingerAct a y₂ Ψ₂ (x ∘ e ∘ Sum.inr) =
      W.schrodingerAct a (Sum.elim y₁ y₂ ∘ e.symm)
        (fun x ↦ Ψ₁ (x ∘ e ∘ Sum.inl) * Ψ₂ (x ∘ e ∘ Sum.inr)) x := by
  have hdot : star (Sum.elim y₁ y₂ ∘ e.symm) ⬝ᵥ (2 • x + Sum.elim y₁ y₂ ∘ e.symm) =
      star y₁ ⬝ᵥ (2 • (x ∘ e ∘ Sum.inl) + y₁) + star y₂ ⬝ᵥ (2 • (x ∘ e ∘ Sum.inr) + y₂) := by
    simp [dotProduct, ← e.sum_comp]
  have hx₁ : x ∘ e ∘ Sum.inl + y₁ = (x + Sum.elim y₁ y₂ ∘ e.symm) ∘ e ∘ Sum.inl := by ext; simp
  have hx₂ : x ∘ e ∘ Sum.inr + y₂ = (x + Sum.elim y₁ y₂ ∘ e.symm) ∘ e ∘ Sum.inr := by ext; simp
  simp only [schrodingerAct_apply, hdot, mul_add, AddChar.map_add_eq_mul, hx₁, hx₂,
    Circle.coe_mul]
  ring

/-- The product `Ψ₁(x₁) Ψ₂(x₂)` of two combinations of translates of the box is the combination of
the translates by the joined vectors, with the products of the coefficients. -/
theorem schrodingerCombination_mul_comp (c₁ : (n₁ → FiniteAdeleRing (𝓞 E) E) →₀ ℂ)
    (c₂ : (n₂ → FiniteAdeleRing (𝓞 E) E) →₀ ℂ) (x : n → FiniteAdeleRing (𝓞 E) E) :
    W.schrodingerCombination S c₁ (x ∘ e ∘ Sum.inl) *
        W.schrodingerCombination S c₂ (x ∘ e ∘ Sum.inr) =
      W.schrodingerCombination S (c₁.sum fun y₁ a₁ ↦ c₂.sum fun y₂ a₂ ↦
        Finsupp.single (Sum.elim y₁ y₂ ∘ e.symm) (a₁ * a₂)) x := by
  simp only [map_finsuppSum, schrodingerCombination_single]
  simp only [schrodingerCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [mul_mul_mul_comm, schrodingerAct_mul_schrodingerAct_comp]
  simp only [OpenAddSubgroup.coe_toAddSubgroup, indicator_integralBox_comp]

/-- `Θ(x) = Ψ₁(x₁) Ψ₂(x₂)` is Schwartz–Bruhat above `S` if `Ψ₁` and `Ψ₂` are. -/
theorem mul_comp_mem_range_schrodingerCombination
    {Ψ₁ : (n₁ → FiniteAdeleRing (𝓞 E) E) → ℂ} {Ψ₂ : (n₂ → FiniteAdeleRing (𝓞 E) E) → ℂ}
    (h₁ : Ψ₁ ∈ LinearMap.range (W.schrodingerCombination S))
    (h₂ : Ψ₂ ∈ LinearMap.range (W.schrodingerCombination S)) :
    (fun x : n → FiniteAdeleRing (𝓞 E) E ↦ Ψ₁ (x ∘ e ∘ Sum.inl) * Ψ₂ (x ∘ e ∘ Sum.inr)) ∈
      LinearMap.range (W.schrodingerCombination S) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨_, funext fun x ↦ (W.schrodingerCombination_mul_comp c₁ c₂ x).symm⟩

end Products

end TauCeti.WeilData
