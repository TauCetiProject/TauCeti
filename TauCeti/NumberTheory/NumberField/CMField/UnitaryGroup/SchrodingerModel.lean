/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Group.AddChar.Quotient
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles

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
  (`TauCeti.WeilData.schrodingerAct_mul_schrodingerAct`);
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
* conversely, every function that is Schwartz–Bruhat above `S` is a finite combination
  `Σ_y c_y ρ(y) 1_{B_S}` of Schrödinger translates of the box indicator
  (`TauCeti.WeilData.mem_span_schrodingerAct_indicator_integralBox`).

The last statement reduces, through the coset criterion
`IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.mem_of_indicator_scaledIntegralBox_mem`,
to the indicator of a coset `z + t B_S` of a scaled box, `t` an integral finite idele
(`TauCeti.WeilData.indicator_scaledIntegralBox_sub_mem_span`). On `B_S` the indicator of `t B_S`
is an average of characters `w ↦ ψ₀(y* e_S w)` over the finite group `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`
(`TauCeti.WeilData.exists_finset_sum_selfDualAddChar_eq_ite`), by orthogonality of characters and
self-duality of `Ô` for `ψ₀` (`TauCeti.WeilData.sum_selfDualAddChar_star_dotProduct_eq_ite`); the
twisted box indicators are character operators `ρ(conj e_S · y)` of the box, and translation by
`z` is `ρ(e_S z)`.

The box indicator is the vacuum of this model; these laws are the computations behind the vectors
of the space of data named by Schwartz–Bruhat functions. The phases are compared through the
triviality of `ψ₀` on the elements `z + conj z` (`TauCeti.WeilData.selfDualAddChar_add_star`).

## Main definitions

* `TauCeti.WeilData.schrodingerAct W e y`: the Schrödinger operator `ρ(y)` above `e`.

## Main results

* `TauCeti.WeilData.mem_span_schrodingerAct_indicator_integralBox`: the Schrödinger translates of
  the box indicator span the Schwartz–Bruhat functions above `S`.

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

/-- **Orthogonality of the characters of `Ôⁿ` modulo `conj t · Ôⁿ`.** Let `t` be a finite adele,
`H` a subgroup of finite index of the integral vectors `Ôⁿ` contained in `conj t · Ôⁿ`, and `a` a
vector with `t a` integral, so that `u ↦ ψ₀(u* a)` is a character of `Ôⁿ ⧸ H`. Its values at
representatives of the cosets of `H` sum to the index of `H` if `a` is integral, and to `0`
otherwise, by self-duality of `Ô` for `ψ₀`. -/
theorem sum_selfDualAddChar_star_dotProduct_eq_ite (t : FiniteAdeleRing (𝓞 E) E)
    (H : AddSubgroup (piIntegralAdeles (𝓞 E) E n)) [Fintype (piIntegralAdeles (𝓞 E) E n ⧸ H)]
    (hH : ∀ u ∈ H, ∃ v ∈ piIntegralAdeles (𝓞 E) E n,
      (u : n → FiniteAdeleRing (𝓞 E) E) = star t • v)
    (a : n → FiniteAdeleRing (𝓞 E) E) (ha : ∀ i, t * a i ∈ integralAdeles (𝓞 E) E)
    [Decidable (∀ i, a i ∈ integralAdeles (𝓞 E) E)] :
    ∑ q : piIntegralAdeles (𝓞 E) E n ⧸ H,
        (W.selfDualAddChar (star (q.out : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) : ℂ) =
      if ∀ i, a i ∈ integralAdeles (𝓞 E) E then (Fintype.card (piIntegralAdeles (𝓞 E) E n ⧸ H) : ℂ)
      else 0 := by
  classical
  -- `ψ₀` is trivial on `Ô`.
  have hone {c : FiniteAdeleRing (𝓞 E) E} (hc : c ∈ integralAdeles (𝓞 E) E) :
      W.selfDualAddChar c = 1 := by
    simpa using (W.forall_selfDualAddChar_mul_eq_one_iff c).2 hc 1 (one_mem _)
  have hint {v b : n → FiniteAdeleRing (𝓞 E) E} (hv : v ∈ piIntegralAdeles (𝓞 E) E n)
      (hb : ∀ i, b i ∈ integralAdeles (𝓞 E) E) : star v ⬝ᵥ b ∈ integralAdeles (𝓞 E) E :=
    Subalgebra.sum_mem _ fun i _ ↦ mul_mem
      (NumberField.IsCMField.star_mem_integralAdeles_iff.2 (mem_piIntegralAdeles.1 hv i)) (hb i)
  let χ : AddChar (piIntegralAdeles (𝓞 E) E n) ℂ :=
    (Circle.coeHom.compAddChar W.selfDualAddChar).compAddMonoidHom
      (AddMonoidHom.mk' (fun u ↦ star (u : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) fun u v ↦ by
        simp only [AddSubgroup.coe_add, star_add, add_dotProduct])
  -- `χ` is by construction the coercion to `ℂ` of `ψ₀` composed with `u ↦ u* a`.
  have hχ (u : piIntegralAdeles (𝓞 E) E n) :
      χ u = W.selfDualAddChar (star (u : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) := (rfl)
  -- `χ` is trivial on `H`: there `u* a = v* (t a)` with `v` integral.
  have hχH : ∀ u ∈ H, χ u = 1 := by
    intro u hu
    obtain ⟨v, hv, huv⟩ := hH u hu
    have hb (i : n) : (t • a) i ∈ integralAdeles (𝓞 E) E := by
      rw [Pi.smul_apply, smul_eq_mul]
      exact ha i
    rw [hχ, huv, star_smul, star_star, smul_dotProduct, ← dotProduct_smul, hone (hint hv hb),
      Circle.coe_one]
  -- `χ` is trivial exactly when `a` is integral, by self-duality of `Ô`.
  have hχ0 : χ = 0 ↔ ∀ i, a i ∈ integralAdeles (𝓞 E) E := by
    rw [AddChar.eq_zero_iff]
    refine ⟨fun h i ↦ (W.forall_selfDualAddChar_mul_eq_one_iff (a i)).1 fun c hc ↦ ?_,
      fun h u ↦ by rw [hχ, hone (hint u.property h), Circle.coe_one]⟩
    have hmem : Pi.single i (star c) ∈ piIntegralAdeles (𝓞 E) E n := by
      rw [mem_piIntegralAdeles]
      intro j
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
        exact NumberField.IsCMField.star_mem_integralAdeles_iff.2 hc
      · rw [Pi.single_eq_of_ne hj]
        exact zero_mem _
    have hu := h ⟨_, hmem⟩
    rwa [hχ, ← Pi.single_star, star_star, single_dotProduct, mul_comm, Circle.coe_eq_one] at hu
  simp_rw [← hχ]
  rw [AddChar.sum_quotient_out_eq_ite H χ hχH]
  exact if_congr hχ0 rfl rfl

variable {S : Set (HeightOneSpectrum (𝓞 E))}

open Classical in
/-- **Finite Fourier expansion of the scaled box.** For every finite idele `t` there is a
nonempty finite set `Y` of vectors such that on the box `B_S` the characters
`w ↦ ψ₀(y* e_S w)`, `y ∈ Y`, sum to `#Y` times the indicator of the scaled box `t B_S`. The
vectors are `conj t⁻¹ u` for representatives `u` of `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`. -/
theorem exists_finset_sum_selfDualAddChar_eq_ite (t : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ∃ Y : Finset (n → FiniteAdeleRing (𝓞 E) E), Y.Nonempty ∧
      ∀ w ∈ integralBox (K := E) (ι := n) S,
        ∑ y ∈ Y, (W.selfDualAddChar (star y ⬝ᵥ (indicatorOne (K := E) S • w)) : ℂ) =
          if w ∈ scaledIntegralBox (K := E) (ι := n) S t then (Y.card : ℂ) else 0 := by
  classical
  set e := indicatorOne (K := E) S
  set s : FiniteAdeleRing (𝓞 E) E := star ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    FiniteAdeleRing (𝓞 E) E)
  set L := piIntegralAdeles (𝓞 E) E n
  -- The finite group `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`: the subgroup is open in the compact group `Ôⁿ`.
  let H := (L.comap (DistribSMul.toAddMonoidHom _ s)).addSubgroupOf L
  have hHopen : IsOpen (H : Set L) := AddSubgroup.addSubgroupOf_isOpen L _
    ((isOpen_piIntegralAdeles _ _ _).preimage (continuous_const_smul _))
  have : CompactSpace L := isCompact_iff_compactSpace.1 <| by
    rw [coe_piIntegralAdeles]
    exact isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
  have : Fintype (L ⧸ H) := @Fintype.ofFinite _ (AddSubgroup.quotient_finite_of_isOpen H hHopen)
  have hH : ∀ u ∈ H, ∃ v ∈ L,
      (u : n → FiniteAdeleRing (𝓞 E) E) = star (t : FiniteAdeleRing (𝓞 E) E) • v := by
    intro u hu
    refine ⟨s • (u : n → FiniteAdeleRing (𝓞 E) E), AddSubgroup.mem_addSubgroupOf.1 hu, ?_⟩
    rw [smul_smul, ← star_mul, Units.inv_mul, star_one, one_smul]
  -- `Y` is the image of the representatives under the injective map `u ↦ conj t⁻¹ u`.
  let y (q : L ⧸ H) : n → FiniteAdeleRing (𝓞 E) E := s • (q.out : n → FiniteAdeleRing (𝓞 E) E)
  have hy : Function.Injective y := by
    intro q q' hqq'
    have hs : IsUnit s := (Units.isUnit _).star
    exact Quotient.out_injective (Subtype.ext (hs.smul_left_cancel.1 hqq'))
  refine ⟨Finset.univ.image y, Finset.univ_nonempty.image y, fun w hw ↦ ?_⟩
  rw [Finset.sum_image fun q _ q' _ h ↦ hy h, Finset.card_image_of_injective _ hy,
    Finset.card_univ]
  -- The character of `y q` at `e w` is `ψ₀(q* a)` for `a = t⁻¹ e w`, with `t a = e w` integral.
  have hterm (q : L ⧸ H) : star (y q) ⬝ᵥ (e • w) =
      star (q.out : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ
        ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) • e • w := by
    rw [star_smul, star_star, smul_dotProduct, ← dotProduct_smul]
  have ha (i : n) : (t : FiniteAdeleRing (𝓞 E) E) * (((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) :
      FiniteAdeleRing (𝓞 E) E) • e • w) i ∈ integralAdeles (𝓞 E) E := by
    have hi := (mem_integralBox_iff S w).1 hw i
    rw [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul] at hi
    rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul, Pi.smul_apply,
      smul_eq_mul]
  have hscaled : w ∈ scaledIntegralBox (K := E) (ι := n) S t ↔
      ∀ i, (((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) • e • w) i ∈
        integralAdeles (𝓞 E) E := by
    simp only [mem_scaledIntegralBox, mem_integralBox_iff, projectPlaces_eq_smul, Units.smul_def,
      Pi.smul_apply, smul_eq_mul]
    exact forall_congr' fun i ↦ by rw [mul_left_comm]
  simp_rw [hterm]
  rw [W.sum_selfDualAddChar_star_dotProduct_eq_ite (t : FiniteAdeleRing (𝓞 E) E) H hH _ ha]
  exact if_congr hscaled.symm rfl rfl

/-- Let `e` be the indicator of a set `S` of places with `e · conj e = 0`. On a function
depending only on its projection to `S`, the Schrödinger operator of `e z` after that of
`conj e · y` is the translate by `z` of the twist by the character `x ↦ ψ₀(y* e x)`. -/
theorem schrodingerAct_smul_schrodingerAct_star_smul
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

/-- Let `S` be a set of places disjoint from its conjugate, and `t` an integral finite idele. The
indicator of every coset `z + t B_S` of the scaled box is a finite combination of Schrödinger
translates `ρ(y) 1_{B_S}` of the box indicator: it is an average of the translates by `z` of the
box indicator twisted by characters `x ↦ ψ₀(y* e_S x)`
(`exists_finset_sum_selfDualAddChar_eq_ite`). -/
theorem indicator_scaledIntegralBox_sub_mem_span
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {t : (FiniteAdeleRing (𝓞 E) E)ˣ} (ht : (t : FiniteAdeleRing (𝓞 E) E) ∈ integralAdeles (𝓞 E) E)
    (z : n → FiniteAdeleRing (𝓞 E) E) :
    (fun x ↦ (scaledIntegralBox (K := E) (ι := n) S t : Set (n → FiniteAdeleRing (𝓞 E) E)).indicator
        (fun _ ↦ (1 : ℂ)) (x - z)) ∈
      Submodule.span ℂ (Set.range fun y ↦ W.schrodingerAct (indicatorOne S) y
        (((integralBox (K := E) (ι := n) S).toAddSubgroup :
          Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1)) := by
  classical
  set box := ((integralBox (K := E) (ι := n) S).toAddSubgroup :
    Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ (1 : ℂ)
  have hbox (x : n → FiniteAdeleRing (𝓞 E) E) : box (projectPlaces S x) = box x := by
    simp only [box, Set.indicator_apply, SetLike.mem_coe, OpenAddSubgroup.mem_toAddSubgroup,
      projectPlaces_mem_integralBox]
  obtain ⟨Y, hY, hYsum⟩ := W.exists_finset_sum_selfDualAddChar_eq_ite (S := S) (n := n) t
  let F (y : n → FiniteAdeleRing (𝓞 E) E) :=
    W.schrodingerAct (indicatorOne S) (indicatorOne (K := E) S • -z)
      (W.schrodingerAct (indicatorOne S) (star (indicatorOne (K := E) S) • y) box)
  -- Each `F y` is a multiple of a single Schrödinger translate, by the Heisenberg law.
  have hF (y : n → FiniteAdeleRing (𝓞 E) E) :
      F y ∈ Submodule.span ℂ (Set.range fun y ↦ W.schrodingerAct (indicatorOne S) y box) := by
    have hmul := LinearMap.congr_fun (W.schrodingerAct_mul_schrodingerAct
      (isIdempotentElem_indicatorOne S) hc (indicatorOne (K := E) S • -z)
        (star (indicatorOne (K := E) S) • y)) box
    rw [mul_apply_eq_comp, LinearMap.smul_apply] at hmul
    dsimp only [F]
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hcard : (Y.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hY.card_ne_zero
  suffices heq : (fun x ↦ (scaledIntegralBox (K := E) (ι := n) S t :
      Set (n → FiniteAdeleRing (𝓞 E) E)).indicator (fun _ ↦ (1 : ℂ)) (x - z)) =
        (Y.card : ℂ)⁻¹ • ∑ y ∈ Y, F y by
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ ↦ hF y)
  funext x
  simp only [F, W.schrodingerAct_smul_schrodingerAct_star_smul hc hbox, ← sub_eq_add_neg,
    Pi.smul_apply, Finset.sum_apply, ← Finset.sum_mul, smul_eq_mul]
  by_cases hw : x - z ∈ integralBox (K := E) (ι := n) S
  · simp only [hYsum _ hw, box, Set.indicator_apply, SetLike.mem_coe,
      OpenAddSubgroup.mem_toAddSubgroup, hw]
    split_ifs
    · simp only [mul_one]
      exact (inv_mul_cancel₀ hcard).symm
    · simp
  · -- Off the box both sides vanish, as `t B_S ⊆ B_S` for integral `t`.
    have hw' : x - z ∉ scaledIntegralBox (K := E) (ι := n) S t := fun h ↦ hw <| by
      rw [mem_integralBox_iff]
      intro i
      have hi := mul_mem ht ((mem_integralBox_iff S _).1 ((mem_scaledIntegralBox S t _).1 h) i)
      rwa [projectPlaces_smul, Pi.smul_apply, Units.smul_def, smul_eq_mul, ← mul_assoc,
        Units.mul_inv, one_mul] at hi
    simp [box, hw, hw']

/-- **Schwartz–Bruhat functions are combinations of Schrödinger translates of the box.** Let `S`
be a set of places disjoint from its conjugate. Every function `Ψ` that is Schwartz–Bruhat above
`S` is a finite linear combination `Σ_y c_y ρ(y) 1_{B_S}` of the Schrödinger operators above
`e_S` applied to the indicator of the box `B_S`. -/
theorem mem_span_schrodingerAct_indicator_integralBox
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → FiniteAdeleRing (𝓞 E) E) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) :
    Ψ ∈ Submodule.span ℂ (Set.range fun y ↦ W.schrodingerAct (indicatorOne S) y
      (((integralBox (K := E) (ι := n) S).toAddSubgroup :
        Set (n → FiniteAdeleRing (𝓞 E) E)).indicator fun _ ↦ 1)) :=
  hΨ.mem_of_indicator_scaledIntegralBox_mem _ fun _ _ ↦
    ⟨Set.univ, Filter.univ_mem, fun _ z ht _ ↦ W.indicator_scaledIntegralBox_sub_mem_span hc ht z⟩

end TauCeti.WeilData
