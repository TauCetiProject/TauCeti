/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitaryWeight
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Primitive Euler factors and central values of Hecke characters

Let `η` be a Hecke character of a number field `K` and `ϖ_v` a uniformizer of `K_v` at each
finite place `v`. The **primitive Euler factor** of `η` at `v` is

`(1 - η(ϖ_v) N(v) ^ (-s))⁻¹` if `η` is unramified at `v`, and `1` otherwise,

where `η(ϖ_v)` is the component of `η` at `v` evaluated on `ϖ_v`. At an unramified place this
value does not depend on the uniformizer, and it is the value of the ideal character of `η` at the
prime `v`. The Euler factors at the ramified places are `1`: their product is the Euler product of
the primitive `L`-function `L(η, s) = ∑_a η(a) N(a) ^ (-s)`, summed over the integral ideals prime
to the conductor.

If `|η| = ‖·‖ ^ σ` (`σ` is the shift of `η`), then `|η(ϖ_v)| = N(v) ^ (-σ)`. Writing
`η = η_u ‖·‖ ^ σ` with `η_u` unitary, the Euler factor at `v` is the factor
`(1 - η_u(v) N(v) ^ (-(s + σ)))⁻¹` of the Euler product of the unitary ideal weight of `η` at
`s + σ`. Hence the Euler product converges unconditionally, to a nonzero value, on the
half-plane `Re s > 1 - σ`.

We say that `η` **has central value** `z` (for the family `ϖ`) when some entire function agrees
with the product of the Euler factors on `Re s > 3/2` and takes the value `z` at `1`. The
predicate is stated for every `η` and every family `ϖ`. Because an entire function is determined
by its values on an open set, such a `z` is unique. It is the central value `L(η, 1)` when the
`ϖ_v` are uniformizers and `η` has weight one, i.e. shift `σ = -1/2`, as for the character of a
CM elliptic curve or its twists by characters of finite order: then the Euler product converges
for `Re s > 3/2`, the central point is `s = 1`, and `z` is the value at `1` of the analytic
continuation of `L(η, s)`, when that continuation exists.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.eulerFactor η ϖ v s`: the primitive Euler factor of
  `η` at `v`, computed with the uniformizers `ϖ`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.HasCentralValue η ϖ z`: the product of the Euler
  factors of `η` agrees on `Re s > 3/2` with an entire function with value `z` at `s = 1`; for
  uniformizers and `η` of weight one, `z` is the central value `L(η, 1)`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.eulerFactor_congr`: at each place, the Euler factor
  depends on the uniformizer only through its valuation.
* `TauCeti.GlobalNumberFields.HeckeCharacter.eulerFactor_eq_idealCharacter`: at an unramified
  prime the Euler factor is `(1 - η(v) N(v) ^ (-s))⁻¹` for the ideal value `η(v)`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.hasProd_eulerFactor`: the Euler product converges
  for `Re s > 1 - σ`, to the Euler product of the unitary ideal weight of `η` at `s + σ`, and
  `TauCeti.GlobalNumberFields.HeckeCharacter.tprod_eulerFactor_ne_zero`: its value is nonzero.
* `TauCeti.GlobalNumberFields.HeckeCharacter.HasCentralValue.unique`: the central value is
  unique.

## References

* D. E. Rohrlich, *On L-functions of elliptic curves and anticyclotomic towers*, Invent. Math. 75
  (1984), 383–408, §1.
* H. Jia, *On L-functions of Hecke characters and anticyclotomic towers*, arXiv:2412.05867, §1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §8.
-/

public section
noncomputable section

open IsDedekindDomain NumberField Complex
open scoped NumberField nonZeroDivisors

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-! ### Euler factors -/

/-- **The primitive Euler factor** of a Hecke character `η` at the finite place `v`, computed
with the family `ϖ` of local elements, meant to be uniformizers: `(1 - η(ϖ_v) N(v) ^ (-s))⁻¹`
when `η` is unramified at `v`, and `1` when `η` is ramified at `v`. For uniformizers, its value
at an unramified place is `(1 - η(v) N(v) ^ (-s))⁻¹` for the ideal value `η(v)`
(`eulerFactor_eq_idealCharacter`). -/
def eulerFactor (η : HeckeCharacter K) (ϖ : (v : HeightOneSpectrum (𝓞 K)) → (v.adicCompletion K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  if η.conductorExponent v = 0 then
    (1 - (η.finiteComponent v (ϖ v) : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹
  else 1

variable {η : HeckeCharacter K} {ϖ ϖ' : (v : HeightOneSpectrum (𝓞 K)) → (v.adicCompletion K)ˣ}
  {v : HeightOneSpectrum (𝓞 K)} {s : ℂ}

/-- The Euler factor at an unramified place. -/
theorem eulerFactor_of_conductorExponent_eq_zero (hv : η.conductorExponent v = 0) :
    η.eulerFactor ϖ v s =
      (1 - (η.finiteComponent v (ϖ v) : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
  simp [eulerFactor, hv]

/-- The Euler factor at a ramified place is `1`. -/
@[simp]
theorem eulerFactor_of_conductorExponent_ne_zero (hv : η.conductorExponent v ≠ 0) :
    η.eulerFactor ϖ v s = 1 := by
  simp [eulerFactor, hv]

/-- The Euler factor at a place dividing the finite conductor is `1`. -/
theorem eulerFactor_of_dvd_finiteConductor (hv : v.asIdeal ∣ η.finiteConductor) :
    η.eulerFactor ϖ v s = 1 :=
  eulerFactor_of_conductorExponent_ne_zero ((η.dvd_finiteConductor_iff v).mp hv)

/-- **Independence of the uniformizer**: the Euler factor at `v` depends on `ϖ_v` only through its
valuation. In particular any two uniformizers give the same Euler factor. -/
theorem eulerFactor_congr
    (h : Valued.v (ϖ v : v.adicCompletion K) = Valued.v (ϖ' v : v.adicCompletion K)) :
    η.eulerFactor ϖ v s = η.eulerFactor ϖ' v s := by
  by_cases hv : η.conductorExponent v = 0
  · rw [eulerFactor_of_conductorExponent_eq_zero hv, eulerFactor_of_conductorExponent_eq_zero hv,
      η.finiteComponent_eq_of_valued_eq hv h]
  · rw [eulerFactor_of_conductorExponent_ne_zero hv, eulerFactor_of_conductorExponent_ne_zero hv]

/-- **The Euler factor through the ideal character**: at a prime `v` not dividing the finite
conductor and a uniformizer `ϖ_v`, the Euler factor is `(1 - η(v) N(v) ^ (-s))⁻¹`, where `η(v)` is
the value of the ideal character of `η` at `v`. -/
theorem eulerFactor_eq_idealCharacter
    (hϖ : Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    (I : idealsPrimeTo ⟨η.finiteConductor, η.finiteConductor_ne_bot, ∅⟩)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = v.asIdeal) (s : ℂ) :
    η.eulerFactor ϖ v s = (1 - (η.idealCharacter I : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
  have hv : v ∉ (⟨η.finiteConductor, η.finiteConductor_ne_bot, ∅⟩ : Modulus K).support :=
    NumberFieldArithmetic.notMem_of_coe_eq_asIdeal I.property hI
  rw [Modulus.mem_support_iff, η.dvd_finiteConductor_iff, not_not] at hv
  rw [eulerFactor_of_conductorExponent_eq_zero hv, η.idealCharacter_apply_prime I v hI _ hϖ]

/-- **The Euler factor through the unitary ideal weight**: for a uniformizer `ϖ_v`, the Euler
factor at every place is `(1 - η_u(v) N(v) ^ (-(s + σ)))⁻¹`, where `η_u(v)` is the unitary ideal
weight of `η` at `v` and `σ` is the shift of `η`. At a ramified place both sides are `1`. -/
theorem eulerFactor_eq_unitaryIdealWeight
    (hϖ : Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1)) (s : ℂ) :
    η.eulerFactor ϖ v s = (1 - η.unitaryIdealWeight.val v.asIdeal /
      (v.asIdeal.absNorm : ℂ) ^ (s + η.shift))⁻¹ := by
  by_cases hv : v.asIdeal ∣ η.finiteConductor
  · rw [eulerFactor_of_dvd_finiteConductor hv, unitaryIdealWeight_apply_of_dvd η hv, zero_div,
      sub_zero, inv_one]
  · have hv' : η.conductorExponent v = 0 := not_not.mp ((η.dvd_finiteConductor_iff v).not.mp hv)
    have hN : (v.asIdeal.absNorm : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_bot
    rw [eulerFactor_of_conductorExponent_eq_zero hv', unitaryIdealWeight_apply_prime η v hv _ hϖ,
      coe_finiteComponent_eq_unitaryPart_mul_cpow η v hϖ, mul_assoc, ← cpow_add _ _ hN,
      div_eq_mul_inv, ← cpow_neg]
    congr 4
    ring

/-- **The Euler factors do not vanish** for a uniformizer `ϖ_v` and `Re s > -σ`, where `σ` is the
shift of `η`: there `|η(ϖ_v) N(v) ^ (-s)| = N(v) ^ (-(Re s + σ)) < 1`. -/
theorem eulerFactor_ne_zero (hϖ : Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    (hs : 0 < s.re + η.shift) : η.eulerFactor ϖ v s ≠ 0 := by
  rw [eulerFactor_eq_unitaryIdealWeight hϖ, ne_eq, inv_eq_zero, sub_eq_zero]
  intro h
  have hneg : -(s + (η.shift : ℂ)).re < 0 := by
    rw [add_re, ofReal_re]
    linarith
  have hlt : ‖η.unitaryIdealWeight.val v.asIdeal / (v.asIdeal.absNorm : ℂ) ^ (s + η.shift)‖ < 1 :=
    (TauCeti.norm_div_absNorm_cpow_le_rpow_neg (a := fun v ↦ η.unitaryIdealWeight.val v.asIdeal)
      (UnitaryIdealWeight.norm_le_one _ _)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v) hneg)
  rw [← h, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- **The Euler product converges.** For uniformizers `ϖ` and `Re s > 1 - σ`, where `σ` is the
shift of `η`, the product of the Euler factors of `η` converges unconditionally to the Euler
product of the unitary ideal weight of `η` at `s + σ`. -/
theorem hasProd_eulerFactor (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    (hs : 1 < s.re + η.shift) :
    HasProd (fun v ↦ η.eulerFactor ϖ v s)
      (TauCeti.primeEulerProduct (fun v ↦ η.unitaryIdealWeight.val v.asIdeal) (s + η.shift)) := by
  have hprod := TauCeti.hasProd_primeEulerProduct
    (a := fun v : HeightOneSpectrum (𝓞 K) ↦ η.unitaryIdealWeight.val v.asIdeal)
    (fun v ↦ UnitaryIdealWeight.norm_le_one _ _) (s := s + η.shift) (by simpa using hs)
  rwa [show (fun v ↦ η.eulerFactor ϖ v s) = _ from
    funext fun v ↦ eulerFactor_eq_unitaryIdealWeight (hϖ v) s]

/-- For uniformizers `ϖ` and `Re s > 1 - σ`, where `σ` is the shift of `η`, the Euler factors of
`η` are multipliable. -/
theorem multipliable_eulerFactor
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    (hs : 1 < s.re + η.shift) : Multipliable fun v ↦ η.eulerFactor ϖ v s :=
  (hasProd_eulerFactor hϖ hs).multipliable

/-- **The Euler product does not vanish** for uniformizers `ϖ` and `Re s > 1 - σ`, where `σ` is
the shift of `η`. -/
theorem tprod_eulerFactor_ne_zero
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    (hs : 1 < s.re + η.shift) : ∏' v, η.eulerFactor ϖ v s ≠ 0 := by
  rw [(hasProd_eulerFactor hϖ hs).tprod_eq]
  exact TauCeti.primeEulerProduct_ne_zero (fun v ↦ UnitaryIdealWeight.norm_le_one _ _)
    (by simpa using hs)

/-! ### Central values -/

/-- **`η` has central value `z`** for the family `ϖ`: some entire function `F` is the product of
the Euler factors `η.eulerFactor ϖ v s` on the half-plane `Re s > 3/2`, and `F 1 = z`. Such a `z`
is unique (`HasCentralValue.unique`). The predicate is defined for every `η` and `ϖ`; it describes
the central value `L(η, 1)` when the `ϖ_v` are uniformizers and `η` has weight one (shift
`-1/2`), since then the product converges on `Re s > 3/2` (`hasProd_eulerFactor`) and `s = 1` is
the central point. -/
def HasCentralValue (η : HeckeCharacter K)
    (ϖ : (v : HeightOneSpectrum (𝓞 K)) → (v.adicCompletion K)ˣ) (z : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v ↦ η.eulerFactor ϖ v s) (F s)) ∧ F 1 = z

/-- The defining property of `HasCentralValue`. -/
theorem hasCentralValue_iff {z : ℂ} :
    η.HasCentralValue ϖ z ↔ ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v ↦ η.eulerFactor ϖ v s) (F s)) ∧ F 1 = z :=
  Iff.rfl

/-- **Uniqueness of the central value.** Two entire functions that both equal the product of the
Euler factors on the open half-plane `Re s > 3/2` coincide everywhere, by the identity theorem, so
they have the same value at `1`. This holds for every `η` and every family `ϖ`. -/
theorem HasCentralValue.unique {z z' : ℂ} (hz : η.HasCentralValue ϖ z)
    (hz' : η.HasCentralValue ϖ z') : z = z' := by
  obtain ⟨F, hF, hFprod, rfl⟩ := hasCentralValue_iff.mp hz
  obtain ⟨G, hG, hGprod, rfl⟩ := hasCentralValue_iff.mp hz'
  have hU : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have hEq : F =ᶠ[nhds 2] G :=
    Filter.eventually_of_mem (hU.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re))
      fun s hs ↦ (hFprod s hs).unique (hGprod s hs)
  have hFG := AnalyticOnNhd.eq_of_eventuallyEq (fun s _ ↦ hF.analyticAt s)
    (fun s _ ↦ hG.analyticAt s) hEq
  exact congrFun hFG 1

/-- **The central value does not depend on the uniformizers**: if `ϖ_v` and `ϖ'_v` have the same
valuation at every place, for instance if both are uniformizers, then `η` has the same central
values for `ϖ` and `ϖ'`. -/
theorem hasCentralValue_congr
    (h : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = Valued.v (ϖ' v : v.adicCompletion K))
    {z : ℂ} : η.HasCentralValue ϖ z ↔ η.HasCentralValue ϖ' z := by
  have hfun (s : ℂ) : (fun v ↦ η.eulerFactor ϖ v s) = fun v ↦ η.eulerFactor ϖ' v s :=
    funext fun v ↦ eulerFactor_congr (h v)
  simp only [hasCentralValue_iff, hfun]

end TauCeti.GlobalNumberFields.HeckeCharacter
