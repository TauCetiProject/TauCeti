/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RingTheory.Norm.Units
import TauCeti.NumberTheory.LocalField.Norm.Basic

/-!
# The character `N_{K/ℚ_p} |N_{K/ℚ_p}|`

Let `K` be a finite extension of `ℚ_p` and `E` a `ℚ_p`-algebra of coefficients. Composing the norm
`N_{K/ℚ_p} : Kˣ → ℚ_pˣ` (`TauCeti.Algebra.normUnits`) with Colmez's character `x ↦ x |x|` of `ℚ_pˣ`
(`TauCeti.padicUnitPart`) gives the character

```text
ε : Kˣ → Eˣ,    ε(x) = N_{K/ℚ_p}(x) |N_{K/ℚ_p}(x)|      (`TauCeti.normUnitPartCharacter p K E`).
```

Under local class field theory normalized by geometric Frobenius it corresponds to the
cyclotomic character of `G_K`; its rank-one `(φ, Γ)`-module is the Tate line. It is the second
exceptional character in the cohomology of rank-one `(φ, Γ)`-modules, and the genericity and
regularity conditions on trianguline parameters exclude ratios equal to `ε` times an algebraic
character.

Over `K = ℚ_p` the norm is the identity, so `ε` is `x|x|` itself: it sends `p` to `1` and is the
identity on `ℤ_pˣ`.

Dividing `ε` by the norm leaves its second factor, the absolute value
`|x|_K = |N_{K/ℚ_p}(x)|_p = p ^ (-v_p(N_{K/ℚ_p}(x)))`. For a finite extension `K` of `ℚ_p` this is
the normalized absolute value of `K`, the unramified character sending a uniformizer to
`p ^ (-f)`, `f` the residue degree, and `ε = N_{K/ℚ_p} · |·|_K`.

## Main definitions

* `TauCeti.normUnitPartCharacter p K E`: the character `x ↦ N(x) |N(x)|` of `Kˣ` with values
  in `Eˣ`.
* `TauCeti.normAbsCharacter p K E`: the character `x ↦ |N(x)|` of `Kˣ` with values in `Eˣ`.

## Main results

* `TauCeti.coe_normUnitPartCharacter_apply`: `ε(x) = N(x) p ^ (-v(N(x)))`.
* `TauCeti.coe_normAbsCharacter_apply`: `|x|_K = p ^ (-v(N(x)))`.
* `TauCeti.normUnitPartCharacter_eq_mul_normAbsCharacter`: `ε = N · |·|_K`.
* `TauCeti.normUnitPartCharacter_self`: over `ℚ_p`, `ε` is `x|x|` followed by `ℤ_pˣ → Eˣ`.
* `TauCeti.normUnitPartCharacter_self_padicPrimeUnit`,
  `TauCeti.coe_normUnitPartCharacter_self_padicIntUnitsInclusion`,
  `TauCeti.normUnitPartCharacter_self_padicIntUnitsInclusion`: over `ℚ_p`, `ε(p) = 1` and
  `ε(u) = u` for `u ∈ ℤ_pˣ`.
* `TauCeti.normAbsCharacter_eq_comp_normUnits`: `|·|_K = |·|_{ℚ_p} ∘ N_{K/ℚ_p}`.
* `TauCeti.normAbsCharacter_self`: over `ℚ_p`, `|·|` is the unramified character `μ_{p⁻¹}`.
* `TauCeti.isSmoothCharacter_normAbsCharacter`: for a finite extension `K` of `ℚ_p`, `|·|_K` is a
  smooth character.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Example 6.2.6.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), §3.4.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K E : Type*) [Ring K] [Algebra ℚ_[p] K] [CommRing E]
  [Algebra ℚ_[p] E]

/-- The character `ε(x) = N_{K/ℚ_p}(x) |N_{K/ℚ_p}(x)|` of `Kˣ` with values in `Eˣ`: Colmez's
character `x ↦ x |x|` of `ℚ_pˣ` composed with the norm of `K` over `ℚ_p`. -/
def normUnitPartCharacter : Kˣ →* Eˣ :=
  (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp
    ((((padicIntUnitsInclusion p).comp (padicUnitPart p) : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ) :
      ℚ_[p]ˣ →* ℚ_[p]ˣ).comp (Algebra.normUnits ℚ_[p]))

variable {p K E}

/-- `ε(x) = N(x) p ^ (-v(N(x)))`, where `N = N_{K/ℚ_p}`. -/
theorem coe_normUnitPartCharacter_apply (x : Kˣ) :
    (normUnitPartCharacter p K E x : E) =
      algebraMap ℚ_[p] E (Algebra.norm ℚ_[p] (x : K) *
        (p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (x : K)).valuation)) := by
  simp [normUnitPartCharacter]

variable (p K E) in
/-- The absolute value `|x|_K = |N_{K/ℚ_p}(x)|_p` of `Kˣ`, with values in `Eˣ`: the quotient of
`ε = N_{K/ℚ_p} |N_{K/ℚ_p}|` by the norm. For a finite extension `K` of `ℚ_p` it is the normalized
absolute value of `K`. -/
def normAbsCharacter : Kˣ →* Eˣ :=
  normUnitPartCharacter p K E / (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp
    (Algebra.normUnits ℚ_[p])

variable (p K E) in
/-- **`ε = N · |·|_K`**: the character `ε` is the norm `N_{K/ℚ_p}`, read in `E`, times the
absolute value `|·|_K`. -/
theorem normUnitPartCharacter_eq_mul_normAbsCharacter :
    normUnitPartCharacter p K E =
      (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp (Algebra.normUnits ℚ_[p]) *
        normAbsCharacter p K E :=
  -- `rw [mul_div_cancel]` does not fire on `Kˣ →* Eˣ`: its division is the pointwise one.
  (mul_div_cancel ((Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp (Algebra.normUnits ℚ_[p]))
    (normUnitPartCharacter p K E)).symm

/-- `|x|_K = p ^ (-v(N(x)))`, where `N = N_{K/ℚ_p}`. -/
theorem coe_normAbsCharacter_apply (x : Kˣ) :
    (normAbsCharacter p K E x : E) =
      algebraMap ℚ_[p] E ((p : ℚ_[p]) ^ (-(Algebra.norm ℚ_[p] (x : K)).valuation)) := by
  -- Cancel the unit `N(x)` from `ε(x) = N(x) |x|_K`.
  have h := congrArg Units.val
    (DFunLike.congr_fun (normUnitPartCharacter_eq_mul_normAbsCharacter p K E) x)
  rw [mul_apply, Units.val_mul, coe_normUnitPartCharacter_apply, map_mul] at h
  refine ((Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E) (Algebra.normUnits ℚ_[p] x)).isUnit
    |>.mul_left_cancel ?_).symm
  simpa using h

variable (p E) in
/-- **`ε` over `ℚ_p`.** For `K = ℚ_p` the norm is the identity, so `ε` is Colmez's character
`x ↦ x |x|` followed by the inclusion `ℤ_pˣ → ℚ_pˣ` and the coefficient map to `Eˣ`. -/
theorem normUnitPartCharacter_self :
    normUnitPartCharacter p ℚ_[p] E =
      (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp
        (((padicIntUnitsInclusion p).comp (padicUnitPart p) : ℚ_[p]ˣ →ₜ* ℚ_[p]ˣ) :
          ℚ_[p]ˣ →* ℚ_[p]ˣ) := by
  refine MonoidHom.ext fun x ↦ ?_
  have hx : Algebra.normUnits ℚ_[p] x = x := Units.ext (by simp [Algebra.norm_self])
  simp [normUnitPartCharacter, hx]

variable (p E) in
/-- Over `ℚ_p`, `ε(p) = 1`. -/
@[simp]
theorem normUnitPartCharacter_self_padicPrimeUnit :
    normUnitPartCharacter p ℚ_[p] E (padicPrimeUnit p) = 1 := by
  simp [normUnitPartCharacter_self]

/-- Over `ℚ_p`, `ε(u) = u` for every `u ∈ ℤ_pˣ`. -/
@[simp]
theorem coe_normUnitPartCharacter_self_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    (normUnitPartCharacter p ℚ_[p] E (padicIntUnitsInclusion p u) : E) =
      algebraMap ℚ_[p] E ((u : ℤ_[p]) : ℚ_[p]) := by
  simp [normUnitPartCharacter_self]

/-- Over `K = E = ℚ_p`, `ε(u) = u` in `ℚ_pˣ` for every `u ∈ ℤ_pˣ`. -/
@[simp]
theorem normUnitPartCharacter_self_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    normUnitPartCharacter p ℚ_[p] ℚ_[p] (padicIntUnitsInclusion p u) =
      padicIntUnitsInclusion p u :=
  Units.ext (by simp)

variable (p K E) in
/-- `|·|_K = |·|_{ℚ_p} ∘ N_{K/ℚ_p}`: the absolute value of `K` is the absolute value of `ℚ_p`
composed with the norm. -/
theorem normAbsCharacter_eq_comp_normUnits :
    normAbsCharacter p K E = (normAbsCharacter p ℚ_[p] E).comp (Algebra.normUnits ℚ_[p]) :=
  MonoidHom.ext fun x ↦ Units.ext (by simp [coe_normAbsCharacter_apply, Algebra.norm_self])

variable (p E) in
/-- **`|·|` over `ℚ_p`.** For `K = ℚ_p` the absolute value `|·|_{ℚ_p}` is the unramified character
`μ_{p⁻¹} : x ↦ p ^ (-v_p(x))`, followed by the coefficient map to `Eˣ`. -/
theorem normAbsCharacter_self :
    normAbsCharacter p ℚ_[p] E =
      (Units.map (algebraMap ℚ_[p] E : ℚ_[p] →* E)).comp
        (unramifiedCharacter ℚ_[p] (padicPrimeUnit p)⁻¹ : ℚ_[p]ˣ →* ℚ_[p]ˣ) := by
  refine padicUnits_hom_ext (Units.ext ?_) fun u ↦ Units.ext ?_
  · simp [coe_normAbsCharacter_apply, Algebra.norm_self]
  · simp [coe_normAbsCharacter_apply, Algebra.norm_self, -unramifiedCharacter_apply,
      unramifiedCharacter_padicIntUnitsInclusion, PadicInt.valuation_eq_zero_of_isUnit u.isUnit]

section Smooth

variable (p) (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] (E : Type*)
  [CommRing E] [Algebra ℚ_[p] E]

/-- **The absolute value of `K` is smooth.** The character `|·|_K = |N_{K/ℚ_p}(·)|_p` of `Kˣ`
has open kernel: it is the unramified character `μ_{p⁻¹}` of `ℚ_pˣ` composed with the continuous
norm. -/
theorem isSmoothCharacter_normAbsCharacter : IsSmoothCharacter (normAbsCharacter p K E) := by
  rw [normAbsCharacter_eq_comp_normUnits, normAbsCharacter_self, MonoidHom.comp_assoc]
  exact ((isSmoothCharacter_unramifiedCharacter ℚ_[p] (padicPrimeUnit p)⁻¹).comp
    (continuous_normUnits ℚ_[p] K)).unitsMap _

end Smooth

end TauCeti
