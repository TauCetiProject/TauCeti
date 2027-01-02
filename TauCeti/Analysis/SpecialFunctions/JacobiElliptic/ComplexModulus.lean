/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Carlson.Parameter
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Epsilon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Modulus

/-!
# The Jacobian elliptic functions of a complex modulus

The Jacobian elliptic functions `pq(u|τ) = θ_p(u|τ) / θ_q(u|τ)` of a parameter `τ` in the upper
half-plane depend on `τ` only through the squared modulus `k² = λ(τ)`
(`TauCeti.jacobiGlaisherTau_eq_of_modularLambda_eq`). This file turns them into functions
`pq(u, k)` of a complex argument `u` and a complex modulus `k`.

* For `k² ≠ 0, 1`, `pq(u, k)` is defined as `pq(u|τ)` at `τ = jacobiTau k`. This is a chosen `τ`
  with `λ(τ) = k²` if there is one, and the junk value `i` otherwise. The choice does not matter: if
  `λ(τ) = k²` for a given `τ` in the upper half-plane, then `pq(u, k) = pq(u|τ)`
  (`TauCeti.jacobiGlaisher_eq_jacobiGlaisherTau`).
* If `k²` avoids the cuts `(-∞, 0]` and `[1, ∞)`, such a `τ` exists: Carlson's parameter is one
  (`TauCeti.jacobiGlaisher_eq_jacobiGlaisherTau_carlsonTau`). For the other `k² ≠ 0, 1` this file
  does not prove existence, and the agreement is conditional on a given `τ`.
* No `τ` has `λ(τ) = 0` or `λ(τ) = 1`. At `k = 0` and `k = ±1` the functions are defined by the
  classical limiting formulas, in which the four theta functions become `sin, cos, 1, 1` and
  `sinh, 1, 1, cosh`. So `sn, cn, dn` are `sin, cos, 1` at `k = 0` and `tanh, sech, sech` at
  `k = 1`. Convergence to these formulas, which is not proved here, is to be understood away from
  the zeros of the limiting denominator, where the quotient has the junk value `0`.

Jacobi's epsilon function `ℰ(u, k)` is `ℰ(u|τ)` at the same `τ = jacobiTau k` for `k² ≠ 0, 1`, with
`ℰ(u, 0) = u` and `ℰ(u, ±1) = tanh u`. Here the choice matters at the poles: if `λ(τ) = k²`, then
`ℰ(u, k) = ℰ(u|τ)` is proved only where `θ_n(u|τ) ≠ 0`, since the junk value at a zero of `θ_n`
depends on `τ`.

## Main definitions

* `Complex.jacobiTau`: a chosen parameter of the modulus `k`.
* `TauCeti.nevilleThetaCircular`, `TauCeti.nevilleThetaHyperbolic`: the theta functions at the
  moduli `0` and `1`.
* `TauCeti.jacobiGlaisher`: the functions `pq(u, k)`, with the abbreviations
  `Complex.jacobiSn`, `Complex.jacobiCn` and `Complex.jacobiDn`.
* `Complex.jacobiEpsilon`: Jacobi's epsilon function of a complex modulus.

## Main results

* `TauCeti.jacobiGlaisher_eq_jacobiGlaisherTau`: agreement with `pq(·|τ)` for every `τ` in the upper
  half-plane with `λ(τ) = k²`, including at the poles.
* `Complex.jacobiEpsilon_eq_jacobiEpsilonTau`: agreement with `ℰ(u|τ)` for such `τ`, where
  `θ_n(u|τ) ≠ 0`.
* `TauCeti.jacobiGlaisher_zero_modulus`, `TauCeti.jacobiGlaisher_one_modulus` and their cases for
  `sn`, `cn`, `dn`.
* `TauCeti.jacobiGlaisher_div_jacobiGlaisher`: Glaisher's quotient rule `pq = pr / qr`.
* `TauCeti.jacobiGlaisher_zero`: the values at the origin.
* `TauCeti.jacobiGlaisher_neg_modulus`: the functions are even in the modulus.
* `TauCeti.jacobiGlaisher_neg`: their parity in the argument.
* `TauCeti.meromorphic_jacobiGlaisher`: they are meromorphic in the argument.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §§2.1, 2.6 and (3.5.15).
* J. V. Armitage and W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006, §5.2.
* NIST *Digital Library of Mathematical Functions*, §22.2, §22.17 and Tables 22.5.3–22.5.4,
  <https://dlmf.nist.gov/22>.
-/

public section

open Complex TauCeti
open TauCeti.ModularForm (modularLambda)

namespace Complex

/-! ### A parameter of the modulus -/

open scoped Classical in
/-- A chosen `τ` in the upper half-plane with `λ(τ) = k²`, if there is one, and the junk value `i`
otherwise, in particular for `k² = 0` and `k² = 1`. Quantities that depend on the choice, such as
the quarter period `K(jacobiTau k)`, have no meaning as functions of `k`. -/
noncomputable def jacobiTau (k : ℂ) : ℂ :=
  if h : ∃ τ : ℂ, 0 < τ.im ∧ modularLambda τ = k ^ 2 then h.choose else I

open scoped Classical in
/-- The defining formula of the chosen parameter. -/
theorem jacobiTau_def (k : ℂ) :
    jacobiTau k = if h : ∃ τ : ℂ, 0 < τ.im ∧ modularLambda τ = k ^ 2 then h.choose else I :=
  (rfl)

/-- The chosen parameter always lies in the upper half-plane. -/
theorem im_jacobiTau_pos (k : ℂ) : 0 < (jacobiTau k).im := by
  unfold jacobiTau
  split_ifs with h
  · exact h.choose_spec.1
  · simp

/-- The chosen parameter has `λ = k²` as soon as some point of the upper half-plane does. -/
theorem modularLambda_jacobiTau {k τ : ℂ} (hτ : 0 < τ.im) (h : modularLambda τ = k ^ 2) :
    modularLambda (jacobiTau k) = k ^ 2 := by
  have h' : ∃ τ : ℂ, 0 < τ.im ∧ modularLambda τ = k ^ 2 := ⟨τ, hτ, h⟩
  rw [jacobiTau, dite_eq_left h']
  exact h'.choose_spec.2

/-- If no `τ` in the upper half-plane has `λ(τ) = k²`, the chosen parameter is the junk value
`i`. -/
theorem jacobiTau_eq_I {k : ℂ} (h : ∀ τ : ℂ, 0 < τ.im → modularLambda τ ≠ k ^ 2) :
    jacobiTau k = I :=
  dite_eq_right fun ⟨τ, hτ, h'⟩ ↦ h τ hτ h'

/-- At `k = 0` the chosen parameter is the junk value `i`, since `λ` omits the value `0` on the
upper half-plane. -/
@[simp]
theorem jacobiTau_zero : jacobiTau 0 = I :=
  jacobiTau_eq_I fun _ hτ ↦ by simpa using ModularForm.modularLambda_ne_zero hτ

/-- At `k = 1` the chosen parameter is the junk value `i`, since `λ` omits the value `1` on the
upper half-plane. -/
@[simp]
theorem jacobiTau_one : jacobiTau 1 = I :=
  jacobiTau_eq_I fun _ hτ ↦ by simpa using ModularForm.modularLambda_ne_one hτ

/-- The chosen parameter depends on the modulus only through its square. -/
@[simp]
theorem jacobiTau_neg (k : ℂ) : jacobiTau (-k) = jacobiTau k := by
  rw [jacobiTau, neg_sq, jacobiTau]

end Complex

namespace TauCeti

/-! ### The theta functions at the moduli `0` and `1` -/

/-- The four Neville theta functions at the modulus `0`: `sin`, `cos`, `1`, `1`
(DLMF Table 22.5.3). -/
noncomputable def nevilleThetaCircular : JacobiLetter → ℂ → ℂ
  | .s => sin
  | .c => cos
  | .d => 1
  | .n => 1

/-- The four Neville theta functions at the modulus `1`: `sinh`, `1`, `1`, `cosh`
(DLMF Table 22.5.4). -/
noncomputable def nevilleThetaHyperbolic : JacobiLetter → ℂ → ℂ
  | .s => sinh
  | .c => 1
  | .d => 1
  | .n => cosh

@[simp] theorem nevilleThetaCircular_s : nevilleThetaCircular .s = sin := (rfl)

@[simp] theorem nevilleThetaCircular_c : nevilleThetaCircular .c = cos := (rfl)

@[simp] theorem nevilleThetaCircular_d : nevilleThetaCircular .d = 1 := (rfl)

@[simp] theorem nevilleThetaCircular_n : nevilleThetaCircular .n = 1 := (rfl)

@[simp] theorem nevilleThetaHyperbolic_s : nevilleThetaHyperbolic .s = sinh := (rfl)

@[simp] theorem nevilleThetaHyperbolic_c : nevilleThetaHyperbolic .c = 1 := (rfl)

@[simp] theorem nevilleThetaHyperbolic_d : nevilleThetaHyperbolic .d = 1 := (rfl)

@[simp] theorem nevilleThetaHyperbolic_n : nevilleThetaHyperbolic .n = cosh := (rfl)

/-- The theta functions at the modulus `0` are entire. -/
theorem differentiable_nevilleThetaCircular (p : JacobiLetter) :
    Differentiable ℂ (nevilleThetaCircular p) := by
  cases p
  exacts [differentiable_sin, differentiable_cos, differentiable_one, differentiable_one]

/-- The theta functions at the modulus `1` are entire. -/
theorem differentiable_nevilleThetaHyperbolic (p : JacobiLetter) :
    Differentiable ℂ (nevilleThetaHyperbolic p) := by
  cases p
  exacts [differentiable_sinh, differentiable_one, differentiable_one, differentiable_cosh]

/-! ### The functions `pq(u, k)` -/

/-- **The Jacobian elliptic functions `pq(u, k)` of a complex modulus** in Glaisher's notation:
`pq(u|τ)` at `τ = jacobiTau k` for `k² ≠ 0, 1`, and the quotients of the circular and the hyperbolic
theta functions at `k² = 0` and `k² = 1` (DLMF 22.2.10 and Tables 22.5.3–22.5.4). If some `τ` in the
upper half-plane has `λ(τ) = k²`, then the value is `pq(u|τ)` for every such `τ`
(`TauCeti.jacobiGlaisher_eq_jacobiGlaisherTau`). The value is the junk value `0` at the
zeros of the denominator. -/
noncomputable def jacobiGlaisher (p q : JacobiLetter) (k u : ℂ) : ℂ :=
  if k ^ 2 = 0 then nevilleThetaCircular p u / nevilleThetaCircular q u
  else if k ^ 2 = 1 then nevilleThetaHyperbolic p u / nevilleThetaHyperbolic q u
  else jacobiGlaisherTau p q (jacobiTau k) u

/-- The defining formula of the functions `pq(u, k)`. -/
theorem jacobiGlaisher_def (p q : JacobiLetter) (k u : ℂ) :
    jacobiGlaisher p q k u =
      if k ^ 2 = 0 then nevilleThetaCircular p u / nevilleThetaCircular q u
      else if k ^ 2 = 1 then nevilleThetaHyperbolic p u / nevilleThetaHyperbolic q u
      else jacobiGlaisherTau p q (jacobiTau k) u :=
  (rfl)

/-- At `k = 0` the functions are the quotients of the circular theta functions. -/
theorem jacobiGlaisher_zero_modulus (p q : JacobiLetter) (u : ℂ) :
    jacobiGlaisher p q 0 u = nevilleThetaCircular p u / nevilleThetaCircular q u := by
  simp [jacobiGlaisher]

/-- At `k = 1` the functions are the quotients of the hyperbolic theta functions. -/
theorem jacobiGlaisher_one_modulus (p q : JacobiLetter) (u : ℂ) :
    jacobiGlaisher p q 1 u = nevilleThetaHyperbolic p u / nevilleThetaHyperbolic q u := by
  simp [jacobiGlaisher]

/-- Away from `k² = 0` and `k² = 1` the functions are those of the chosen parameter. -/
theorem jacobiGlaisher_eq_jacobiGlaisherTau_jacobiTau {k : ℂ} (h₀ : k ≠ 0) (h₁ : k ^ 2 ≠ 1)
    (p q : JacobiLetter) : jacobiGlaisher p q k = jacobiGlaisherTau p q (jacobiTau k) := by
  ext u
  rw [jacobiGlaisher, ite_eq_right (pow_ne_zero 2 h₀), ite_eq_right h₁]

/-- **The functions of the modulus are the functions of the parameter**: if `τ` lies in the upper
half-plane and `λ(τ) = k²`, then `pq(·, k) = pq(·|τ)`, including at the poles. -/
theorem jacobiGlaisher_eq_jacobiGlaisherTau {k τ : ℂ} (hτ : 0 < τ.im)
    (h : modularLambda τ = k ^ 2) (p q : JacobiLetter) :
    jacobiGlaisher p q k = jacobiGlaisherTau p q τ := by
  rw [jacobiGlaisher_eq_jacobiGlaisherTau_jacobiTau
    (pow_ne_zero_iff two_ne_zero |>.1 (h ▸ ModularForm.modularLambda_ne_zero hτ))
    (h ▸ ModularForm.modularLambda_ne_one hτ)]
  exact jacobiGlaisherTau_eq_of_modularLambda_eq (im_jacobiTau_pos k) hτ
    ((modularLambda_jacobiTau hτ h).trans h.symm) p q

/-- If `k²` avoids the cuts `(-∞, 0]` and `[1, ∞)`, the functions of the modulus `k` are those of
Carlson's parameter, for which the quarter periods are `R_F(0, 1 - k², 1)` and `R_F(0, k², 1)`
(`Complex.jacobiK_carlsonTau`, `Complex.jacobiK_neg_one_div_carlsonTau`). -/
theorem jacobiGlaisher_eq_jacobiGlaisherTau_carlsonTau {k : ℂ} (h₁ : k ^ 2 ∈ slitPlane)
    (h₂ : 1 - k ^ 2 ∈ slitPlane) (p q : JacobiLetter) :
    jacobiGlaisher p q k = jacobiGlaisherTau p q (carlsonTau k) :=
  jacobiGlaisher_eq_jacobiGlaisherTau (im_carlsonTau_pos h₁ h₂) (modularLambda_carlsonTau h₁ h₂) p q

/-- Every function `pq(·, k)` is a quotient of two entire functions with the parity, the values at
`0` and the letters of the Neville theta functions. -/
private theorem exists_jacobiGlaisher_eq_div (k : ℂ) : ∃ θ : JacobiLetter → ℂ → ℂ,
    (∀ p q u, jacobiGlaisher p q k u = θ p u / θ q u) ∧ (∀ p, Differentiable ℂ (θ p)) ∧
      (∀ p u, θ p (-u) = if p = .s then -θ p u else θ p u) ∧
      ∀ p, θ p 0 = if p = .s then 0 else 1 := by
  by_cases h₀ : k ^ 2 = 0
  · refine ⟨nevilleThetaCircular, fun p q u ↦ by rw [jacobiGlaisher, ite_eq_left h₀],
      differentiable_nevilleThetaCircular, fun p u ↦ ?_, fun p ↦ ?_⟩ <;> cases p <;> simp
  by_cases h₁ : k ^ 2 = 1
  · refine ⟨nevilleThetaHyperbolic,
      fun p q u ↦ by rw [jacobiGlaisher, ite_eq_right h₀, ite_eq_left h₁],
      differentiable_nevilleThetaHyperbolic, fun p u ↦ ?_, fun p ↦ ?_⟩ <;> cases p <;> simp
  · refine ⟨fun p ↦ nevilleTheta p (jacobiTau k),
      fun p q u ↦ by rw [jacobiGlaisher, ite_eq_right h₀, ite_eq_right h₁, jacobiGlaisherTau_def],
      fun p ↦ differentiable_nevilleTheta p _, fun p u ↦ ?_, fun p ↦ ?_⟩ <;>
    cases p <;> simp [im_jacobiTau_pos k]

/-- Interchanging the letters takes the reciprocal, including at the zeros of either theta
function. -/
theorem jacobiGlaisher_swap (p q : JacobiLetter) (k u : ℂ) :
    jacobiGlaisher p q k u = (jacobiGlaisher q p k u)⁻¹ := by
  obtain ⟨θ, h, -⟩ := exists_jacobiGlaisher_eq_div k
  rw [h, h, inv_div]

/-- **Glaisher's quotient rule** `pr(u, k) / qr(u, k) = pq(u, k)` where `qr(u, k) ≠ 0`
(DLMF 22.2.10). For example `sc = sn / cn`, `sd = sn / dn` and `cd = cn / dn`. -/
theorem jacobiGlaisher_div_jacobiGlaisher (p : JacobiLetter) {q r : JacobiLetter} {k u : ℂ}
    (h : jacobiGlaisher q r k u ≠ 0) :
    jacobiGlaisher p r k u / jacobiGlaisher q r k u = jacobiGlaisher p q k u := by
  obtain ⟨θ, hθ, -⟩ := exists_jacobiGlaisher_eq_div k
  rw [hθ] at h
  rw [hθ, hθ, hθ, div_div_div_cancel_right₀ (div_ne_zero_iff.1 h).2]

/-- `pp(u, k) = 1` wherever some function `pq(u, k)` does not vanish. -/
theorem jacobiGlaisher_self {p q : JacobiLetter} {k u : ℂ} (h : jacobiGlaisher p q k u ≠ 0) :
    jacobiGlaisher p p k u = 1 := by
  rw [← jacobiGlaisher_div_jacobiGlaisher p h, div_self h]

/-- **The Jacobian elliptic functions are even in the modulus** (DLMF 22.17.1). -/
@[simp]
theorem jacobiGlaisher_neg_modulus (p q : JacobiLetter) (k : ℂ) :
    jacobiGlaisher p q (-k) = jacobiGlaisher p q k := by
  ext u
  simp only [jacobiGlaisher, neg_sq, jacobiTau_neg]

/-- Every function `pq(·, k)` is meromorphic on `ℂ`. -/
theorem meromorphic_jacobiGlaisher (p q : JacobiLetter) (k : ℂ) :
    Meromorphic (jacobiGlaisher p q k) := by
  obtain ⟨θ, h, hd, -⟩ := exists_jacobiGlaisher_eq_div k
  rw [funext (h p q)]
  exact fun u ↦ ((hd p).analyticAt u).meromorphicAt.div ((hd q).analyticAt u).meromorphicAt

/-- A function `pq(·, k)` changes sign under negation of the argument exactly when one letter is
`s` and the other is different from `s`. -/
theorem jacobiGlaisher_neg (p q : JacobiLetter) (k u : ℂ) :
    jacobiGlaisher p q k (-u) =
      if p = .s ↔ q = .s then jacobiGlaisher p q k u else -jacobiGlaisher p q k u := by
  obtain ⟨θ, h, -, hn, -⟩ := exists_jacobiGlaisher_eq_div k
  rw [h, h, hn, hn]
  by_cases hp : p = .s <;> by_cases hq : q = .s <;> simp [hp, hq, neg_div, div_neg]

/-- The values at the origin: `pq(0, k)` is `0` if one of the letters is `s`, and `1` otherwise. For
`q = s` the origin is a zero of the denominator and the value is the junk value `0`. -/
theorem jacobiGlaisher_zero (p q : JacobiLetter) (k : ℂ) :
    jacobiGlaisher p q k 0 = if p = .s ∨ q = .s then 0 else 1 := by
  obtain ⟨θ, h, -, -, h0⟩ := exists_jacobiGlaisher_eq_div k
  rw [h, h0, h0]
  by_cases hp : p = .s <;> by_cases hq : q = .s <;> simp [hp, hq]

end TauCeti

namespace Complex

/-! ### The functions `sn`, `cn` and `dn` -/

/-- The Jacobian elliptic function `sn(u, k)` of a complex modulus. -/
noncomputable abbrev jacobiSn (k u : ℂ) : ℂ := jacobiGlaisher .s .n k u

/-- The Jacobian elliptic function `cn(u, k)` of a complex modulus. -/
noncomputable abbrev jacobiCn (k u : ℂ) : ℂ := jacobiGlaisher .c .n k u

/-- The Jacobian elliptic function `dn(u, k)` of a complex modulus. -/
noncomputable abbrev jacobiDn (k u : ℂ) : ℂ := jacobiGlaisher .d .n k u

/-- `sn(·, k)` is odd. -/
@[simp]
theorem jacobiSn_neg (k u : ℂ) : jacobiSn k (-u) = -jacobiSn k u := by
  simp [jacobiGlaisher_neg]

/-- `cn(·, k)` is even. -/
@[simp]
theorem jacobiCn_neg (k u : ℂ) : jacobiCn k (-u) = jacobiCn k u := by
  simp [jacobiGlaisher_neg]

/-- `dn(·, k)` is even. -/
@[simp]
theorem jacobiDn_neg (k u : ℂ) : jacobiDn k (-u) = jacobiDn k u := by
  simp [jacobiGlaisher_neg]

/-- `sn(0, k) = 0`. -/
@[simp]
theorem jacobiSn_zero (k : ℂ) : jacobiSn k 0 = 0 := by
  simp [jacobiGlaisher_zero]

/-- `cn(0, k) = 1`. -/
@[simp]
theorem jacobiCn_zero (k : ℂ) : jacobiCn k 0 = 1 := by
  simp [jacobiGlaisher_zero]

/-- `dn(0, k) = 1`. -/
@[simp]
theorem jacobiDn_zero (k : ℂ) : jacobiDn k 0 = 1 := by
  simp [jacobiGlaisher_zero]

/-! ### The moduli `0` and `1` -/

/-- `sn(u, 0) = sin u`. -/
@[simp]
theorem jacobiSn_zero_modulus (u : ℂ) : jacobiSn 0 u = sin u := by
  simp [jacobiGlaisher_zero_modulus]

/-- `cn(u, 0) = cos u`. -/
@[simp]
theorem jacobiCn_zero_modulus (u : ℂ) : jacobiCn 0 u = cos u := by
  simp [jacobiGlaisher_zero_modulus]

/-- `dn(u, 0) = 1`. -/
@[simp]
theorem jacobiDn_zero_modulus (u : ℂ) : jacobiDn 0 u = 1 := by
  simp [jacobiGlaisher_zero_modulus]

/-- `sn(u, 1) = tanh u`. -/
@[simp]
theorem jacobiSn_one_modulus (u : ℂ) : jacobiSn 1 u = tanh u := by
  simp [jacobiGlaisher_one_modulus, tanh_eq_sinh_div_cosh]

/-- `cn(u, 1) = sech u`. -/
@[simp]
theorem jacobiCn_one_modulus (u : ℂ) : jacobiCn 1 u = (cosh u)⁻¹ := by
  simp [jacobiGlaisher_one_modulus]

/-- `dn(u, 1) = sech u`. -/
@[simp]
theorem jacobiDn_one_modulus (u : ℂ) : jacobiDn 1 u = (cosh u)⁻¹ := by
  simp [jacobiGlaisher_one_modulus]

/-! ### Jacobi's epsilon function -/

/-- **Jacobi's epsilon function `ℰ(u, k)` of a complex modulus**: `ℰ(u|τ)` at
`τ = jacobiTau k` for `k² ≠ 0, 1`, with `ℰ(u, 0) = u` and `ℰ(u, ±1) = tanh u` (Lawden (3.5.15)). If
`λ(τ) = k²`, then the value is `ℰ(u|τ)` where `θ_n(u|τ) ≠ 0`
(`Complex.jacobiEpsilon_eq_jacobiEpsilonTau`); at a zero of `θ_n` it is a junk value that depends on
the choice of `jacobiTau k`. -/
noncomputable def jacobiEpsilon (k u : ℂ) : ℂ :=
  if k ^ 2 = 0 then u else if k ^ 2 = 1 then tanh u else jacobiEpsilonTau (jacobiTau k) u

/-- The defining formula of Jacobi's epsilon function of a complex modulus. -/
theorem jacobiEpsilon_def (k u : ℂ) :
    jacobiEpsilon k u =
      if k ^ 2 = 0 then u else if k ^ 2 = 1 then tanh u else jacobiEpsilonTau (jacobiTau k) u :=
  (rfl)

/-- `ℰ(u, 0) = u`. -/
@[simp]
theorem jacobiEpsilon_zero_modulus (u : ℂ) : jacobiEpsilon 0 u = u := by
  simp [jacobiEpsilon]

/-- `ℰ(u, 1) = tanh u`. -/
@[simp]
theorem jacobiEpsilon_one_modulus (u : ℂ) : jacobiEpsilon 1 u = tanh u := by
  simp [jacobiEpsilon]

/-- Away from `k² = 0` and `k² = 1`, Jacobi's epsilon function is that of the chosen parameter. -/
theorem jacobiEpsilon_eq_jacobiEpsilonTau_jacobiTau {k : ℂ} (h₀ : k ≠ 0) (h₁ : k ^ 2 ≠ 1) :
    jacobiEpsilon k = jacobiEpsilonTau (jacobiTau k) := by
  ext u
  rw [jacobiEpsilon, ite_eq_right (pow_ne_zero 2 h₀), ite_eq_right h₁]

/-- **Jacobi's epsilon function of the modulus is that of the parameter**: if `λ(τ) = k²`, then
`ℰ(u, k) = ℰ(u|τ)` wherever `θ_n(u|τ) ≠ 0`, which includes that `τ` lies in the upper
half-plane. -/
theorem jacobiEpsilon_eq_jacobiEpsilonTau {k τ u : ℂ} (h : modularLambda τ = k ^ 2)
    (hu : nevilleTheta .n τ u ≠ 0) : jacobiEpsilon k u = jacobiEpsilonTau τ u := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hu (nevilleTheta_undef .n h u)
  rw [jacobiEpsilon_eq_jacobiEpsilonTau_jacobiTau
    (pow_ne_zero_iff two_ne_zero |>.1 (h ▸ ModularForm.modularLambda_ne_zero hτ))
    (h ▸ ModularForm.modularLambda_ne_one hτ)]
  exact (jacobiEpsilonTau_eq_of_modularLambda_eq (im_jacobiTau_pos k)
    (h.trans (modularLambda_jacobiTau hτ h).symm) hu).symm

/-- Jacobi's epsilon function is even in the modulus. -/
@[simp]
theorem jacobiEpsilon_neg_modulus (k : ℂ) : jacobiEpsilon (-k) = jacobiEpsilon k := by
  ext u
  simp only [jacobiEpsilon, neg_sq, jacobiTau_neg]

/-- `ℰ(0, k) = 0`. -/
@[simp]
theorem jacobiEpsilon_zero (k : ℂ) : jacobiEpsilon k 0 = 0 := by
  simp [jacobiEpsilon]

/-- `ℰ(·, k)` is odd. -/
@[simp]
theorem jacobiEpsilon_neg (k u : ℂ) : jacobiEpsilon k (-u) = -jacobiEpsilon k u := by
  unfold jacobiEpsilon
  split_ifs <;> simp

end Complex
