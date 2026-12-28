/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.GSp4.Klingen.TaylorWilesRoots
public import TauCeti.RepresentationTheory.HeckeOperator.KlingenLevel.GSp4
public import TauCeti.RingTheory.AdicCompletion.FactorialPower.TaylorWiles.RootSelector
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The Klingen Taylor–Wiles block projector at finite coefficient level

For labelled roots `(α, β, γ, δ)`, the four Satake products for the normalized operator
`x • U` are `αβ, αγ, βδ, γδ`, where `U` is the double coset operator of `diag(x², x, x, 1)`
on the Klingen-parahoric invariants at the prime `x`.
The Klingen block polynomial has the last three products as roots. If the residue-field
labelling satisfies the Klingen Taylor–Wiles conditions, the polynomial evaluates to a unit
at `αβ`.

Use these polynomials in `Ideal.taylorWilesProjector` to form the product of the
factorial idempotents at the auxiliary primes. When the four-factor polynomial
vanishes at each maximal ideal in the support of the module, the projector on a finite
coefficient quotient cuts out the intersection of the maximal generalized
`αβ`-eigenspaces of the normalized operators.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), Theorem 7.2.
* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Duke Math. J. 169 (2020), Proposition 5.1.5.1.
-/

public section

open Module Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- If the residual roots `(α, β, γ, δ)` are distinct with `α δ = β γ = ν` and
`α β ≠ γ δ`, the Klingen block polynomial takes a unit value at `r 0 * r 1`. -/
theorem IsKlingenTaylorWilesRoots.isUnit_eval_klingenBlockPolynomial [IsLocalRing R]
    {r : Fin 4 → R} {ν : IsLocalRing.ResidueField R}
    (h : IsKlingenTaylorWilesRoots (IsLocalRing.residue R ∘ r) ν) :
    IsUnit ((klingenBlockPolynomial r).eval (r 0 * r 1)) := by
  let a := IsLocalRing.residue R ∘ r
  have h₁ : a 0 * a 1 ≠ a 0 * a 2 := fun he ↦
    h.injective.ne (by decide : (1 : Fin 4) ≠ 2) (mul_left_cancel₀ (h.apply_ne_zero 0) he)
  have h₂ : a 0 * a 1 ≠ a 1 * a 3 := by
    rw [mul_comm (a 1) (a 3)]
    exact fun he ↦
      h.injective.ne (by decide : (0 : Fin 4) ≠ 3) (mul_right_cancel₀ (h.apply_ne_zero 1) he)
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  simpa only [a, eval_klingenBlockPolynomial, map_mul, map_sub, Function.comp_apply] using
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
      (sub_ne_zero.mpr h.mul_ne_mul)

/-- On a module killed by a power of the coefficient ideal, the Klingen Taylor–Wiles
projector selects the simultaneous generalized eigenspace with eigenvalue `r x 0 * r x 1`
for each normalized operator `x • U x`. The hypotheses specify the four residual Satake
products at the maximal ideals in the support of the module and separation of the selected
product. -/
theorem range_lsmul_taylorWilesProjector_klingen
    {S M : Type*} [IsLocalRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {I : Ideal R} [IsAdicComplete I S] [∀ k, Finite (S ⧸ (I ^ k • (⊤ : Submodule R S)))]
    {k : ℕ} (hM : IsTorsionBySet R M (I ^ k : Ideal R))
    {Q : Finset ℕ} {U : ℕ → S} {r : ℕ → Fin 4 → R} {ν : ℕ → IsLocalRing.ResidueField R}
    (hr : ∀ x ∈ Q, IsKlingenTaylorWilesRoots (IsLocalRing.residue R ∘ r x) (ν x))
    (hU : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal], Nontrivial (LocalizedModule 𝔪.primeCompl M) →
      ∀ x ∈ Q,
        aeval ((x : R) • U x) ((X - C (r x 0 * r x 1)) * klingenBlockPolynomial (r x)) ∈ 𝔪) :
    LinearMap.range (Algebra.lsmul R R M
      (I.taylorWilesProjector Q (klingenBlockPolynomial ∘ r) (fun x ↦ (x : R) • U x))) =
      ⨅ x ∈ Q, (Algebra.lsmul R R M ((x : R) • U x)).maxGenEigenspace (r x 0 * r x 1) := by
  exact Ideal.range_lsmul_taylorWilesProjector hM (a := fun x ↦ r x 0 * r x 1)
    (fun x hx ↦ (hr x hx).isUnit_eval_klingenBlockPolynomial.map (algebraMap R S)) hU

/-! ### Residual evaluations -/

/-- In the separated example, the selected value is a unit and the other three values vanish. -/
example :
    let q := klingenBlockPolynomial (![2, 3, 4, 6] : Fin 4 → ZMod 11)
    q.eval 6 = 8 ∧ q.eval 8 = 0 ∧ q.eval 7 = 0 ∧ q.eval 2 = 0 := by
  simp only [eval_klingenBlockPolynomial]
  decide

/-- When the opposite product equals the selected product, the polynomial vanishes at it. -/
example : (klingenBlockPolynomial (![2, 4, 11, 9] : Fin 4 → ZMod 13)).eval 8 = 0 := by
  rw [eval_klingenBlockPolynomial]
  decide

end TauCeti
