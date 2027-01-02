/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.EulerFactor.GeneralLinear

/-!
# Checks for the Euler factors of the L-group

* If two characters of the L-group have the values `2` and `3` at an element, then the Euler
  polynomial of their direct sum at its class is `1 - 5 T + 6 T²`, and that of their tensor product
  is `1 - 6 T`.
* For `GL₂` with Hecke eigenvalues `a = θ(T₁)` and `b = θ(T₂)` the Euler factor is
  `(1 - a u + q b u²)⁻¹` at `u = q ^ (-(s + 1 / 2))`. So the roots of the integral Hecke polynomial
  `X² - a X + q b` are `q ^ (1 / 2)` times the roots of the Satake parameter.
-/

public section

namespace TauCeti.Langlands.LGroup.EulerFactorChecks

open CategoryTheory HeckeRing.GLn Matrix Polynomial Representation
open LGroup.ConjClass Subgroup.HeckeFunctionAlgebra TauCeti.CommHopfAlgCat

section Scalars

variable {k : Type*} [CommRing k] {H : _root_.CommHopfAlgCat k} {W : Type*} [Group W]
  {σ : W →* Aut H} {K : Type*} [CommRing K] [Algebra k K] {χ ψ : LGroup σ K →* ℂˣ} {x : LGroup σ K}

/-- The direct sum of two lines on which `x` acts by `2` and `3`. -/
example (hχ : (χ x : ℂ) = 2) (hψ : (ψ x : ℂ) = 3) :
    eulerPolynomial ((ofLinearCharacter χ).prod (ofLinearCharacter ψ)) (.mk x) =
      1 - 5 * X + 6 * X ^ 2 := by
  rw [eulerPolynomial_prod, eulerPolynomial_ofLinearCharacter_mk,
    eulerPolynomial_ofLinearCharacter_mk, hχ, hψ, C_ofNat, C_ofNat]
  ring

/-- The tensor product of two lines on which `x` acts by `2` and `3`. -/
example (hχ : (χ x : ℂ) = 2) (hψ : (ψ x : ℂ) = 3) :
    eulerPolynomial ((ofLinearCharacter χ).tprod (ofLinearCharacter ψ)) (.mk x) = 1 - 6 * X := by
  rw [eulerPolynomial_congr (ofLinearCharacterTprodEquiv χ ψ),
    eulerPolynomial_ofLinearCharacter_mk, _root_.mul_apply, Units.val_mul, hχ, hψ,
    ← C_ofNat (6 : ℕ)]
  norm_num

end Scalars

/-- The Euler factor of a representation of `GL₂` in terms of its Hecke eigenvalues. -/
example {R K V W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module ℂ V] [Group W] {k : Type*} [CommRing k] [Algebra k ℂ]
    {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k 2)} {hσ : σ = 1}
    {ρ : Representation ℂ (GL (Fin 2) K) V} {ϖ : R} {π : Kˣ} {x : LGroup σ ℂ}
    (h : ρ.HasSatakeParameter R (toGeneralLinear hσ x))
    {θ : (integralGL R K (Fin 2)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
    (hθ : ρ.HasSphericalCharacter _ θ) (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (s : ℂ) :
    let q : ℂ := Nat.card (IsLocalRing.ResidueField R)
    let T (i : ℕ) : ℂ := θ (indicatorDoubleCoset _ ℂ (minusculeDiag π 2 i))
    let u : ℂ := q ^ (-(s + 1 / 2))
    eulerFactor ((stdRep ℂ 2).comp (toGeneralLinear hσ)) (.mk x)
        (Nat.card (IsLocalRing.ResidueField R)) s =
      (1 - T 1 * u + q * T 2 * u ^ 2)⁻¹ := by
  intro q T u
  rw [h.eulerFactor_stdRep_mk hθ hϖ hπ]
  simp [Fin.sum_univ_three, q, T, u, sub_eq_add_neg]

end TauCeti.Langlands.LGroup.EulerFactorChecks
