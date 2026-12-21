/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Divisible
public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import TauCeti.GroupTheory.Divisible.Rat
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions

/-!
# Rational toral forms and toral bicharacters

For a Cartan datum with simple roots `αᵢ`, coroots `hᵢ` and symmetrizer `dᵢ`, the pairing of the
two Borel halves of the quantized enveloping algebra pairs the toral generators by a bicharacter
`β` on the coweight lattice `Y` with prescribed values `β(dᵢhᵢ, y) = u^⟨αᵢ, y⟩ = β(y, dᵢhᵢ)`. This
file constructs such a `β` for every Cartan datum, with values in any commutative monoid in whose
unit group every element has `n`-th roots for all `n > 0`, such as an algebraically closed field.

It is `β(y, z) = u^b(y, z)` for a symmetric rational form `b` on `Y` with
`b(dᵢhᵢ, y) = ⟨αᵢ, y⟩`. The form exists because the `dᵢhᵢ` are linearly independent and
`⟨αᵢ, dⱼhⱼ⟩` is symmetric in `i` and `j`: with `P` a projection of `Y ⊗ ℚ` onto the span of the
`dᵢhᵢ` and `R(dᵢhᵢ, y) = ⟨αᵢ, y⟩`, it is `b(y, z) = R(Py, z) + R(Pz, y) - R(Py, Pz)`. This is Kac's
construction of the standard invariant form from a complement to the span of the coroots, as in
`TauCeti.CartanRealization.InvariantForm.ofCompl`.

Independence of the coroots, a field of `TauCeti.CartanDatum`, cannot be dropped: `b` sends a
relation `Σ cᵢdᵢhᵢ = 0` to `Σ cᵢαᵢ = 0`. For affine `sl₂` with `Y = ℤh₁ ⊕ ℤd`, `h₀ = -h₁`,
`α₁ = (2, 0)` and `α₀ = (-2, 1)`, the relation `h₀ + h₁ = 0` holds but `⟨α₀ + α₁, d⟩ = 1`.

No finiteness is assumed. A `TauCeti.CartanDatum.ToralForm` is such a form with bounded
denominators; it exists when `ι` is finite and may fail to exist when `ι` is infinite, but it needs
only one root of `u`, of order its scale. Some root is needed in general: for `Y = ℤ` and `h = 2`,
the value `β(1, 1)` is a square root of `u`.

## Main results

* `TauCeti.CartanDatum.exists_rational_form`: the symmetric rational form `b`.
* `TauCeti.CartanDatum.exists_bichar_simpleTorus`: the symmetric bicharacter `β`.
* `TauCeti.CartanDatum.exists_bichar_simpleTorus_eq_zpow_neg`: over a field, or any
  commutative group with zero, a symmetric `β` with `β(dᵢhᵢ, y) = q^(-⟨αᵢ, y⟩)`, the values
  required by the pairing of the Borel halves.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, 3rd ed., Cambridge University Press (1990), §2.1.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), §4.
-/

public section

open scoped TensorProduct

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- **The rational toral form.** Every Cartan datum has a symmetric biadditive form
`b : Y × Y → ℚ` with `b(dᵢhᵢ, y) = ⟨αᵢ, y⟩`. -/
theorem exists_rational_form :
    ∃ b : Y →ₗ[ℤ] Y →ₗ[ℤ] ℚ, (∀ y z, b y z = b z y) ∧
      ∀ i y, b (D.simpleTorus i) y = D.pairing (D.root i) y := by
  let j : Y →ₗ[ℤ] ℚ ⊗[ℤ] Y := TensorProduct.mk ℤ ℚ Y 1
  let r (i : ι) : ℚ ⊗[ℤ] Y →ₗ[ℚ] ℚ :=
    ((Algebra.linearMap ℤ ℚ) ∘ₗ D.pairing (D.root i)).liftBaseChange ℚ
  have hr (i : ι) (y : Y) : r i (j y) = D.pairing (D.root i) y := by simp [r, j]
  have hw : LinearIndependent ℚ (j ∘ D.simpleTorus) :=
    D.linearIndependent_simpleTorus.of_isLocalizedModule ℚ (nonZeroDivisors ℤ) j
  -- A projection `P` to the span of the `dᵢhᵢ`, in coordinates.
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination ℚ (j ∘ D.simpleTorus)) (LinearMap.ker_eq_bot.2 hw)
  -- The form `(a, y) ↦ Σ aᵢ ⟨αᵢ, y⟩`, symmetric on the span of the `dᵢhᵢ`.
  let R : (ι →₀ ℚ) →ₗ[ℚ] ℚ ⊗[ℤ] Y →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ r
  let W := Finsupp.linearCombination ℚ (j ∘ D.simpleTorus)
  have hR (a c : ι →₀ ℚ) : R a (W c) = R c (W a) := by
    have h : R.compl₂ W = (R.compl₂ W).flip :=
      Finsupp.lhom_ext fun i s => Finsupp.lhom_ext fun k t => by
        simp [R, W, hr, D.pairing_root_simpleTorus_comm i k, mul_left_comm]
    exact LinearMap.congr_fun₂ h a c
  have hPj (i : ι) : P (j (D.simpleTorus i)) = Finsupp.single i 1 := by
    simpa using LinearMap.congr_fun hP (Finsupp.single i 1)
  let C : ℚ ⊗[ℤ] Y →ₗ[ℚ] ℚ ⊗[ℤ] Y →ₗ[ℚ] ℚ := R ∘ₗ P
  refine ⟨((C + C.flip - C.compl₂ (W ∘ₗ P)).restrictScalars₁₂ ℤ ℤ).compl₁₂ j j, fun y z => ?_,
    fun i y => ?_⟩
  · simp [C, hR (P (j y)), add_comm]
  · have h := hR (Finsupp.single i 1) (P (j y))
    simp only [R, W, Finsupp.linearCombination_single, one_smul, Function.comp_apply] at h
    simp [C, R, W, hPj, hr, h]

/-- **Existence of toral bicharacters.** If every unit of `M` has `n`-th roots for all `n ≠ 0`,
then every Cartan datum has a symmetric bicharacter `β` on `Y` with `β(dᵢhᵢ, y) = u^⟨αᵢ, y⟩`. -/
theorem exists_bichar_simpleTorus {M : Type*} [CommMonoid M] [IsRootableBy Mˣ ℕ] (u : Mˣ) :
    ∃ β : AddChar Y (AddChar Y M), (∀ y z, β y z = β z y) ∧
      ∀ i y, β (D.simpleTorus i) y = ↑(u ^ D.pairing (D.root i) y) := by
  obtain ⟨b, hb, hD⟩ := D.exists_rational_form
  obtain ⟨φ, hφ⟩ := exists_monoidHom_rat_apply_ofAdd_one u
  have hφ' (n : ℤ) : φ (.ofAdd (n : ℚ)) = u ^ n := by
    rw [← hφ, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  refine ⟨{
    toFun := fun y =>
      { toFun := fun z => (φ (.ofAdd (b y z)) : Mˣ)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun z z' => by simp }
    map_zero_eq_one' := by ext; simp
    map_add_eq_mul' := fun y y' => by ext; simp }, fun y z => ?_, fun i y => ?_⟩
  · simp [hb y z]
  · simp [hD, hφ']

/-- Over a commutative group with zero `K` in whose unit group every element has roots, for
instance an algebraically closed field, and for `q ≠ 0`, every Cartan datum has a symmetric
bicharacter `β` on `Y` with `β(dᵢhᵢ, y) = q^(-⟨αᵢ, y⟩)`. -/
theorem exists_bichar_simpleTorus_eq_zpow_neg {K : Type*} [CommGroupWithZero K]
    [IsRootableBy Kˣ ℕ] {q : K} (hq : q ≠ 0) :
    ∃ β : AddChar Y (AddChar Y K), (∀ y z, β y z = β z y) ∧
      ∀ i y, β (D.simpleTorus i) y = q ^ (-D.pairing (D.root i) y) := by
  obtain ⟨β, hβ, h⟩ := D.exists_bichar_simpleTorus (Units.mk0 q hq)⁻¹
  exact ⟨β, hβ, fun i y => by rw [h, inv_zpow', Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩

/-- Roots are needed: for `Y = ℤ`, `α = id` and `h = 2`, the value `β(1, 1)` of a bicharacter with
`β(h, y) = u^⟨α, y⟩` is a square root of `u`. -/
example {M : Type*} [CommMonoid M] {u : Mˣ} {β : AddChar ℤ (AddChar ℤ M)}
    (hβ : let D := rankOne (LinearMap.id : Module.Dual ℤ ℤ) 2 (by simp)
      ∀ i y, β (D.simpleTorus i) y = ↑(u ^ D.pairing (D.root i) y)) :
    β 1 1 ^ 2 = u := by
  have h : β (2 • 1) 1 = u := by simpa [simpleTorus_def] using hβ () 1
  rwa [AddChar.map_nsmul_eq_pow, pow_apply] at h

end TauCeti.CartanDatum
