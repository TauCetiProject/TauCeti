/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# Examples of the mod `n` Galois representation of an elliptic curve

Checks of `WeierstrassCurve.torsionGaloisRepresentation` over the algebraic closure `Qbar` of `ℚ`,
on the curve `E : y² = x³ - 2`.

* The `1`-torsion is zero, the `0`-torsion is every point, and the `2`-torsion has four points and
  rank two over `ZMod 2`.
* On `E[2]` the module structure reads integers modulo `2`: `(3 : ZMod 2)` acts as the identity.
* Fix a cube root `α` of `2` and a primitive cube root of unity `ζ`, and put `Pᵢ = (ζⁱ α, 0)`,
  the three points of order two. There are automorphisms `σ, τ` of `Qbar` with `σ α = ζ α`,
  `σ ζ = ζ`, `τ α = α` and `τ ζ = ζ²`. Then `σ P₀ = P₁ ≠ P₀` and `τ P₁ = P₂ ≠ P₁`, so the action is
  nontrivial, and `(σ τ) P₀ = P₁` while `(τ σ) P₀ = P₂`: the representation is a monoid
  homomorphism for the composition `σ τ = σ ∘ τ`, and reversing it gives a different answer.

## Implementation notes

The automorphisms are found without computing the degree of the splitting field: `τ` is any
automorphism with `τ ζ = ζ²`, and `α` is chosen to be the cube root of `2` that `τ` fixes; `σ` is
an automorphism with `σ α = ζ α`, composed with `τ` when it moves `ζ`.
-/

public section

noncomputable section

open Polynomial WeierstrassCurve

namespace TauCeti.Examples.TorsionGaloisRepresentation

/-- The algebraic closure of `ℚ`. -/
local notation "Qbar" => AlgebraicClosure ℚ

/-- The curve `y² = x³ - 2` over `ℚ`. -/
abbrev E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -2⟩

/-- The discriminant of `y² = x³ - 2` is `-1728`. -/
theorem Δ_E : E.Δ = -1728 := by
  simp [Δ, b₂, b₄, b₆, b₈]
  norm_num

instance : E.IsElliptic := by
  rw [isElliptic_iff, Δ_E]
  exact IsUnit.mk0 _ (by norm_num)

/-! ### Automorphisms of `Qbar` acting on the cube roots of `2` and of unity -/

/-- An automorphism of `Qbar` permutes the cube roots of `2`. -/
theorem map_pow_three_eq_two (σ : Gal(Qbar/ℚ)) {β : Qbar} (hβ : β ^ 3 = 2) : σ β ^ 3 = 2 := by
  rw [← map_pow, hβ, map_ofNat]

/-- A cube root of `2` is nonzero. -/
theorem ne_zero_of_pow_three_eq_two {β : Qbar} (hβ : β ^ 3 = 2) : β ≠ 0 := by
  rintro rfl
  norm_num at hβ

/-- Multiplying a cube root of `2` by a power of a cube root of unity gives a cube root of `2`. -/
theorem pow_mul_pow_three_eq_two {ζ β : Qbar} (hζ : ζ ^ 3 = 1) (hβ : β ^ 3 = 2) (i : ℕ) :
    (ζ ^ i * β) ^ 3 = 2 := by
  rw [mul_pow, pow_right_comm, hζ, one_pow, one_mul, hβ]

/-- `2` has no cube root in `ℚ`. -/
theorem pow_three_ne_two (b : ℚ) : b ^ 3 ≠ 2 := by
  intro hb
  -- a rational cube root of the integer `2` is an integer
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (b : ℝ) = m := by
    by_contra h
    exact irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hb) h (by norm_num) ⟨b, rfl⟩
  have hm3 : m ^ 3 = 2 := by
    have : (m : ℝ) ^ 3 = 2 := by rw [← hm]; exact_mod_cast hb
    exact_mod_cast this
  have hn3 : m.natAbs ^ 3 = 2 := by simpa [Int.natAbs_pow] using congrArg Int.natAbs hm3
  have hn : m.natAbs < 2 := by
    by_contra h
    have := Nat.pow_le_pow_left (not_lt.mp h) 3
    omega
  interval_cases m.natAbs <;> simp_all

/-- `X³ - 2` is the minimal polynomial over `ℚ` of each of its roots in `Qbar`. -/
theorem minpoly_eq {β : Qbar} (hβ : β ^ 3 = 2) : minpoly ℚ β = X ^ 3 - C 2 :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime Nat.prime_three
    pow_three_ne_two) (by simp [hβ]) (monic_X_pow_sub_C _ (by norm_num))).symm

/-- Every cube root of `2` is `ζ ^ i * β₀` for a fixed cube root `β₀` and some `i < 3`. -/
theorem exists_eq_pow_mul {ζ : Qbar} (hζ : IsPrimitiveRoot ζ 3) {β β₀ : Qbar} (hβ : β ^ 3 = 2)
    (hβ₀ : β₀ ^ 3 = 2) : ∃ i < 3, β = ζ ^ i * β₀ := by
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := β / β₀)
    (by rw [div_pow, hβ, hβ₀, div_self two_ne_zero])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ (ne_zero_of_pow_three_eq_two hβ₀)]⟩

/-- **The automorphisms of the check.** There are a cube root `α` of `2`, a primitive cube root of
unity `ζ`, and automorphisms `σ, τ` of `Qbar` with `σ α = ζ α`, `σ ζ = ζ`, `τ α = α`, `τ ζ = ζ²`. -/
theorem exists_galois_data : ∃ (α ζ : Qbar) (σ τ : Gal(Qbar/ℚ)), α ^ 3 = 2 ∧ IsPrimitiveRoot ζ 3 ∧
    σ α = ζ * α ∧ σ ζ = ζ ∧ τ α = α ∧ τ ζ = ζ ^ 2 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) 3 := hζ.pow_of_coprime 2 (by norm_num)
  have hζ3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  -- `τ` sends `ζ` to `ζ²`: both are roots of the cyclotomic polynomial `Φ₃`.
  obtain ⟨τ, hτζ⟩ : ∃ τ : Gal(Qbar/ℚ), τ ζ = ζ ^ 2 :=
    (Normal.minpoly_eq_iff_mem_orbit Qbar).mp
      ((cyclotomic_eq_minpoly_rat hζ2 (by norm_num)).symm.trans
        (cyclotomic_eq_minpoly_rat hζ (by norm_num)))
  -- `α` is the cube root of `2` fixed by `τ`.
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qbar) (by norm_num : 0 < 3)
  obtain ⟨k, -, hk⟩ := exists_eq_pow_mul hζ (map_pow_three_eq_two τ hα₀) hα₀
  set α := ζ ^ (2 * k) * α₀ with hα_def
  have hα : α ^ 3 = 2 := pow_mul_pow_three_eq_two hζ3 hα₀ (2 * k)
  have hτα : τ α = α := by
    rw [hα_def, map_mul, map_pow, hτζ, hk, ← pow_mul, ← mul_assoc, ← pow_add,
      pow_eq_pow_of_modEq (b := 2 * k) (by unfold Nat.ModEq; omega) hζ3]
  -- `σ₀` sends `α` to `ζ α`: both are roots of the irreducible `X³ - 2`.
  have hζα : (ζ * α) ^ 3 = 2 := by simpa using pow_mul_pow_three_eq_two hζ3 hα 1
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Gal(Qbar/ℚ), σ₀ α = ζ * α :=
    (Normal.minpoly_eq_iff_mem_orbit Qbar).mp ((minpoly_eq hζα).trans (minpoly_eq hα).symm)
  -- `σ₀ ζ` is a primitive cube root of unity, hence `ζ` or `ζ²`.
  have hσ₀ζ : IsPrimitiveRoot (σ₀ ζ) 3 := hζ.map_of_injective σ₀.injective
  obtain ⟨j, hj, hσj⟩ := hζ.eq_pow_of_pow_eq_one hσ₀ζ.pow_eq_one
  interval_cases j
  · exact absurd (hσj.symm.trans (pow_zero ζ)) (hσ₀ζ.ne_one (by norm_num))
  · exact ⟨α, ζ, σ₀, τ, hα, hζ, hσ₀, by rw [← hσj, pow_one], hτα, hτζ⟩
  · refine ⟨α, ζ, σ₀ * τ, τ, hα, hζ, ?_, ?_, hτα, hτζ⟩
    · rw [AlgEquiv.mul_apply, hτα, hσ₀]
    · rw [AlgEquiv.mul_apply, hτζ, map_pow, ← hσj, ← pow_mul,
        pow_eq_pow_of_modEq (b := 1) (by decide) hζ3, pow_one]

/-! ### The points of `E` -/

/-- A cube root `β` of `2` gives a nonsingular point `(β, 0)` of `E`. -/
theorem nonsingular {β : Qbar} (hβ : β ^ 3 = 2) : (E⁄Qbar).toAffine.Nonsingular β 0 := by
  rw [Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [Affine.equation_iff]
    simp [hβ]
  · simpa using ne_zero_of_pow_three_eq_two hβ

section Points

variable [DecidableEq Qbar]

/-- The `n`-torsion of `E` over `Qbar`. -/
abbrev Tors (n : ℕ) : AddSubgroup (E⁄Qbar).toAffine.Point :=
  AddSubgroup.torsionBy (E⁄Qbar).toAffine.Point (n : ℤ)

/-- The mod `n` representation of `E` over `Qbar`. -/
abbrev ρ (n : ℕ) := E.torsionGaloisRepresentation Qbar n

/-! ### Torsion at `n = 0, 1, 2` -/

/-- The `1`-torsion is zero. -/
example (P : Tors 1) : P = 0 :=
  Subtype.ext <| by simpa using AddSubgroup.torsionBy.nsmul P

/-- The `0`-torsion is every point; no rank or finiteness statement is made there. -/
example : Tors 0 = ⊤ := by
  simp only [Tors, Nat.cast_zero]
  exact TauCeti.AddSubgroup.torsionBy_zero (E⁄Qbar).toAffine.Point

/-- The `2`-torsion has rank two over `ZMod 2`. -/
example : Module.finrank (ZMod 2) (Tors 2) = 2 :=
  (E⁄Qbar).finrank_torsionBy (by norm_num) (by norm_num)

/-- On `E[2]`, the integer `3` acts through its residue modulo `2`, as the identity. -/
example (P : Tors 2) : (3 : ZMod 2) • P = P ∧ (0 : ZMod 2) • P = 0 :=
  ⟨by rw [show (3 : ZMod 2) = 1 by decide, one_smul], zero_smul _ P⟩

/-- On `E[n]`, an integer acts through its residue modulo `n`. -/
example (n : ℕ) (a : ℤ) (P : Tors n) : (a : ZMod n) • P = a • P :=
  Int.cast_smul_eq_zsmul (ZMod n) a P

/-! ### The points of order two -/

/-- The point `(β, 0)` of order two attached to a cube root `β` of `2`. -/
def pt {β : Qbar} (hβ : β ^ 3 = 2) : Tors 2 :=
  ⟨.some β 0 (nonsingular hβ), Affine.Point.some_mem_torsionBy_two _ (by
    rw [Affine.evalEval_polynomialY]
    simp)⟩

/-- Distinct cube roots of `2` give distinct points of order two. -/
theorem pt_inj {β β' : Qbar} (hβ : β ^ 3 = 2) (hβ' : β' ^ 3 = 2) : pt hβ = pt hβ' ↔ β = β' := by
  simp [pt, Subtype.ext_iff]

/-- The representation applies `σ` to the abscissa of `(β, 0)`. -/
theorem ρ_pt (σ : Gal(Qbar/ℚ)) {β : Qbar} (hβ : β ^ 3 = 2) :
    ρ 2 σ (pt hβ) = pt (map_pow_three_eq_two σ hβ) :=
  Subtype.ext <| by
    rw [ρ, coe_torsionGaloisRepresentation_apply]
    simp [pt, Affine.Point.map_some]

/-! ### The action on the points of order two -/

/-- **Nontrivial action, and composition order.** With `Pᵢ = (ζⁱ α, 0)`: `σ P₀ = P₁ ≠ P₀`,
`τ P₁ = P₂ ≠ P₁`, `(σ τ) P₀ = P₁` and `(τ σ) P₀ = P₂ ≠ P₁`. -/
theorem action_on_two_torsion : ∃ (α ζ : Qbar) (hα : α ^ 3 = 2) (hα₁ : (ζ * α) ^ 3 = 2)
    (hα₂ : (ζ ^ 2 * α) ^ 3 = 2) (σ τ : Gal(Qbar/ℚ)),
    ρ 2 σ (pt hα) = pt hα₁ ∧ pt hα₁ ≠ pt hα ∧
    ρ 2 τ (pt hα₁) = pt hα₂ ∧ pt hα₂ ≠ pt hα₁ ∧
    ρ 2 (σ * τ) (pt hα) = pt hα₁ ∧ ρ 2 (τ * σ) (pt hα) = pt hα₂ := by
  obtain ⟨α, ζ, σ, τ, hα, hζ, hσα, -, hτα, hτζ⟩ := exists_galois_data
  have hζ3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hα0 : α ≠ 0 := ne_zero_of_pow_three_eq_two hα
  have hα₁ : (ζ * α) ^ 3 = 2 := by simpa using pow_mul_pow_three_eq_two hζ3 hα 1
  have hα₂ : (ζ ^ 2 * α) ^ 3 = 2 := pow_mul_pow_three_eq_two hζ3 hα 2
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have hζ2 : ζ ^ 2 ≠ ζ := fun h ↦ absurd
    (hζ.pow_inj (by norm_num) (by norm_num) (h.trans (pow_one ζ).symm)) (by norm_num)
  have hτ₁ : τ (ζ * α) = ζ ^ 2 * α := by rw [map_mul, hτζ, hτα]
  refine ⟨α, ζ, hα, hα₁, hα₂, σ, τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ρ_pt, pt_inj]
    exact hσα
  · rw [Ne, pt_inj]
    intro h
    exact hζ1 (mul_right_cancel₀ hα0 (h.trans (one_mul α).symm))
  · rw [ρ_pt, pt_inj]
    exact hτ₁
  · rw [Ne, pt_inj]
    exact fun h ↦ hζ2 (mul_right_cancel₀ hα0 h)
  · rw [map_mul, mul_apply_eq_comp, ρ_pt, ρ_pt, pt_inj, hτα, hσα]
  · rw [map_mul, mul_apply_eq_comp, ρ_pt, ρ_pt, pt_inj, hσα, hτ₁]

end Points

open Classical in
/-- In characteristic zero the `2`-torsion has four points. -/
example : Nat.card (AddSubgroup.torsionBy (E⁄Qbar).toAffine.Point ((2 : ℕ) : ℤ)) = 4 := by
  rw [(E⁄Qbar).natCard_torsionBy (by norm_num)]
  norm_num

end TauCeti.Examples.TorsionGaloisRepresentation
