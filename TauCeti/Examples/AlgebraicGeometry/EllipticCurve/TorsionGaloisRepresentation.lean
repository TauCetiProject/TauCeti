/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.FieldTheory.GaloisGroups.Cubic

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
  obtain ⟨k, -, hk⟩ := exists_eq_pow_mul_of_pow_three_eq_two hζ (map_pow_three_eq_two τ hα₀) hα₀
  set α := ζ ^ (2 * k) * α₀ with hα_def
  have hα : α ^ 3 = 2 := pow_mul_pow_three_eq_two hζ3 hα₀ (2 * k)
  have hτα : τ α = α := by
    have hζ3k : (ζ ^ 3) ^ k = 1 := by rw [hζ3, one_pow]
    simp only [hα_def, map_mul, map_pow, hτζ, hk]
    linear_combination ζ ^ (2 * k) * α₀ * hζ3k
  -- `σ₀` sends `α` to `ζ α`: both are roots of the irreducible `X³ - 2`.
  have hζα : (ζ * α) ^ 3 = 2 := by simpa using pow_mul_pow_three_eq_two hζ3 hα 1
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Gal(Qbar/ℚ), σ₀ α = ζ * α :=
    (Normal.minpoly_eq_iff_mem_orbit Qbar).mp ((minpoly_eq_X_pow_three_sub_two hζα).trans
      (minpoly_eq_X_pow_three_sub_two hα).symm)
  -- `σ₀ ζ` is a primitive cube root of unity, hence `ζ` or `ζ²`.
  have hσ₀ζ : IsPrimitiveRoot (σ₀ ζ) 3 := hζ.map_of_injective σ₀.injective
  obtain ⟨j, hj, hσj⟩ := hζ.eq_pow_of_pow_eq_one hσ₀ζ.pow_eq_one
  interval_cases j
  · exact absurd (hσj.symm.trans (pow_zero ζ)) (hσ₀ζ.ne_one (by norm_num))
  · exact ⟨α, ζ, σ₀, τ, hα, hζ, hσ₀, by rw [← hσj, pow_one], hτα, hτζ⟩
  · refine ⟨α, ζ, σ₀ * τ, τ, hα, hζ, ?_, ?_, hτα, hτζ⟩
    · rw [AlgEquiv.mul_apply, hτα, hσ₀]
    · simp only [AlgEquiv.mul_apply, hτζ, map_pow, ← hσj]
      linear_combination ζ * hζ3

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
