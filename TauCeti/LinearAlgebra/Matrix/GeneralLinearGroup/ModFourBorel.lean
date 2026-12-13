/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination

/-!
# Matrices modulo four with a fixed point of order two

Let `ρ : M →* GL₂(ℤ/4ℤ)` be a representation of a monoid in which every `ρ g` fixes the vector
`2 e₁ = (2, 0)` of order two and satisfies `det (1 - ρ g) = 0`. If some `ρ g` has an odd
upper-right entry, then every `ρ g` is upper triangular: `ρ` takes values in the Borel subgroup
`TauCeti.GL2Borel (ZMod 4)`, so the cyclic subgroup of order four spanned by `e₁` is stable.
Without that odd entry, every `ρ g` also fixes `2 e₂ = (0, 2)`, so `ρ` acts trivially on the
vectors killed by two. This is the dichotomy `MonoidHom.forall_mulVec_eq_or_forall_mem_GL2Borel`.

The application is to an elliptic curve `C` over `ℚ` and the Galois representation on its
four-torsion `C[4] ≅ (ℤ/4ℤ)²`. When `4` divides `#C(𝔽_q)` for every odd prime `q` of good
reduction, Chebotarev's theorem gives `det (1 - ρ σ) = 0` for every Galois element `σ`, and a
rational point `P` of order two may be written `P = 2 e₁`. In the first case of the dichotomy
`C` already has full rational two-torsion. In the second, the image of `e₁` is a rational point
of order two on `C / ⟨P⟩` which together with the image of `C[2]` gives `C / ⟨P⟩` full rational
two-torsion (Kraus, §3.3).

For a matrix `g` fixing `2 e₁`, its upper-left entry is odd and its lower-left entry is even, so
its lower-right entry is odd as well, and then `det (1 - g) = -(g₀₁ g₁₀)` in `ℤ/4ℤ`. If `h` has an
odd upper-right entry, `det (1 - h) = 0` forces `h₁₀ = 0`, and then `det (1 - g h) = 0` forces
`g₁₀ = 0`. Only closure under products is used, so the results are stated for a monoid
homomorphism `ρ`; a subgroup or submonoid of `GL₂(ℤ/4ℤ)` is the case of its inclusion map.

## Main results

* `MonoidHom.apply_mem_GL2Borel_of_odd`: if every `ρ g` fixes `2 e₁` and has
  `det (1 - ρ g) = 0`, and some `ρ g` has an odd upper-right entry, then every `ρ g` lies in the
  Borel subgroup, that is, has lower-left entry zero.
* `MonoidHom.forall_mulVec_eq_or_forall_mem_GL2Borel`: under the first two hypotheses, either
  every `ρ g` also fixes `2 e₂`, or every `ρ g` lies in the Borel subgroup.

## References

* A. Kraus, *Majorations effectives pour l'équation de Fermat généralisée*, Canad. J. Math. 49
  (1997), 1139–1161, §3.3, p. 1146.
-/

public section

open Matrix

namespace MonoidHom

variable {M : Type*} [Monoid M]

/-- If `2 a = 2` in `ℤ/4ℤ`, then `a` is odd. -/
private lemma odd_of_mul_two_eq_two {a : ZMod 4} (h : a * 2 = 2) : Odd a := by
  rw [odd_iff_exists_bit1]
  revert a; decide

/-- In `ℤ/4ℤ`, an element that is not odd is killed by two. -/
private lemma mul_two_eq_zero_of_not_odd {b : ZMod 4} (h : ¬Odd b) : b * 2 = 0 := by
  rw [odd_iff_exists_bit1] at h
  revert b; decide

/-- In `ℤ/4ℤ`, an odd element is not a zero divisor. -/
private lemma eq_zero_of_odd_mul_eq_zero {b c : ZMod 4} (hb : Odd b) (h : b * c = 0) : c = 0 := by
  obtain ⟨k, rfl⟩ := hb
  revert k c; decide

/-- If `a` is odd, `c` is even and `a d - b c` is a unit in `ℤ/4ℤ`, then `d` is odd. -/
private lemma mul_two_eq_two_of_det {a b c d e : ZMod 4} (ha : a * 2 = 2) (hc : c * 2 = 0)
    (he : (a * d - b * c) * e = 1) : d * 2 = 2 := by
  revert a b c d e; decide

/-- The entries of an invertible matrix over `ℤ/4ℤ` fixing `2 e₁`: its upper-left entry is odd,
its lower-left entry is even and its lower-right entry is odd. -/
private lemma entries_of_mulVec_eq {g : GL (Fin 2) (ZMod 4)}
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![2, 0] = ![2, 0]) :
    g 0 0 * 2 = 2 ∧ g 1 0 * 2 = 0 ∧ g 1 1 * 2 = 2 := by
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero] at h0 h1
  refine ⟨h0, h1, mul_two_eq_two_of_det h0 h1 (b := g 0 1)
    (e := ((Matrix.GeneralLinearGroup.det g)⁻¹ : _)) ?_⟩
  rw [← det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, Units.mul_inv]

/-- For an invertible matrix over `ℤ/4ℤ` fixing `2 e₁`, `det (1 - g) = -(g₀₁ g₁₀)`. -/
private lemma det_one_sub_of_mulVec_eq {g : GL (Fin 2) (ZMod 4)}
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![2, 0] = ![2, 0]) :
    det (1 - (g : Matrix (Fin 2) (Fin 2) (ZMod 4))) = -(g 0 1 * g 1 0) := by
  obtain ⟨ha, -, hd⟩ := entries_of_mulVec_eq hg
  have key : (1 - g 0 0) * (1 - g 1 1) = 0 := by
    generalize g 0 0 = a at ha ⊢
    generalize g 1 1 = d at hd ⊢
    revert a d; decide
  rw [det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero]
  linear_combination key

/-- Let `ρ : M →* GL₂(ℤ/4ℤ)` be such that every `ρ g` fixes `2 e₁ = (2, 0)` and satisfies
`det (1 - ρ g) = 0`. If some `ρ τ` has an odd upper-right entry, then every `ρ g` is upper
triangular, that is, lies in the Borel subgroup. -/
theorem apply_mem_GL2Borel_of_odd (ρ : M →* GL (Fin 2) (ZMod 4))
    (hdet : ∀ g, det (1 - (ρ g : Matrix (Fin 2) (Fin 2) (ZMod 4))) = 0)
    (hfix : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![2, 0] = ![2, 0])
    {τ : M} (hτ : Odd (ρ τ 0 1)) (g : M) :
    ρ g ∈ TauCeti.GL2Borel (ZMod 4) := by
  have hprod : ∀ x, ρ x 0 1 * ρ x 1 0 = 0 := fun x ↦ by
    simpa [det_one_sub_of_mulVec_eq (hfix x)] using hdet x
  -- The lower-left entry of `ρ τ` vanishes, because its upper-right entry is odd.
  have hτ0 := eq_zero_of_odd_mul_eq_zero hτ (hprod τ)
  -- Expand the condition for `ρ (g * τ) = ρ g * ρ τ`.
  have hgτ := hprod (g * τ)
  simp only [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hτ0, mul_zero,
    add_zero] at hgτ
  obtain ⟨ha, -, -⟩ := entries_of_mulVec_eq (hfix g)
  obtain ⟨ha', -, -⟩ := entries_of_mulVec_eq (hfix τ)
  have hodd := ((odd_of_mul_two_eq_two ha).mul (odd_of_mul_two_eq_two ha')).mul hτ
  rw [TauCeti.GL2Borel.mem_iff]
  refine eq_zero_of_odd_mul_eq_zero hodd ?_
  linear_combination hgτ - ρ τ 1 1 * ρ τ 0 0 * hprod g

/-- Let `ρ : M →* GL₂(ℤ/4ℤ)` be such that every `ρ g` fixes `2 e₁ = (2, 0)` and satisfies
`det (1 - ρ g) = 0`. Then either every `ρ g` also fixes `2 e₂ = (0, 2)`, so that `ρ` acts
trivially on the vectors killed by two, or every `ρ g` lies in the Borel subgroup. -/
theorem forall_mulVec_eq_or_forall_mem_GL2Borel (ρ : M →* GL (Fin 2) (ZMod 4))
    (hdet : ∀ g, det (1 - (ρ g : Matrix (Fin 2) (Fin 2) (ZMod 4))) = 0)
    (hfix : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![2, 0] = ![2, 0]) :
    (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) (ZMod 4)) *ᵥ ![0, 2] = ![0, 2]) ∨
      ∀ g, ρ g ∈ TauCeti.GL2Borel (ZMod 4) := by
  by_cases h : ∃ τ, Odd (ρ τ 0 1)
  · obtain ⟨τ, hτ⟩ := h
    exact Or.inr (apply_mem_GL2Borel_of_odd ρ hdet hfix hτ)
  · refine Or.inl fun g ↦ ?_
    have hb := mul_two_eq_zero_of_not_odd fun hg ↦ h ⟨g, hg⟩
    obtain ⟨-, -, hd⟩ := entries_of_mulVec_eq (hfix g)
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb, hd]

end MonoidHom
