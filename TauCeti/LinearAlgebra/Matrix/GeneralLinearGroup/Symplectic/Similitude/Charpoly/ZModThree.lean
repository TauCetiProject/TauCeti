/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Charpoly.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Characteristic polynomials of the similitudes of multiplier `-1` in `GSp₄(𝔽₃)`

Over `𝔽₃` the units are `±1`, and the scalars `±1` are similitudes of multiplier `1`. So the
multiplier `GSp₄(𝔽₃) → {±1}` descends to `PGSp₄(𝔽₃) = GSp₄(𝔽₃) / {±1}`, its kernel there is
`PSp₄(𝔽₃)`, and the lifts of the elements of `PGSp₄(𝔽₃) ∖ PSp₄(𝔽₃)` are exactly the similitudes
of multiplier `-1`. These are the possible values of Frobenius at `2` of an unramified mod-`3`
representation `G_ℚ₂ → GSp₄(𝔽₃)` with cyclotomic-inverse multiplier, since `2 ≡ -1 [MOD 3]`.

This file determines the characteristic polynomials of these similitudes. By the reciprocity of
`TauCeti.GSp.charpoly_of_card_eq_two` at `c = -1`, together with Newton's identity
`2 χ₂ = t² - tr (γ²)` for the coefficient `χ₂` of `X²`, a similitude `γ` of multiplier `-1` and
trace `t` has characteristic polynomial

```text
X⁴ - t X³ + (tr (γ²) - t²) X² + t X + 1,
```

so it is one of the nine polynomials `X⁴ + a X³ + b X² - a X + 1` with `a, b ∈ 𝔽₃`. Each of the
nine occurs. Replacing a lift `γ` by the other lift `-γ` replaces `a` by `-a`
(`Matrix.charpoly_neg`), so up to `X ↦ -X` there are six. These are the characteristic
polynomials attached to the ten outer conjugacy classes of `PGSp₄(𝔽₃)` in [BCGP25, Lemma 9.1.3];
for instance `X⁴ + 2 X² + 1 = (X² + 1)²` belongs to the three classes `2C`, `6G` and `6H`, so the
characteristic polynomial of a lift does not determine its class.

## Main results

* `TauCeti.GSp.charpoly_eq_of_multiplier_eq_neg_one`: the characteristic polynomial of a
  similitude of multiplier `-1` in `GSp₄(𝔽₃)`, in terms of `tr γ` and `tr (γ²)`.
* `TauCeti.GSp.exists_multiplier_eq_neg_one_charpoly_eq`: each `X⁴ + a X³ + b X² - a X + 1`
  is the characteristic polynomial of a similitude of multiplier `-1`.
* `TauCeti.GSp.setOf_charpoly_multiplier_eq_neg_one`: the characteristic polynomials of the
  similitudes of multiplier `-1` are exactly these nine polynomials;
  `TauCeti.GSp.ncard_setOf_charpoly_multiplier_eq_neg_one` counts them.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645 (2025), §9.1, Lemma 9.1.3 and the table after it.
-/

public section

open Matrix Polynomial

namespace TauCeti

namespace GSp

/-- **The characteristic polynomial of a similitude of multiplier `-1` in `GSp₄(𝔽₃)`**: a
similitude `γ` of multiplier `-1` and trace `t` has characteristic polynomial
`X⁴ - t X³ + (tr (γ²) - t²) X² + t X + 1`. -/
theorem charpoly_eq_of_multiplier_eq_neg_one {M : GSp (Fin 2) (ZMod 3)}
    (hM : multiplier (Fin 2) (ZMod 3) M = -1) :
    ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly =
      X ^ 4 - C ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).trace * X ^ 3 +
        C ((((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)) ^ 2).trace -
          ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).trace ^ 2) * X ^ 2 +
        C ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).trace * X + 1 := by
  have h := charpoly_of_card_eq_two (Fintype.card_fin 2) M
  set A := ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3))
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
  -- Newton's identity in degree two: `2 χ₂ = t² - tr (γ²)`, read off `det (1 - X γ)`.
  have hnewton := mul_coeff_charpolyRev_eq_neg_sum A 2
  have h₂ : A.charpolyRev.coeff 2 = A.charpoly.coeff 2 := by
    simpa [hcard] using coeff_charpolyRev_card_sub A (k := 2) (by simp)
  have h₁ : A.charpolyRev.coeff 1 = -A.trace := by
    rw [trace_eq_neg_charpoly_coeff, neg_neg, ← coeff_charpolyRev_card_sub A (by simp), hcard]
  norm_num [Finset.sum_range_succ, h₁, h₂] at hnewton
  have hb : A.charpoly.coeff 2 = (A ^ 2).trace - A.trace ^ 2 := by
    linear_combination (norm := ring_nf) 2 * hnewton
    reduce_mod_char
  rw [h, hb, hM]
  simp

/-- An explicit similitude of multiplier `-1` in `GSp₄(𝔽₃)`, written as a matrix with given trace
and trace of its square. -/
private lemma exists_mul_J_mul_transpose_eq_neg (a b : ZMod 3) :
    ∃ A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3),
      A * J (Fin 2) (ZMod 3) * Aᵀ = -J (Fin 2) (ZMod 3) ∧ A.trace = -a ∧
        (A ^ 2).trace - A.trace ^ 2 = b := by
  -- one witness for each `(a, b)`, in the coordinates `Fin 4 ≃ Fin 2 ⊕ Fin 2`
  have key : ∀ a b : ZMod 3, ∃ B ∈ ([!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2; 1, 0, 0, 0],
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2],
      !![0, 1, 0, 0; 2, 0, 0, 0; 0, 0, 0, 2; 0, 0, 1, 0],
      !![2, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 2; 1, 0, 0, 0],
      !![2, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2],
      !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 1],
      !![1, 1, 0, 0; 0, 0, 1, 2; 0, 0, 0, 2; 1, 0, 0, 0],
      !![1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2],
      !![2, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 2]] :
        List (Matrix (Fin 4) (Fin 4) (ZMod 3))),
      let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3) :=
        B.submatrix finSumFinEquiv finSumFinEquiv
      A * J (Fin 2) (ZMod 3) * Aᵀ = -J (Fin 2) (ZMod 3) ∧ A.trace = -a ∧
        (A ^ 2).trace - A.trace ^ 2 = b := by
    decide +kernel
  obtain ⟨B, -, hB⟩ := key a b
  exact ⟨_, hB⟩

/-- **Every `X⁴ + a X³ + b X² - a X + 1` over `𝔽₃` is the characteristic polynomial of a
similitude of multiplier `-1` in `GSp₄(𝔽₃)`.** -/
theorem exists_multiplier_eq_neg_one_charpoly_eq (a b : ZMod 3) :
    ∃ M : GSp (Fin 2) (ZMod 3), multiplier (Fin 2) (ZMod 3) M = -1 ∧
      ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly =
        X ^ 4 + C a * X ^ 3 + C b * X ^ 2 - C a * X + 1 := by
  obtain ⟨A, hJ, ht, rfl⟩ := exists_mul_J_mul_transpose_eq_neg a b
  -- `A⁻¹ = J Aᵀ J`, since `A J Aᵀ = -J` and `J² = -1`
  have hdet : IsUnit A.det := isUnit_det_of_right_inverse (B := J (Fin 2) (ZMod 3) * Aᵀ *
    J (Fin 2) (ZMod 3)) (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.neg_mul, J_squared, neg_neg])
  have hJ' : (GeneralLinearGroup.mk'' A hdet : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)) *
      J (Fin 2) (ZMod 3) * (GeneralLinearGroup.mk'' A hdet : Matrix _ _ (ZMod 3))ᵀ =
        ((-1 : (ZMod 3)ˣ) : ZMod 3) • J (Fin 2) (ZMod 3) := by
    rw [GeneralLinearGroup.val_mk'', hJ, Units.val_neg, Units.val_one, neg_one_smul]
  have hmem : GeneralLinearGroup.mk'' A hdet ∈ GSp (Fin 2) (ZMod 3) := mem_iff.2 ⟨-1, hJ'⟩
  have hM : multiplier (Fin 2) (ZMod 3) ⟨_, hmem⟩ = -1 := multiplier_eq_iff.2 hJ'
  refine ⟨⟨_, hmem⟩, hM, ?_⟩
  rw [charpoly_eq_of_multiplier_eq_neg_one hM]
  simp only [GeneralLinearGroup.val_mk'', ht, map_neg]
  ring

/-- **The characteristic polynomials of the similitudes of multiplier `-1` in `GSp₄(𝔽₃)`** are
exactly the nine polynomials `X⁴ + a X³ + b X² - a X + 1` with `a, b ∈ 𝔽₃`. -/
theorem setOf_charpoly_multiplier_eq_neg_one :
    {f : (ZMod 3)[X] | ∃ M : GSp (Fin 2) (ZMod 3), multiplier (Fin 2) (ZMod 3) M = -1 ∧
      ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly = f} =
      Set.range fun ab : ZMod 3 × ZMod 3 ↦
        X ^ 4 + C ab.1 * X ^ 3 + C ab.2 * X ^ 2 - C ab.1 * X + 1 := by
  ext f
  constructor
  · rintro ⟨M, hM, rfl⟩
    set A := ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3))
    refine ⟨(-A.trace, (A ^ 2).trace - A.trace ^ 2), ?_⟩
    rw [charpoly_eq_of_multiplier_eq_neg_one hM]
    simp only [map_neg]
    ring
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact exists_multiplier_eq_neg_one_charpoly_eq a b

/-- **There are nine characteristic polynomials of similitudes of multiplier `-1` in
`GSp₄(𝔽₃)`.** -/
theorem ncard_setOf_charpoly_multiplier_eq_neg_one :
    {f : (ZMod 3)[X] | ∃ M : GSp (Fin 2) (ZMod 3), multiplier (Fin 2) (ZMod 3) M = -1 ∧
      ((M : GL (Fin 2 ⊕ Fin 2) (ZMod 3)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3)).charpoly = f}.ncard = 9 := by
  rw [setOf_charpoly_multiplier_eq_neg_one, Set.ncard_range_of_injective]
  · simp
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h₃ := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 3) h
    have h₂ := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 2) h
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one] at h₃ h₂
    simp_all

end GSp

end TauCeti
