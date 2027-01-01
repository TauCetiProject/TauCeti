/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Nullstellensatz
import TauCeti.Algebra.MvPolynomial.SchwartzZippel
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Line.Restriction
import TauCeti.RingTheory.MvPolynomial.VanishingOnFinset

/-!
# Kakeya sets over finite fields

Let `F` be a finite field with `q` elements and `σ` a finite type with `n` elements. A set
`K ⊆ F^σ` is a Kakeya set when it contains a full line `{y + a • x | a ∈ F}` in every direction
`x`. Dvir's theorem, with the bound of Alon and Tao, says that such a set has at least
`(q + n - 1 choose n)` points, and hence at least `qⁿ / n!`.

The proof is the polynomial method. If `K` had fewer points, a nonzero polynomial `P` of total
degree at most `q - 1` would vanish on `K`. On each line of `K` the restriction of `P` is a
polynomial in one variable of degree at most `q - 1` with `q` roots, hence zero; its coefficient
in the degree of `P` is the top homogeneous component of `P` evaluated at the direction of the
line. So the top homogeneous component vanishes on all of `F^σ`, and having degree below `q` in
every variable it is zero, a contradiction.

Dvir's earlier bound asks less of `K`: if for each of more than `d qⁿ⁻¹` directions `y` there is a
`z` such that `z + a • y` lies in `K` for at least `d + 2` parameters `a ∈ F`, then `K` has at least
`(d + n - 1 choose n - 1)` points. For `y ≠ 0` these are `d + 2` different points of a line.
For `d = 0` the bound says that `K` is nonempty. For `d ≥ 1`, if it fails, a nonzero homogeneous
polynomial `g` of degree `d` vanishes on `K`. Being homogeneous, it then vanishes at
`a⁻¹ • (z + a • y) = y + a⁻¹ • z` for the nonzero ones among these `a`. So the polynomial
`t ↦ g (y + t • z)` in one variable, of degree at most `d`, has at least `d + 1` different roots
`t = a⁻¹`; hence it is zero, and at `t = 0` this says that `g` vanishes at `y`. (If `z = 0`, all
these points are `y`.) A nonzero polynomial of degree `d` has at most `d qⁿ⁻¹` zeros in `Fⁿ` by the
Schwartz–Zippel lemma, a contradiction.

## Main results

* `Finset.choose_le_card_of_isKakeya`: a Kakeya set in `F^σ` has at least
  `(q + n - 1 choose n)` points.
* `Finset.pow_le_factorial_mul_card_of_isKakeya`: a Kakeya set in `F^σ` has at least
  `qⁿ / n!` points, stated as `qⁿ ≤ n! * #K`.
* `Finset.choose_le_card_of_many_rich_lines`: a set that contains `z + a • y` for at least `d + 2`
  parameters `a`, with some `z` depending on `y`, for more than `d qⁿ⁻¹` directions `y`, has at
  least `(d + n - 1 choose n - 1)` points.

## References

* Z. Dvir, *On the size of Kakeya sets in finite fields*, J. Amer. Math. Soc. 22 (2009),
  1093–1097, Theorem 3 of arXiv:0803.2336v3; the argument giving the bound
  `(q + n - 1 choose n)` is credited there to N. Alon and T. Tao; the bound for sets meeting
  many lines in many points is Theorem 2 there, proved in its Section 2.
-/

public section

namespace Finset

open MvPolynomial

variable {σ F : Type*} [Fintype σ] [Field F] [Finite F]

/-- **Dvir's theorem** (with the bound of Alon and Tao): a set `K` of points of `F^σ`, where `F`
is a finite field with `q` elements and `σ` has `n` elements, that contains a line
`{y + a • x | a ∈ F}` in every direction `x` has at least `(q + n - 1 choose n)` points. -/
theorem choose_le_card_of_isKakeya (K : Finset (σ → F))
    (hK : ∀ x : σ → F, ∃ y, ∀ a : F, y + a • x ∈ K) :
    (Nat.card F + Fintype.card σ - 1).choose (Fintype.card σ) ≤ #K := by
  classical
  have := Fintype.ofFinite F
  have hq : 0 < Nat.card F := Nat.card_pos
  by_contra! hK_lt
  have hb : Nat.card F - 1 + Fintype.card σ = Nat.card F + Fintype.card σ - 1 := by omega
  obtain ⟨P, hP0, hdeg, hzero⟩ := K.exists_ne_zero_totalDegree_le_eval_eq_zero (Nat.card F - 1)
    (by rwa [hb])
  have hdeg_lt : P.totalDegree < #(univ : Finset F) := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    omega
  -- The top homogeneous component of `P` vanishes at every direction `x`: it is the leading
  -- coefficient of the restriction of `P` to a line of `K` in direction `x`, which is zero.
  refine homogeneousComponent_totalDegree_ne_zero P hP0
    (eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ univ) (fun i ↦ ?_) (fun x _ ↦ ?_))
  · exact (degreeOf_le_totalDegree _ i).trans_lt
      ((homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans_lt hdeg_lt)
  · obtain ⟨y, hy⟩ := hK x
    have hline := P.aeval_C_add_C_mul_X_eq_zero_of_eval_eq_zero y x univ hdeg_lt
      fun t _ ↦ hzero _ (hy t)
    have hcoeff := P.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id F) y x le_rfl
    rw [aeval_def, Polynomial.algebraMap_eq] at hline
    rwa [coe_eval₂Hom, RingHom.comp_id, hline, Polynomial.coeff_zero, eval₂_id, eq_comm] at hcoeff

/-- A Kakeya set in `F^σ`, where `F` is a finite field with `q` elements and `σ` has `n`
elements, has at least `qⁿ / n!` points. -/
theorem pow_le_factorial_mul_card_of_isKakeya (K : Finset (σ → F))
    (hK : ∀ x : σ → F, ∃ y, ∀ a : F, y + a • x ∈ K) :
    Nat.card F ^ Fintype.card σ ≤ (Fintype.card σ).factorial * #K :=
  calc Nat.card F ^ Fintype.card σ ≤ (Nat.card F).ascFactorial (Fintype.card σ) :=
        Nat.pow_succ_le_ascFactorial _ _
    _ = (Fintype.card σ).factorial *
          (Nat.card F + Fintype.card σ - 1).choose (Fintype.card σ) :=
        Nat.ascFactorial_eq_factorial_mul_choose' _ _
    _ ≤ (Fintype.card σ).factorial * #K :=
        Nat.mul_le_mul_left _ (choose_le_card_of_isKakeya K hK)

/-- **Dvir's bound for sets meeting many lines in many points.** Let `F` be a finite field with
`q` elements, `σ` a type with `n` elements and `K, L` sets of points of `F^σ`. If `L` has more
than `d qⁿ⁻¹` elements and every `y ∈ L` is the direction of a line `{z + a • y | a ∈ F}` along
which at least `d + 2` parameters `a` give points of `K`, then `K` has at least
`(d + n - 1 choose n - 1)` points.

For `y ≠ 0` distinct parameters give distinct points, so this is the bound for lines carrying
`d + 2` points of `K`. For `y = 0` the hypothesis asks only for one point of `K`. -/
theorem choose_le_card_of_many_rich_lines (K L : Finset (σ → F)) (d : ℕ)
    (hL : d * Nat.card F ^ (Fintype.card σ - 1) < #L)
    (hrich : ∀ y ∈ L, ∃ z : σ → F, ∃ T : Finset F, d + 2 ≤ #T ∧ ∀ a ∈ T, z + a • y ∈ K) :
    (d + Fintype.card σ - 1).choose (Fintype.card σ - 1) ≤ #K := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨y₀, hy₀⟩ : L.Nonempty := card_pos.mp (by omega)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨z, T, hT, hTK⟩ := hrich y₀ hy₀
    obtain ⟨a, ha⟩ : T.Nonempty := card_pos.mp (by omega)
    simpa using card_pos.mpr ⟨_, hTK a ha⟩
  -- With no coordinates `F^σ` is a single point, which `d ≥ 1` rules out.
  have hσ : 1 ≤ Fintype.card σ := by
    by_contra! h
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp (by omega)
    have := (card_le_univ L).trans_eq (Fintype.card_unique (α := σ → F))
    rw [show Fintype.card σ = 0 by omega, pow_zero, mul_one] at hL
    omega
  by_contra! hK
  obtain ⟨g, hg0, hgh, hgK⟩ := TauCeti.exists_isHomogeneous_ne_zero_eval_eq_zero hσ K d hK
  -- The homogeneous `g` vanishes at every point of `L`.
  have hgL : ∀ y ∈ L, eval y g = 0 := by
    intro y hy
    obtain ⟨z, T, hT, hTK⟩ := hrich y hy
    have hcard : d + 1 ≤ #((T.erase 0).image (·⁻¹)) := by
      rw [card_image_of_injective _ inv_injective]
      have := card_sub_one_le_card_erase (s := T) (a := (0 : F))
      omega
    -- `g` vanishes at `y + a⁻¹ • z = a⁻¹ • (z + a • y)` for the nonzero `a ∈ T`, so
    -- `t ↦ g (y + t • z)` has more than `d` roots `t = a⁻¹`, hence `g` vanishes at `y`.
    have hline : ∀ t ∈ (T.erase 0).image (·⁻¹), eval (y + t • z) g = 0 := by
      simp only [mem_image, forall_exists_index, and_imp]
      rintro _ a ha rfl
      rw [show y + a⁻¹ • z = a⁻¹ • (z + a • y) by
        rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_mem_erase ha), one_smul, add_comm],
        hgh.eval_smul, hgK _ (hTK a (mem_of_mem_erase ha)), mul_zero]
    simpa using g.eval_eq_zero_of_eval_eq_zero_on_line y z _
      (by rw [hgh.totalDegree hg0]; omega) hline 0
  have hsub : L ⊆ (Fintype.piFinset fun _ : σ ↦ (univ : Finset F)).filter (eval · g = 0) :=
    fun y hy ↦ by simp [hgL y hy]
  have := (card_le_card hsub).trans (card_filter_piFinset_eval_eq_zero_le hg0 univ)
  rw [hgh.totalDegree hg0, card_univ, ← Nat.card_eq_fintype_card, mul_comm] at this
  omega

end Finset
