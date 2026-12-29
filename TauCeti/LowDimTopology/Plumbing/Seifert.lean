/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung
public import TauCeti.LowDimTopology.Plumbing.String.Basic

/-!
# Seifert-fibered plumbings and their definiteness

A Seifert-fibered rational homology sphere over `S²` with normalized Seifert invariants
`(b; (α₁, β₁), …, (αᵣ, βᵣ))`, where `αᵢ > βᵢ > 0`, is the boundary of a star-shaped plumbing of
spheres: a central sphere of framing `-b`, and for each `i` a linear leg of spheres of framings
`-cᵢ₁, …, -cᵢₛ`, attached to the central sphere through the first, where
`αᵢ / βᵢ = [[cᵢ₁, …, cᵢₛ]] = cᵢ₁ - 1 / (cᵢ₂ - ⋯ - 1 / cᵢₛ)` is the Hirzebruch–Jung continued
fraction, every `cᵢⱼ ≥ 2`. Its rational **Euler number** is `e = -b + ∑ᵢ βᵢ / αᵢ`, and the
plumbing is negative definite exactly when `e < 0`.

`TauCeti.seifertPlumbing b L` is the star-shaped plumbing graph with central framing `-b` and legs
`L i`, the digit lists of the continued fractions, on the vertex type
`Option (Σ i, Fin (L i).length)`: `none` is the central sphere and `some ⟨i, j⟩` the `j`-th sphere
of the `i`-th leg, counted from the centre. The base genus of the Seifert fibration does not enter
the intersection form, so it is not recorded here.

**The definiteness criterion.** When every digit is at least `2`, the plumbing is negative definite
exactly when `-b + ∑ᵢ [[L i]]⁻¹ < 0` (`TauCeti.isNegativeDefinite_seifertPlumbing_iff`); for the
normalized legs `L i = hjExpansion αᵢ βᵢ` this is `e < 0`
(`TauCeti.isNegativeDefinite_seifertPlumbing_hjExpansion_iff`). In particular, with no legs the
plumbing is a single sphere, negative definite exactly when `-b < 0`
(`TauCeti.isNegativeDefinite_seifertPlumbing_of_isEmpty_iff`).

The proof is a completion of squares on each leg, the Schur complement of the central vertex. On
the string `[[c₁, …, cₛ]]` the vector `vⱼ = uⱼ₊₁` of the recurrence `u₀ = 1`,
`u₁ = [[c₁, …, cₛ]]⁻¹`, `uⱼ₊₂ = cⱼ₊₁ uⱼ₊₁ - uⱼ` solves `A v = -e₁`, with first coordinate
`[[c₁, …, cₛ]]⁻¹` (`TauCeti.stringPlumbing_mulVec_hjSeq`). Since the string is negative definite,
`(y - t v)ᵀ A (y - t v) ≤ 0` gives `yᵀ A y ≤ -2 t y₁ + t² [[c₁, …, cₛ]]⁻¹` for every rational `y`
and `t` (`TauCeti.dotProduct_mulVec_stringPlumbing_le`), with equality at `y = t v`. Splitting the
intersection form of the star into the central term `-b x₀²`, the cross terms `2 x₀ xᵢ₁` and the
forms of the legs (`TauCeti.dotProduct_map_intCast_mulVec_seifertPlumbing`), and taking `t = x₀`,
the form is at most `e x₀²`, with equality on the vector `(1, v₁, …, vᵣ)`.

**Check.** The Poincaré homology sphere `Σ(2, 3, 5)` has normalized invariants
`(2; (2, 1), (3, 2), (5, 4))`, legs `[2]`, `[2, 2]` and `[2, 2, 2, 2]` and
`e = -2 + 1/2 + 2/3 + 4/5 = -1/30 < 0`, so its plumbing is negative definite
(`TauCeti.isNegativeDefinite_seifertPlumbing_poincare`). This plumbing is the star with arms of one,
two and four `-2`-spheres around a `-2`-sphere, the `E₈` configuration of `TauCeti.e8Plumbing`.
Taking the central framing `-1` instead gives `e = 29/30 > 0`, and the plumbing is not negative
definite (`TauCeti.not_isNegativeDefinite_seifertPlumbing_poincare_one`).

## Main definitions

* `TauCeti.seifertPlumbing`: the star-shaped plumbing graph of a central framing and a family of
  legs.

## Main results

* `TauCeti.dotProduct_map_intCast_mulVec_seifertPlumbing`: the intersection form of the star as
  the central term, the cross terms and the forms of the legs.
* `TauCeti.isNegativeDefinite_seifertPlumbing_iff`: the star is negative definite exactly when
  `-b + ∑ᵢ [[L i]]⁻¹ < 0`.
* `TauCeti.isNegativeDefinite_seifertPlumbing_hjExpansion_iff`: for normalized Seifert invariants,
  the plumbing is negative definite exactly when `e = -b + ∑ᵢ βᵢ / αᵢ < 0`.

## References

* W. D. Neumann and F. Raymond, *Seifert manifolds, plumbing, µ-invariant and orientation
  reversing maps*, Algebraic and Geometric Topology (Santa Barbara, 1977), Lecture Notes in Math.
  664, Springer (1978), 163–196, for the plumbing of a Seifert fibration and its Euler number.
* A. Némethi, *On the Ozsváth–Szabó invariant of negative definite plumbed 3-manifolds*,
  Geom. Topol. **9** (2005), [arXiv:math/0310083](https://arxiv.org/abs/math/0310083), §11, for
  the star-shaped plumbings of Seifert rational homology spheres and the criterion `e < 0`.
-/

open scoped Matrix
open TauCeti.HirzebruchJung

public section

namespace TauCeti

variable {ι : Type*}

/-- The adjacency of the star-shaped plumbing graph: the centre meets the first sphere of each leg,
and two spheres of the same leg meet when they are consecutive. -/
private def SeifertAdj (L : ι → List ℕ) :
    Option (Σ i, Fin (L i).length) → Option (Σ i, Fin (L i).length) → Prop
  | none, none => False
  | none, some p => (p.2 : ℕ) = 0
  | some p, none => (p.2 : ℕ) = 0
  | some p, some q => p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)

private instance [DecidableEq ι] (L : ι → List ℕ) : DecidableRel (SeifertAdj L)
  | none, none => inferInstanceAs (Decidable False)
  | none, some _ => inferInstanceAs (Decidable (_ = _))
  | some _, none => inferInstanceAs (Decidable (_ = _))
  | some _, some _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The **star-shaped plumbing** of a central framing `-b` and legs `L i`: a central sphere of
framing `-b`, and for each `i` a string of spheres of framings `-(L i)[0], -(L i)[1], …`, whose
first sphere meets the central one. For the Hirzebruch–Jung expansions `L i = hjExpansion αᵢ βᵢ`
this is the plumbing of the Seifert fibration with normalized invariants `(b; (αᵢ, βᵢ))`. -/
def seifertPlumbing [DecidableEq ι] (b : ℤ) (L : ι → List ℕ) :
    PlumbingGraph (Option (Σ i, Fin (L i).length)) where
  toSimpleGraph :=
    { Adj := SeifertAdj L
      symm := ⟨by
        rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h <;> simp only [SeifertAdj] at h ⊢
        · exact h
        · exact h
        · exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨by
        rintro (_ | ⟨i, j⟩) h <;> simp only [SeifertAdj] at h
        omega⟩ }
  decidableAdj := inferInstance
  weight v := v.elim (-b) fun p => -((L p.1)[p.2] : ℤ)

section Basic

variable [DecidableEq ι] (b : ℤ) (L : ι → List ℕ)

/-- The central sphere has framing `-b`. -/
@[simp]
theorem seifertPlumbing_weight_none : (seifertPlumbing b L).weight none = -b :=
  (rfl)

/-- The `j`-th sphere of the `i`-th leg has framing `-(L i)[j]`. -/
@[simp]
theorem seifertPlumbing_weight_some (i : ι) (j : Fin (L i).length) :
    (seifertPlumbing b L).weight (some ⟨i, j⟩) = -((L i)[j] : ℤ) :=
  (rfl)

/-- The central sphere meets exactly the first sphere of each leg. -/
@[simp]
theorem seifertPlumbing_adj_none_some (i : ι) (j : Fin (L i).length) :
    (seifertPlumbing b L).toSimpleGraph.Adj none (some ⟨i, j⟩) ↔ (j : ℕ) = 0 :=
  Iff.rfl

/-- The first sphere of each leg meets the central sphere. -/
@[simp]
theorem seifertPlumbing_adj_some_none (i : ι) (j : Fin (L i).length) :
    (seifertPlumbing b L).toSimpleGraph.Adj (some ⟨i, j⟩) none ↔ (j : ℕ) = 0 :=
  Iff.rfl

/-- Two spheres of the legs meet exactly when they lie on the same leg and are consecutive on it. -/
@[simp]
theorem seifertPlumbing_adj_some_some (i i' : ι) (j : Fin (L i).length)
    (j' : Fin (L i').length) :
    (seifertPlumbing b L).toSimpleGraph.Adj (some ⟨i, j⟩) (some ⟨i', j'⟩) ↔
      i = i' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j) :=
  Iff.rfl

end Basic

/-! ### The intersection form of the star -/

/-- For a sum over the legs, the terms that pair the `i`-th leg with the other legs vanish. -/
private theorem sum_sum_ite_eq_and [Fintype ι] [DecidableEq ι] {R : Type*} [AddCommMonoid R]
    (L : ι → List ℕ) (i : ι) (Q : ∀ i', Fin (L i').length → Prop) [∀ i' j', Decidable (Q i' j')]
    (F : ∀ i', Fin (L i').length → R) :
    ∑ i', ∑ j' : Fin (L i').length, (if i = i' ∧ Q i' j' then F i' j' else 0) =
      ∑ j' : Fin (L i).length, if Q i j' then F i j' else 0 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ => ite_eq_right_iff.mpr fun h => absurd h.1.symm hi'
  · simp

/-- **The intersection form of the star**, for vectors with coefficients in any commutative ring:
the central term `-b x₀²`, twice the products `x₀ xᵢ₁` of the central coefficient with the first
coefficient of each leg, and the intersection forms of the legs. -/
theorem dotProduct_map_intCast_mulVec_seifertPlumbing [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] (b : ℤ) (L : ι → List ℕ) (x : Option (Σ i, Fin (L i).length) → R) :
    x ⬝ᵥ ((seifertPlumbing b L).intersectionMatrix.map (Int.cast : ℤ → R) *ᵥ x) =
      -(b : R) * x none ^ 2 +
        2 * x none * ∑ i, ∑ j : Fin (L i).length, (if (j : ℕ) = 0 then x (some ⟨i, j⟩) else 0) +
          ∑ i, (fun j => x (some ⟨i, j⟩)) ⬝ᵥ
            ((stringPlumbing (L i)).intersectionMatrix.map (Int.cast : ℤ → R) *ᵥ
              fun j => x (some ⟨i, j⟩)) := by
  simp only [PlumbingGraph.dotProduct_map_intCast_mulVec_self, Fintype.sum_option,
    Fintype.sum_sigma, seifertPlumbing_weight_none, seifertPlumbing_weight_some,
    SimpleGraph.irrefl, seifertPlumbing_adj_none_some, seifertPlumbing_adj_some_none,
    seifertPlumbing_adj_some_some, stringPlumbing_weight, stringPlumbing_adj, ite_false]
  simp only [sum_sum_ite_eq_and L _ (fun _ j' => _ + 1 = (j' : ℕ) ∨ (j' : ℕ) + 1 = _)
    (fun i' j' => x (some ⟨_, _⟩) * x (some ⟨i', j'⟩)), Finset.sum_add_distrib, Finset.mul_sum,
    zero_add]
  have hcross : ∀ i (j : Fin (L i).length),
      ((if (j : ℕ) = 0 then x none * x (some ⟨i, j⟩) else 0) +
        if (j : ℕ) = 0 then x (some ⟨i, j⟩) * x none else 0) =
        2 * x none * if (j : ℕ) = 0 then x (some ⟨i, j⟩) else 0 := by
    intro i j
    split_ifs <;> ring
  simp only [← hcross, Finset.sum_add_distrib]
  push_cast
  ring

/-! ### The definiteness criterion -/

/-- **The definiteness criterion for star-shaped plumbings.** If every digit of every leg is at
least `2`, the star-shaped plumbing with central framing `-b` and legs `L i` is negative definite
exactly when `-b + ∑ᵢ [[L i]]⁻¹ < 0`. -/
theorem isNegativeDefinite_seifertPlumbing_iff [Fintype ι] [DecidableEq ι] {b : ℤ}
    {L : ι → List ℕ} (hL : ∀ i, ∀ c ∈ L i, 2 ≤ c) :
    (seifertPlumbing b L).IsNegativeDefinite ↔ -(b : ℚ) + ∑ i, (hjEval (L i))⁻¹ < 0 := by
  rw [PlumbingGraph.isNegativeDefinite_iff_forall_dotProduct_map_intCast_mulVec_neg]
  constructor
  · -- On the central vector `1` extended by the solutions `vᵢ` of `A vᵢ = -e₁` on the legs, the
    -- form takes the value `-b + ∑ᵢ [[L i]]⁻¹`.
    intro h
    have hx := h (fun p => p.elim 1 fun q => hjSeq (L q.1) 1 (hjEval (L q.1))⁻¹ (q.2 + 1))
      fun hx => one_ne_zero (congrFun hx none)
    rw [dotProduct_map_intCast_mulVec_seifertPlumbing] at hx
    simp only [Option.elim_none, Option.elim_some, one_pow, mul_one, sum_ite_hjSeq_eq_inv_hjEval,
      dotProduct_stringPlumbing_mulVec_hjSeq (hL _), Finset.sum_neg_distrib] at hx
    linarith
  · -- Completing the square on every leg with `t = x₀` bounds the form by `e x₀²`.
    intro he x hx
    rw [dotProduct_map_intCast_mulVec_seifertPlumbing]
    have hle : ∑ i, (fun j => x (some ⟨i, j⟩)) ⬝ᵥ
        ((stringPlumbing (L i)).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
          fun j => x (some ⟨i, j⟩)) ≤
        ∑ i, (-2 * x none * (∑ j : Fin (L i).length,
          if (j : ℕ) = 0 then x (some ⟨i, j⟩) else 0) + x none ^ 2 * (hjEval (L i))⁻¹) :=
      Finset.sum_le_sum fun i _ => dotProduct_mulVec_stringPlumbing_le (hL i) _ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    by_cases h0 : x none = 0
    · -- With `x₀ = 0` some leg carries a nonzero vector, on which its form is negative.
      obtain ⟨_ | ⟨i, j⟩, hp⟩ := Function.ne_iff.mp hx
      · exact absurd h0 hp
      have hlt : ∑ i, (fun j => x (some ⟨i, j⟩)) ⬝ᵥ
          ((stringPlumbing (L i)).intersectionMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
            fun j => x (some ⟨i, j⟩)) < ∑ _i : ι, (0 : ℚ) :=
        Finset.sum_lt_sum (fun i _ =>
          (isNegativeDefinite_stringPlumbing (hL i)).dotProduct_map_intCast_mulVec_nonpos _)
          ⟨i, Finset.mem_univ i,
            PlumbingGraph.isNegativeDefinite_iff_forall_dotProduct_map_intCast_mulVec_neg.mp
              (isNegativeDefinite_stringPlumbing (hL i)) _ fun hz => hp (congrFun hz j)⟩
      simp only [h0, Finset.sum_const_zero] at hlt ⊢
      linarith
    · have hpos : 0 < x none ^ 2 := by positivity
      nlinarith

/-- **The definiteness criterion for Seifert-fibered plumbings.** For normalized Seifert
invariants `(b; (αᵢ, βᵢ))` with `βᵢ < αᵢ`, the plumbing with central framing `-b` and legs the
Hirzebruch–Jung expansions of `αᵢ / βᵢ` is negative definite exactly when the Euler number
`e = -b + ∑ᵢ βᵢ / αᵢ` is negative. -/
theorem isNegativeDefinite_seifertPlumbing_hjExpansion_iff [Fintype ι] [DecidableEq ι] {b : ℤ}
    {α β : ι → ℕ} (h : ∀ i, β i < α i) :
    (seifertPlumbing b fun i => hjExpansion (α i) (β i)).IsNegativeDefinite ↔
      -(b : ℚ) + ∑ i, (β i : ℚ) / α i < 0 := by
  rw [isNegativeDefinite_seifertPlumbing_iff fun i _ => two_le_of_mem_hjExpansion]
  simp only [hjEval_hjExpansion (h _), inv_div]

/-- **A star with no legs** is a single sphere of framing `-b`, negative definite exactly when
`-b < 0`. -/
theorem isNegativeDefinite_seifertPlumbing_of_isEmpty_iff [DecidableEq ι] [IsEmpty ι] {b : ℤ}
    (L : ι → List ℕ) : (seifertPlumbing b L).IsNegativeDefinite ↔ 0 < b := by
  have : Fintype ι := Fintype.ofIsEmpty
  rw [isNegativeDefinite_seifertPlumbing_iff isEmptyElim, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, neg_lt_zero, Int.cast_pos]

/-- **The Poincaré homology sphere.** The normalized Seifert invariants
`(2; (2, 1), (3, 2), (5, 4))` of `Σ(2, 3, 5)` have Euler number
`-2 + 1/2 + 2/3 + 4/5 = -1/30 < 0`, so their plumbing, with legs `[2]`, `[2, 2]` and
`[2, 2, 2, 2]`, is negative definite. -/
theorem isNegativeDefinite_seifertPlumbing_poincare :
    (seifertPlumbing 2 fun i : Fin 3 =>
      hjExpansion (![2, 3, 5] i) (![1, 2, 4] i)).IsNegativeDefinite := by
  rw [isNegativeDefinite_seifertPlumbing_hjExpansion_iff (by decide)]
  norm_num [Fin.sum_univ_three]

/-- With central framing `-1` instead of `-2`, the legs of the Poincaré homology sphere give Euler
number `-1 + 1/2 + 2/3 + 4/5 = 29/30 > 0`, and the plumbing is not negative definite. -/
theorem not_isNegativeDefinite_seifertPlumbing_poincare_one :
    ¬(seifertPlumbing 1 fun i : Fin 3 =>
      hjExpansion (![2, 3, 5] i) (![1, 2, 4] i)).IsNegativeDefinite := by
  rw [isNegativeDefinite_seifertPlumbing_hjExpansion_iff (by decide)]
  norm_num [Fin.sum_univ_three]

end TauCeti
