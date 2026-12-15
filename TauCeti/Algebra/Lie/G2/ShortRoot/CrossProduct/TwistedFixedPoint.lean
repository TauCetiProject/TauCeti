/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.G2.ShortRoot.CrossProduct.UpperTriangular
public import TauCeti.Algebra.Lie.G2.ShortRoot.SpecialIsogeny

/-!
# The first column of a fixed point of the twisted special isogeny of type G₂

Let `φ` be an injective endomorphism of an integral domain in which `2` is nonzero, and let `g` be
a `7 × 7` matrix preserving the type-`G₂` cross product that is fixed by the special isogeny
`Matrix.g2SpecialIsogeny` twisted by `φ`: applying `φ` entrywise and then the matrix of signed
minors returns `g`. This file determines the first column `g e₀` of such a matrix in the two
cases needed for a Bruhat decomposition:

* if the last entry of `g e₀` vanishes, then `g e₀` is a multiple of `e₀`, and `g` is upper
  triangular when it is invertible;
* if the entries of `g e₀` at the indices `3`, `4` and `5` vanish and its last entry does not,
  then `g e₀` is a multiple of `e₆`.

For the Ree groups `²G₂(3^(2m+1))` the endomorphism `φ` is the `3^m`-power map of an algebraic
closure of the field with three elements, and the twisted special isogeny is the Steinberg
endomorphism. The lines spanned by the first columns of its fixed points are the points of the
Ree unital: the first statement says that the only such point in the hyperplane orthogonal to
`e₀` is the line of `e₀`, and the second that the line of `e₆` is the only one with the given
vanishing coordinates.

## Why only two columns are needed

The first two basis vectors have cross product zero, so the first two columns `v = g e₀` and
`w = g e₁` satisfy `v × w = 0`: seven linear relations between the `2 × 2` minors
`p_{ab} = v_a w_b - v_b w_a`. The first column of the fixed-point equation reads

```text
v = φ (p₀₁, p₀₂, p₁₄, p₁₅ - p₀₆, p₂₅, p₄₆, p₅₆),
```

so an entry of `v` vanishes exactly when the corresponding combination of minors does. Both
statements follow from these fourteen relations by elimination.

## Main results

* `TauCeti.G2ShortRoot.isUpperTriangular_of_g2SpecialIsogeny_map_eq`: an invertible fixed point
  whose entry at `(6, 0)` vanishes is upper triangular.
* `TauCeti.G2ShortRoot.apply_zero_eq_zero_of_g2SpecialIsogeny_map_eq_of_apply_six_zero_ne_zero`:
  the first column of a fixed point whose entries at `(3, 0)`, `(4, 0)` and `(5, 0)` vanish and
  whose entry at `(6, 0)` does not is a multiple of `e₆`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), §§12.4 and 13.6.
* R. Ree, *A family of simple groups associated with the simple Lie algebra of type (G₂)*,
  Amer. J. Math. **83** (1961), 432--462.
* J. Tits, *Les groupes simples de Suzuki et de Ree*, Séminaire Bourbaki **210** (1960), for the
  fixed points of the twisted isogeny as the stabilizer of a set of points.
-/

public section

open Matrix

namespace TauCeti.G2ShortRoot

variable {R : Type*} [CommRing R]

/-- The cross product of the first two columns of a matrix preserving the cross product vanishes.
These are its seven coordinates, as relations between the `2 × 2` minors of the two columns. -/
private theorem cross_columns_zero_one (h2 : IsRegular (2 : R)) {g : Matrix (Fin 7) (Fin 7) R}
    (h : PreservesG2Cross g) :
    g 0 0 * g 3 1 - g 3 0 * g 0 1 = g 1 0 * g 2 1 - g 2 0 * g 1 1 ∧
    g 0 0 * g 4 1 - g 4 0 * g 0 1 = g 1 0 * g 3 1 - g 3 0 * g 1 1 ∧
    g 0 0 * g 5 1 - g 5 0 * g 0 1 = g 2 0 * g 3 1 - g 3 0 * g 2 1 ∧
    g 0 0 * g 6 1 - g 6 0 * g 0 1 + (g 1 0 * g 5 1 - g 5 0 * g 1 1) =
      g 2 0 * g 4 1 - g 4 0 * g 2 1 ∧
    g 1 0 * g 6 1 - g 6 0 * g 1 1 = g 3 0 * g 4 1 - g 4 0 * g 3 1 ∧
    g 2 0 * g 6 1 - g 6 0 * g 2 1 = g 3 0 * g 5 1 - g 5 0 * g 3 1 ∧
    g 3 0 * g 6 1 - g 6 0 * g 3 1 = g 4 0 * g 5 1 - g 5 0 * g 4 1 := by
  have he (i : Fin 7) := congrFun (congrFun ((preservesG2Cross_def g).mp h 0) i) 1
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  have he3 := he 3
  have he4 := he 4
  have he5 := he 5
  have he6 := he 6
  simp [Matrix.mul_apply, Fin.sum_univ_seven, crossOperator_def] at he0 he1 he2 he3 he4 he5 he6
  refine ⟨h2.left ?_, h2.left ?_, h2.left ?_, ?_, h2.left ?_, h2.left ?_, h2.left ?_⟩
  · linear_combination he0
  · linear_combination he1
  · linear_combination he2
  · linear_combination he3
  · linear_combination he4
  · linear_combination he5
  · linear_combination he6

/-- The first column of the fixed-point equation of the twisted special isogeny: each entry of
the first column vanishes exactly when a combination of `2 × 2` minors of the first two columns
does. -/
private theorem apply_zero_eq_zero_iff {φ : R →+* R} (hφ : Function.Injective φ)
    {g : Matrix (Fin 7) (Fin 7) R} (hS : g2SpecialIsogeny (g.map φ) = g) :
    (g 1 0 = 0 ↔ g 0 0 * g 2 1 - g 0 1 * g 2 0 = 0) ∧
    (g 2 0 = 0 ↔ g 1 0 * g 4 1 - g 1 1 * g 4 0 = 0) ∧
    (g 3 0 = 0 ↔ g 1 0 * g 5 1 - g 1 1 * g 5 0 - (g 0 0 * g 6 1 - g 0 1 * g 6 0) = 0) ∧
    (g 4 0 = 0 ↔ g 2 0 * g 5 1 - g 2 1 * g 5 0 = 0) ∧
    (g 5 0 = 0 ↔ g 4 0 * g 6 1 - g 4 1 * g 6 0 = 0) ∧
    (g 6 0 = 0 ↔ g 5 0 * g 6 1 - g 5 1 * g 6 0 = 0) := by
  have he (i : Fin 7) := congrFun (congrFun hS i) 0
  have z {a b : R} (h : φ b = a) : a = 0 ↔ b = 0 := by rw [← h, map_eq_zero_iff φ hφ]
  refine ⟨z ?_, z ?_, z ?_, z ?_, z ?_, z ?_⟩
  · simpa [pairMinor_eq] using he 1
  · simpa [pairMinor_eq] using he 2
  · simpa [pairMinor_eq] using he 3
  · simpa [pairMinor_eq] using he 4
  · simpa [pairMinor_eq] using he 5
  · simpa [pairMinor_eq] using he 6

variable [IsDomain R]

/-- The first column of a fixed point of the twisted special isogeny whose last entry vanishes is
a multiple of `e₀`. -/
private theorem apply_zero_eq_zero_of_apply_six_zero_eq_zero (h2 : (2 : R) ≠ 0) {φ : R →+* R}
    (hφ : Function.Injective φ) {g : Matrix (Fin 7) (Fin 7) R} (hX : PreservesG2Cross g)
    (hS : g2SpecialIsogeny (g.map φ) = g) (h6 : g 6 0 = 0) {i : Fin 7} (hi : i ≠ 0) :
    g i 0 = 0 := by
  obtain ⟨x0, x1, -, x3, x4, x5, x6⟩ := cross_columns_zero_one (IsRegular.of_ne_zero h2) hX
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := apply_zero_eq_zero_iff hφ hS
  suffices H : g 1 0 = 0 ∧ g 2 0 = 0 ∧ g 3 0 = 0 ∧ g 4 0 = 0 ∧ g 5 0 = 0 by
    obtain ⟨h1, h2, h3, h4, h5⟩ := H
    fin_cases i <;> first | exact absurd rfl hi | assumption
  have h56 : g 5 0 = 0 ∨ g 6 1 = 0 := by simpa [h6] using e6.mp h6
  by_cases hw6 : g 6 1 = 0
  · -- The second column also has last entry zero.
    have h5 : g 5 0 = 0 := e5.mpr (by rw [h6, hw6]; ring)
    have h35 : g 3 0 = 0 ∨ g 5 1 = 0 := by simpa [h6, hw6, h5] using x5.symm
    have h45 : g 4 0 = 0 ∨ g 5 1 = 0 := by simpa [h6, hw6, h5] using x6.symm
    by_cases hw5 : g 5 1 = 0
    · have h3 : g 3 0 = 0 := e3.mpr (by rw [h5, h6, hw5, hw6]; ring)
      have h4 : g 4 0 = 0 := e4.mpr (by rw [h5, hw5]; ring)
      have h24 : g 2 0 = 0 ∨ g 4 1 = 0 := by simpa [h6, hw6, h5, hw5, h4] using x3.symm
      have h2' : g 2 0 = 0 := h24.elim id fun h ↦ e2.mpr (by rw [h, h4]; ring)
      have h14 : g 1 0 = 0 ∨ g 4 1 = 0 := by simpa [h4] using e2.mp h2'
      refine ⟨?_, h2', h3, h4, h5⟩
      by_contra h1
      have hw4 : g 4 1 = 0 := h14.resolve_left h1
      have hw3 : g 3 1 = 0 := by
        have : g 1 0 = 0 ∨ g 3 1 = 0 := by simpa [h4, h3, hw4] using x1.symm
        exact this.resolve_left h1
      have hw2 : g 2 1 = 0 := by
        have : g 1 0 = 0 ∨ g 2 1 = 0 := by simpa [h3, h2', hw3] using x0.symm
        exact this.resolve_left h1
      exact h1 (e1.mpr (by rw [hw2, h2']; ring))
    · have h3 : g 3 0 = 0 := h35.resolve_right hw5
      have h4 : g 4 0 = 0 := h45.resolve_right hw5
      have h15 : g 1 0 = 0 ∨ g 5 1 = 0 := by simpa [h5, h6, hw6] using e3.mp h3
      have h25 : g 2 0 = 0 ∨ g 5 1 = 0 := by simpa [h5] using e4.mp h4
      exact ⟨h15.resolve_right hw5, h25.resolve_right hw5, h3, h4, h5⟩
  · -- The second column has nonzero last entry.
    have h5 : g 5 0 = 0 := h56.resolve_right hw6
    have h46 : g 4 0 = 0 ∨ g 6 1 = 0 := by simpa [h6] using e5.mp h5
    have h4 : g 4 0 = 0 := h46.resolve_right hw6
    have h36 : g 3 0 = 0 ∨ g 6 1 = 0 := by simpa [h6, h4, h5] using x6
    have h3 : g 3 0 = 0 := h36.resolve_right hw6
    have h26 : g 2 0 = 0 ∨ g 6 1 = 0 := by simpa [h6, h3, h5] using x5
    have h16 : g 1 0 = 0 ∨ g 6 1 = 0 := by simpa [h6, h3, h4] using x4
    exact ⟨h16.resolve_right hw6, h26.resolve_right hw6, h3, h4, h5⟩

/-- **A fixed point of the twisted special isogeny whose entry at `(6, 0)` vanishes is upper
triangular.** Let `g` be an invertible matrix preserving the type-`G₂` cross product and fixed by
the special isogeny twisted by an injective endomorphism `φ`. If the last entry of the first
column of `g` vanishes, then `g` is upper triangular. -/
theorem isUpperTriangular_of_g2SpecialIsogeny_map_eq (h2 : (2 : R) ≠ 0) {φ : R →+* R}
    (hφ : Function.Injective φ) {g : Matrix (Fin 7) (Fin 7) R} (hX : PreservesG2Cross g)
    (hS : g2SpecialIsogeny (g.map φ) = g) (hdet : g.det ≠ 0) (h6 : g 6 0 = 0) :
    g.IsUpperTriangular := by
  have h0 : ∀ i, i ≠ 0 → g i 0 = 0 := fun i hi ↦
    apply_zero_eq_zero_of_apply_six_zero_eq_zero h2 hφ hX hS h6 hi
  -- The first column of an invertible matrix is nonzero.
  have h00 : g 0 0 ≠ 0 := fun h ↦ hdet (det_eq_zero_of_column_eq_zero 0 fun i ↦ by
    by_cases hi : i = 0
    · rw [hi, h]
    · exact h0 i hi)
  -- The second column lies in the span of `e₀` and `e₁`, by the fixed-point equation at `(1, 0)`.
  obtain ⟨e1, -⟩ := apply_zero_eq_zero_iff hφ hS
  have h21 : g 0 0 = 0 ∨ g 2 1 = 0 := by simpa [h0 2 (by decide)] using e1.mp (h0 1 (by decide))
  exact hX.isUpperTriangular_of_apply_zero_eq_zero (IsRegular.of_ne_zero h2)
    (IsRegular.of_ne_zero h00) h0 (h21.resolve_left h00)

/-- **The first column of a fixed point of the twisted special isogeny in the big cell.** Let
`g` preserve the type-`G₂` cross product and be fixed by the special isogeny twisted by an
injective endomorphism `φ`. If the entries of the first column of `g` at the indices `3`, `4` and
`5` vanish and its last entry does not, then all its other entries vanish. -/
theorem apply_zero_eq_zero_of_g2SpecialIsogeny_map_eq_of_apply_six_zero_ne_zero (h2 : (2 : R) ≠ 0)
    {φ : R →+* R} (hφ : Function.Injective φ) {g : Matrix (Fin 7) (Fin 7) R}
    (hX : PreservesG2Cross g)
    (hS : g2SpecialIsogeny (g.map φ) = g) (h3 : g 3 0 = 0) (h4 : g 4 0 = 0) (h5 : g 5 0 = 0)
    (h6 : g 6 0 ≠ 0) {i : Fin 7} (hi : i ≠ 6) : g i 0 = 0 := by
  obtain ⟨-, -, x2, x3, -, -, -⟩ := cross_columns_zero_one (IsRegular.of_ne_zero h2) hX
  obtain ⟨-, -, e3, e4, -, e6⟩ := apply_zero_eq_zero_iff hφ hS
  -- The entry of the second column at the index `5` is nonzero.
  have hw5 : g 5 1 ≠ 0 := fun h ↦ h6 (e6.mpr (by rw [h5, h]; ring))
  have h25 : g 2 0 = 0 ∨ g 5 1 = 0 := by simpa [h5] using e4.mp h4
  have h2' : g 2 0 = 0 := h25.resolve_right hw5
  have h05 : g 0 0 = 0 ∨ g 5 1 = 0 := by simpa [h5, h2', h3] using x2
  have h0 : g 0 0 = 0 := h05.resolve_right hw5
  have h15 : 2 * (g 1 0 * g 5 1) = 0 := by
    linear_combination e3.mp h3 + x3 + 2 * g 1 1 * h5 + g 4 1 * h2' - g 2 1 * h4
  have h1 : g 1 0 = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp h15).resolve_left h2)).resolve_right hw5)
  fin_cases i <;> first | exact absurd rfl hi | assumption

end TauCeti.G2ShortRoot
