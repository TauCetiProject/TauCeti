/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Classification
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# The central character of a simple representation of `GLₙ`

The centre of `GLₙ` is the scalar subgroup `t ↦ t • 1`, the weight cocharacter
`weightCocharacter (fun _ ↦ 1)`. A vector of weight `x = (x₀, …, xₙ₋₁)` for
the diagonal torus is multiplied by `t ^ (x₀ + ⋯ + xₙ₋₁)` under the scalar matrix `t • 1`
(`weightSpace_diagonalTorus_le_cocharacterWeightSpace_weightCocharacter` with all weights `1`).
All weights of a simple representation `L` of `GLₙ` over a field have the total degree of its
highest weight `d`, since they lie below `d` in the dominance order. Hence the centre acts on `L`
through the single character `t ↦ t ^ |d|`, with `|d| = d₀ + ⋯ + dₙ₋₁`
(`cocharacterWeightSpace_weightCocharacter_one_sum_highestDominantWeight_eq_top`),
and through no other (`cocharacterWeightSpace_weightCocharacter_one_eq_top_iff`).

Every character `t ↦ t ^ m` of the centre is the central character of a simple representation of
`GLₙ` when `n ≥ 1` (`exists_cocharacterWeightSpace_simpleSubcomodule_eq_top`): take the highest
weight `(m, 0, …, 0)` if `m ≥ 0` and `(0, …, 0, m)` if `m < 0`
(`TauCeti.DominantWeight.exists_sum_eq`). Powers of the determinant alone do not suffice for
`n ≥ 2`: the central character of `detᵉ` is `t ↦ t ^ (n e)`.

These are the algebraic representations with prescribed central character used to detect
projective modules with a fixed central character in the `p`-adic Langlands programme
(Böckle–Iyengar–Paškūnas, Lemma 6.7).

## Main results

* `cocharacterWeightSpace_weightCocharacter_one_sum_highestDominantWeight_eq_top`:
  the centre acts on a simple representation through the total degree of its highest weight.
* `cocharacterWeightSpace_weightCocharacter_one_eq_top_iff`: this is the only
  character of the centre occurring in it.
* `cocharacterWeightSpace_weightCocharacter_one_simpleSubcomodule_eq_top`: the
  centre acts on `L(d)` through `t ↦ t ^ |d|`.
* `exists_cocharacterWeightSpace_simpleSubcomodule_eq_top`: for `n ≥ 1`,
  every character of the centre is the central character of some `L(d)`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§1.19, 2.4.
* G. Böckle, A. Iyengar and V. Paškūnas, *On local Galois deformation rings*, Forum Math. Pi 11
  (2023), e30, Lemma 6.7.
-/

public section

open TauCeti.DiagonalizableGroup

namespace TauCeti.GeneralLinear

universe u

section Field

variable {k : Type u} [Field k] {n : ℕ} (L : Type*) [AddCommGroup L] [Module k L]
  [Comodule k (coordinateHopfAlgebra k n) L]
  [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

variable (k n) in
/-- **The central character of a simple representation of `GLₙ`.** Over a field, the scalar
matrix `t • 1` acts on a simple representation `L` of `GLₙ` with highest weight
`d = (d₀, …, dₙ₋₁)` as multiplication by `t ^ (d₀ + ⋯ + dₙ₋₁)`. -/
theorem cocharacterWeightSpace_weightCocharacter_one_sum_highestDominantWeight_eq_top :
    (weightCocharacter (R := k) (N := n) fun _ ↦ 1).cocharacterWeightSpace L
      (∑ i, (highestDominantWeight k n L).val i) = ⊤ := by
  -- `L` is the sum of its weight spaces for the diagonal torus,
  let : DecidableEq (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) := Classical.decEq _
  rw [eq_top_iff, ← (isInternal_weightSpace L
    (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom).submodule_iSup_eq_top]
  refine iSup_le fun y ↦ ?_
  rcases eq_or_ne (weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom y)
    ⊥ with hy | hy
  · exact hy ▸ bot_le
  -- and each weight `y` of `L` has the total degree of the highest weight.
  have hsum := (dominates_def.mp (dominates_highestWeight hy)).1
  simp only [highestDominantWeight_val_apply]
  rw [hsum]
  simpa only [mul_one] using
    weightSpace_diagonalTorus_le_cocharacterWeightSpace_weightCocharacter L (fun _ ↦ 1) y

/-- The centre of `GLₙ` acts on a simple representation through no character other than the
total degree of its highest weight: the corresponding weight spaces are zero. -/
theorem cocharacterWeightSpace_weightCocharacter_one_eq_bot {m : ℤ}
    (hm : m ≠ ∑ i, (highestDominantWeight k n L).val i) :
    (weightCocharacter (R := k) (N := n) fun _ ↦ 1).cocharacterWeightSpace L m = ⊥ :=
  BialgHom.cocharacterWeightSpace_eq_bot_of_eq_top _
    (cocharacterWeightSpace_weightCocharacter_one_sum_highestDominantWeight_eq_top k n L) hm

/-- **The central character of a simple representation of `GLₙ` is unique.** Over a field, the
scalar matrices act on a simple representation of `GLₙ` with highest weight `d` through the
character `t ↦ t ^ m` exactly when `m = d₀ + ⋯ + dₙ₋₁`. -/
theorem cocharacterWeightSpace_weightCocharacter_one_eq_top_iff {m : ℤ} :
    (weightCocharacter (R := k) (N := n) fun _ ↦ 1).cocharacterWeightSpace L m = ⊤ ↔
      m = ∑ i, (highestDominantWeight k n L).val i := by
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k n) L
  exact BialgHom.cocharacterWeightSpace_eq_top_iff_of_eq_top _
    (cocharacterWeightSpace_weightCocharacter_one_sum_highestDominantWeight_eq_top k n L)

end Field

section SimpleSubcomodule

variable (k : Type u) [Field k] {n : ℕ}

/-- **The central character of `L(d)`.** Over a field, the scalar matrix `t • 1` acts on the
simple representation `L(d)` of `GLₙ` with highest weight `d` as multiplication by
`t ^ (d₀ + ⋯ + dₙ₋₁)`. -/
theorem cocharacterWeightSpace_weightCocharacter_one_simpleSubcomodule_eq_top
    (d : DominantWeight n) :
    (weightCocharacter (R := k) (N := n) fun _ ↦ 1).cocharacterWeightSpace (simpleSubcomodule k d)
      (∑ i, d.val i) = ⊤ := by
  simpa only [highestDominantWeight_simpleSubcomodule] using
    cocharacterWeightSpace_weightCocharacter_one_sum_highestDominantWeight_eq_top k n
      (simpleSubcomodule k d)

/-- **Every character of the centre of `GLₙ` is a central character.** Over a field and for
`n ≥ 1`, for every integer `m` some simple representation `L(d)` of `GLₙ` has central character
`t ↦ t ^ m`: the scalar matrix `t • 1` acts on it as multiplication by `t ^ m`. -/
theorem exists_cocharacterWeightSpace_simpleSubcomodule_eq_top [NeZero n] (m : ℤ) :
    ∃ d : DominantWeight n,
      (weightCocharacter (R := k) (N := n) fun _ ↦ 1).cocharacterWeightSpace
        (simpleSubcomodule k d) m = ⊤ := by
  obtain ⟨d, hd⟩ := DominantWeight.exists_sum_eq (n := n) m
  exact ⟨d, hd ▸ cocharacterWeightSpace_weightCocharacter_one_simpleSubcomodule_eq_top k d⟩

end SimpleSubcomodule

end TauCeti.GeneralLinear
