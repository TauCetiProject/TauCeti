/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.LinearAlgebra.QuadraticForm.Binary
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# Round one- and two-fold Pfister forms

This file proves that the one- and two-fold Pfister forms are round: their represented units
are exactly their unit similarity factors. These roundness results hold over any commutative
ring, and the parameters of the forms need not be units. The file then specializes them to the
sum of four squares `⟨1, 1, 1, 1⟩`, and deduces that `4 • ⟨c⟩ = 4 • ⟨1⟩` in
`TauCeti.RegularFormClass` over a field when `c` is a sum of four squares, in particular when
`c` is the image of a natural number.

## Main results

* `TauCeti.oneFoldPfister_smul_equivalent_iff` characterizes similarity factors for
  one-fold Pfister forms.
* `TauCeti.twoFoldPfister_smul_equivalent_iff` characterizes similarity factors for
  two-fold Pfister forms.
* `TauCeti.sumFourSquares_smul_equivalent_iff`: the sum of four squares `⟨1, 1, 1, 1⟩`, the
  two-fold Pfister form `⟨⟨-1, -1⟩⟩`, has as similarity factors exactly the units that are sums
  of four squares.
* `TauCeti.RegularFormClass.four_nsmul_mk_eq_of_mem_unitValueSet`: over a field, a sum of four
  squares `c` satisfies `4 • ⟨c⟩ = 4 • ⟨1⟩` in `TauCeti.RegularFormClass`.
* `TauCeti.RegularFormClass.four_nsmul_mk_eq_of_eq_natCast`: over a field, the image `m` of a
  natural number satisfies `4 • ⟨m⟩ = 4 • ⟨1⟩`, by Lagrange's four-square theorem.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter X, §1.
-/

public section

open QuadraticMap
open scoped Quaternion

namespace TauCeti

universe u

variable {R : Type u} [CommRing R]

/-- A unit is a similarity factor of the one-fold Pfister form `⟨1, -a⟩` exactly when
the form represents it. -/
@[simp]
theorem oneFoldPfister_smul_equivalent_iff (a : R) (c : Rˣ) :
    ((c : R) • weightedSumSquares R ![1, -a]).Equivalent
      (weightedSumSquares R ![1, -a]) ↔
        c ∈ unitValueSet (weightedSumSquares R ![1, -a]) := by
  have hscale :
      (c : R) • weightedSumSquares R ![1, -a] =
        weightedSumSquares R ![(c : R), (1 : R) * -a * c] := by
    ext x
    simp [weightedSumSquares_apply, Fin.sum_univ_two]
    ring
  rw [hscale]
  exact ⟨fun h => (mem_unitValueSet_binary_iff_equivalent (1 : R) (-a) c).mpr h.symm,
    fun h => ((mem_unitValueSet_binary_iff_equivalent (1 : R) (-a) c).mp h).symm⟩

/-- A unit is a similarity factor of the two-fold Pfister form `⟨1, -a, -b, ab⟩` exactly
when the form represents it. -/
@[simp]
theorem twoFoldPfister_smul_equivalent_iff (a b : R) (c : Rˣ) :
    ((c : R) • weightedSumSquares R ![1, -a, -b, a * b]).Equivalent
      (weightedSumSquares R ![1, -a, -b, a * b]) ↔
        c ∈ unitValueSet (weightedSumSquares R ![1, -a, -b, a * b]) := by
  constructor
  · intro h
    rw [← h.unitValueSet_eq, mem_unitValueSet, represents_iff]
    exact ⟨![1, 0, 0, 0], by simp [weightedSumSquares_apply, Fin.sum_univ_four]⟩
  intro hc
  let e := QuaternionAlgebra.normFormIsometryEquivWeightedSumSquares a b
  have hc' : Represents (QuaternionAlgebra.normForm a 0 b) (c : R) :=
    (e.represents_iff (c : R)).mpr (mem_unitValueSet.mp hc)
  rw [represents_iff, Set.mem_range] at hc'
  obtain ⟨q, hq⟩ := hc'
  have hqUnit : IsUnit q :=
    (QuaternionAlgebra.isUnit_iff_normForm_isUnit a 0 b q).mpr (by
      rw [hq]
      exact c.isUnit)
  let u : ℍ[R,a,b]ˣ := hqUnit.unit
  have hu : QuaternionAlgebra.normForm a 0 b (u : ℍ[R,a,b]) = c := by
    rw [hqUnit.unit_spec]
    exact hq
  refine ⟨{
    toLinearEquiv :=
      (e.symm.toLinearEquiv.trans (Units.mulLeftLinearEquiv R ℍ[R,a,b] u)).trans e.toLinearEquiv
    map_app' := ?_
  }⟩
  intro x
  -- Expose the three maps in the composite linear equivalence to apply their quadratic-form laws.
  change weightedSumSquares R ![1, -a, -b, a * b]
      (e ((u : ℍ[R,a,b]) * e.symm x)) =
    (c : R) * weightedSumSquares R ![1, -a, -b, a * b] x
  rw [e.map_app, QuaternionAlgebra.normForm_mul, hu, e.symm.map_app]

/-- A unit is a similarity factor of the sum of four squares `⟨1, 1, 1, 1⟩` exactly when it is a
sum of four squares. This is `TauCeti.twoFoldPfister_smul_equivalent_iff` for `a = b = -1`. -/
@[simp]
theorem sumFourSquares_smul_equivalent_iff (c : Rˣ) :
    ((c : R) • weightedSumSquares R fun _ : Fin 4 ↦ (1 : R)).Equivalent
      (weightedSumSquares R fun _ : Fin 4 ↦ (1 : R)) ↔
        c ∈ unitValueSet (weightedSumSquares R fun _ : Fin 4 ↦ (1 : R)) := by
  have hone : (![1, -(-1), -(-1), (-1) * (-1)] : Fin 4 → R) = fun _ ↦ 1 := by
    funext i
    fin_cases i <;> simp
  simpa only [hone] using twoFoldPfister_smul_equivalent_iff (-1 : R) (-1) c

/-- Over a field, if the unit `c` is a sum of four squares, then `⟨c, c, c, c⟩ ≅ ⟨1, 1, 1, 1⟩`,
that is, `4 • ⟨c⟩ = 4 • ⟨1⟩` in `TauCeti.RegularFormClass`. -/
theorem RegularFormClass.four_nsmul_mk_eq_of_mem_unitValueSet {K : Type*} [Field K] {c : Kˣ}
    (hc : c ∈ unitValueSet (weightedSumSquares K fun _ : Fin 4 ↦ (1 : K))) :
    4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ =
      4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ 1⟩ := by
  rw [← RegularFormClass.mk_const, ← RegularFormClass.mk_const, RegularFormClass.mk_eq_mk_iff,
    presentedForm_eq_weightedSumSquares_coe, presentedForm_eq_weightedSumSquares_coe]
  have hround := (sumFourSquares_smul_equivalent_iff c).2 hc
  rw [smul_weightedSumSquares] at hround
  convert hround using 2
  funext i
  simp

/-- Over a field, if the unit `m` is the image of a natural number `n`, then
`⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`, that is, `4 • ⟨m⟩ = 4 • ⟨1⟩` in `TauCeti.RegularFormClass`: by
Lagrange's four-square theorem `n` is a sum of four squares. -/
theorem RegularFormClass.four_nsmul_mk_eq_of_eq_natCast {K : Type*} [Field K] {m : Kˣ} {n : ℕ}
    (hm : (m : K) = n) :
    4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ m⟩ =
      4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ 1⟩ := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  refine four_nsmul_mk_eq_of_mem_unitValueSet ?_
  rw [mem_unitValueSet, QuadraticMap.represents_iff]
  refine ⟨![(a : K), b, c, d], ?_⟩
  simp only [weightedSumSquares_apply, Fin.sum_univ_four, smul_eq_mul, hm, ← habcd]
  push_cast
  simp [pow_two]

end TauCeti
