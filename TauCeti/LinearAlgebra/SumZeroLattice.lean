/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# The lattice of integer vectors with coordinate sum zero

For a finite type `V`, `TauCeti.sumZeroLattice V` is the lattice `{z ∈ ℤ^V | ∑ x, z x = 0}`, the
kernel of the coordinate-sum map. It is the integer case of the single-parity-check code
`TauCeti.singleParityCheckCode ℤ V`. For every `q : V`, restriction to the coordinates other than
`q` is a linear equivalence of `sumZeroLattice V` onto `ℤ^{V ∖ {q}}`: the deleted coordinate is
minus the sum of the others.

## Main definitions

* `TauCeti.sumZeroLattice`: the integer vectors with coordinate sum `0`.
* `TauCeti.sumZeroLatticeEquiv`: restriction to the coordinates other than `q`, as a linear
  equivalence onto `{x // x ≠ q} → ℤ`.

## Main statements

* `TauCeti.mem_sumZeroLattice`: membership means coordinate sum `0`.
* `TauCeti.map_funCongrLeft_sumZeroLattice`: a relabelling of the coordinates preserves the
  lattice.
* `TauCeti.sumZeroLattice_eq_singleParityCheckCode`: the lattice is the single-parity-check code
  over `ℤ`.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001: §14.13, p. 329, where the lattice is the domain of the critical group of a graph.
-/

public section

open Finset

namespace TauCeti

variable (V : Type*) [Fintype V]

/-- The integer vectors with coordinate sum `0`. -/
def sumZeroLattice : Submodule ℤ (V → ℤ) :=
  LinearMap.ker (∑ x, LinearMap.proj (R := ℤ) (φ := fun _ : V ↦ ℤ) x)

variable {V}

/-- Membership in `sumZeroLattice V` means coordinate sum `0`. -/
@[simp]
theorem mem_sumZeroLattice {z : V → ℤ} : z ∈ sumZeroLattice V ↔ ∑ x, z x = 0 := by
  simp [sumZeroLattice, LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]

/-- The lattice of integer vectors with coordinate sum `0` is the single-parity-check code over
`ℤ`. -/
theorem sumZeroLattice_eq_singleParityCheckCode :
    sumZeroLattice V = singleParityCheckCode ℤ V := by
  ext z
  rw [mem_sumZeroLattice, mem_singleParityCheckCode]

/-- Relabelling the coordinates along a bijection `e : V ≃ W` carries `sumZeroLattice V` onto
`sumZeroLattice W`. -/
theorem map_funCongrLeft_sumZeroLattice {W : Type*} [Fintype W] (e : V ≃ W) :
    (sumZeroLattice V).map (LinearEquiv.funCongrLeft ℤ ℤ e.symm : (V → ℤ) →ₗ[ℤ] W → ℤ) =
      sumZeroLattice W := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext z
  simp [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, Equiv.sum_comp]

variable [DecidableEq V]

/-- Restriction to the coordinates other than `q` is a linear equivalence of the lattice of
integer vectors with coordinate sum `0` onto `ℤ^{V ∖ {q}}`. The inverse puts minus the sum of the
coordinates at `q`. -/
def sumZeroLatticeEquiv (q : V) : sumZeroLattice V ≃ₗ[ℤ] ({x // x ≠ q} → ℤ) where
  toFun z x := (z : V → ℤ) x
  map_add' z w := by
    ext x
    simp
  map_smul' c z := by
    ext x
    simp
  invFun y := ⟨fun x ↦ if h : x = q then -∑ x', y x' else y ⟨x, h⟩, by
    rw [mem_sumZeroLattice, Fintype.sum_eq_add_sum_subtype_ne _ q]
    simp [fun x : {x // x ≠ q} ↦ x.property]⟩
  left_inv z := by
    have hz := mem_sumZeroLattice.1 z.property
    rw [Fintype.sum_eq_add_sum_subtype_ne _ q] at hz
    ext x
    by_cases h : x = q
    · subst h
      simp [eq_neg_of_add_eq_zero_left hz]
    · simp [h]
  right_inv y := by
    ext x
    simp [x.property]

/-- `sumZeroLatticeEquiv q` restricts a vector to the coordinates other than `q`. -/
@[simp]
theorem sumZeroLatticeEquiv_apply (q : V) (z : sumZeroLattice V) (x : {x // x ≠ q}) :
    sumZeroLatticeEquiv q z x = (z : V → ℤ) x := by
  simp [sumZeroLatticeEquiv]

end TauCeti
