/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Analysis.Complex.LatticeFactor.AlternatingForm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Holomorphic factors of automorphy modulo coboundaries

Let `L` be a subgroup of a complex normed space `V`. This file defines the group of holomorphic
factors of automorphy of `L` with values in `ℂˣ`, and its subgroup of coboundaries
`u (z + l) * (u z)⁻¹`, for nowhere zero entire functions `u`. Two holomorphic factors have the same
class modulo coboundaries if and only if they differ by a holomorphic change of frame.

## Main declarations

* `TauCeti.AutomorphicBundles.AutomorphyFactor.holomorphicSubgroup`: the group of holomorphic
  factors of automorphy.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.holomorphicCoboundaries`: its subgroup of holomorphic
  coboundaries.

## Main results

* `TauCeti.AutomorphicBundles.AutomorphyFactor.mk_eq_mk_iff_exists_changeFrame`: when two
  holomorphic factors have the same class modulo coboundaries.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

variable (L) in
/-- The group of holomorphic factors of automorphy of `L` with values in `ℂˣ`. -/
def holomorphicSubgroup :
    Subgroup (AutomorphyFactor (Multiplicative L) V ℂˣ) where
  carrier := {J | ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ)}
  one_mem' _ := by simp
  mul_mem' hJ hJ' g := by
    simp only [mul_apply, Units.val_mul]
    exact (hJ g).mul (hJ' g)
  inv_mem' hJ g := by
    simp only [inv_apply, Units.val_inv_eq_inv_val]
    exact (hJ g).inv fun z ↦ Units.ne_zero _

/-- A factor of automorphy belongs to the holomorphic factors if and only if its values are entire
functions. -/
@[simp]
theorem mem_holomorphicSubgroup
    {J : AutomorphyFactor (Multiplicative L) V ℂˣ} :
    J ∈ holomorphicSubgroup L ↔ ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ) := Iff.rfl

variable (L) in
/-- The holomorphic coboundaries `u (z + l) (u z)⁻¹`, for nowhere zero entire functions `u`, among
the holomorphic factors of automorphy of `L`. -/
def holomorphicCoboundaries :
    Subgroup (holomorphicSubgroup L) where
  carrier := {J | ∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
    (J : AutomorphyFactor (Multiplicative L) V ℂˣ) = changeFrame 1 u}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro J J' ⟨u, hu, hJ⟩ ⟨u', hu', hJ'⟩
    refine ⟨u * u', by simp only [Pi.mul_apply, Units.val_mul]; exact hu.mul hu', ?_⟩
    ext g z
    simp only [Subgroup.coe_mul, hJ, hJ', mul_apply, changeFrame_apply, one_apply, Pi.mul_apply,
      Units.val_mul, Units.val_one, mul_inv]
    ring
  inv_mem' := by
    rintro J ⟨u, hu, hJ⟩
    refine ⟨u⁻¹, by
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
      exact hu.inv fun z ↦ (u z).ne_zero, ?_⟩
    ext g z
    simp [hJ, mul_comm]

/-- A holomorphic factor of automorphy is a coboundary if and only if it is a holomorphic change of
frame of the trivial factor. -/
@[simp]
theorem mem_holomorphicCoboundaries
    {J : holomorphicSubgroup L} :
    J ∈ holomorphicCoboundaries L ↔ ∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
      (J : AutomorphyFactor (Multiplicative L) V ℂˣ) = changeFrame 1 u := Iff.rfl

/-- Two holomorphic factors of automorphy have the same class modulo coboundaries if and only if
they differ by a holomorphic change of frame. -/
theorem mk_eq_mk_iff_exists_changeFrame
    {J J' : holomorphicSubgroup L} :
    (J : holomorphicSubgroup L ⧸ holomorphicCoboundaries L) = J' ↔
      ∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
        (J' : AutomorphyFactor (Multiplicative L) V ℂˣ) = changeFrame J u := by
  rw [QuotientGroup.eq]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have h : changeFrame (J : AutomorphyFactor (Multiplicative L) V ℂˣ) u =
      (J : AutomorphyFactor (Multiplicative L) V ℂˣ) * changeFrame 1 u := by
    ext g z
    simp only [changeFrame_apply, mul_apply, one_apply, Units.val_mul, Units.val_one]
    ring
  rw [h, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul]

end TauCeti.AutomorphicBundles.AutomorphyFactor
