/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Algebra.Algebra.Unipotent
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.Group.AddChar
import TauCeti.Analysis.Polynomial.Tail

/-!
# Conjugation on invariant subspaces

A unipotent flow acts on the matrix algebra by conjugation. This action
has polynomial matrix entries on each invariant subspace. The degree
bound is independent of the subspace and its basis. A vector in the subspace
is fixed if its orbit returns to a bounded set at arbitrarily large times.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemmas 3.1 and 3.3
  and Proposition 3.2, pp. 356–358.
-/

public section

open Filter Polynomial Matrix TauCeti.Polynomial

variable {ι κ σ : Type*}

namespace TauCeti.Polynomial

variable [Fintype ι] [DecidableEq ι] {G : Type*} [MulOne G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  {u : ℝ → G} (hc : Continuous (ρ ∘ u)) (hm : ∀ s t, u (s + t) = u s * u t)
  (hn : ∀ s, IsNilpotent ((ρ (u s) : Matrix ι ι ℝ) - 1))

include hc hm hn

/-- The adjoint orbit of any matrix has polynomial entries. -/
theorem isPolynomialPath_conjLinear_of_unipotent_flow (B : Matrix ι ι ℝ) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry (Units.conjLinear ℝ (ρ (u t)) B)) := by
  have hm' (s t : ℝ) : ρ (u (s + t)) = ρ (u s) * ρ (u t) := by rw [hm, map_mul]
  have h0 := map_zero_eq_one_of_map_add_eq_mul_of_isUnit
    (u := fun t ↦ ρ (u t)) hm' (Group.isUnit _)
  have hi (t : ℝ) : ρ (u (-t)) = (ρ (u t))⁻¹ :=
    (⟨fun t ↦ ρ (u t), h0, hm'⟩ : AddChar ℝ (Matrix.GeneralLinearGroup ι ℝ)).map_neg_eq_inv t
  have h := isPolynomialPath_uncurry_conj_of_unipotent_flow hc hm hn B
  simpa only [hi, Units.conjLinear_apply, Units.inv_eq_val_inv] using h

variable {W : Submodule ℝ (Matrix ι ι ℝ)}
  (hW : ∀ t, ∀ v ∈ W, Units.conjLinear ℝ (ρ (u t)) v ∈ W)
  (b : Module.Basis κ ℝ W)

/-- The adjoint orbit of a vector in an invariant subspace is polynomial
in each basis of that subspace. -/
theorem isPolynomialPath_conjLinear_restrict_of_unipotent_flow (v : W) :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t i ↦ b.repr ((Units.conjLinear ℝ (ρ (u t))).restrict (hW t) v) i) := by
  refine IsPolynomialPath.basis_repr (v := fun t ↦
    (Units.conjLinear ℝ (ρ (u t))).restrict (hW t) v)
    ((Matrix.ofLinearEquiv ℝ).symm.trans (LinearEquiv.curry ℝ ℝ ι ι).symm)
    ?_ b
  have hcoord (M : Matrix ι ι ℝ) :
      ((Matrix.ofLinearEquiv ℝ).symm.trans (LinearEquiv.curry ℝ ℝ ι ι).symm) M =
        Function.uncurry M := rfl
  simpa only [LinearMap.coe_restrict_apply, hcoord] using
    isPolynomialPath_conjLinear_of_unipotent_flow hc hm hn v.val

/-- The matrices of the restricted adjoint representation satisfy the same
degree bound as the unrestricted adjoint action. -/
theorem isPolynomialPath_toMatrix_conjLinear_restrict_of_unipotent_flow
    [Fintype κ] [DecidableEq κ] :
    IsPolynomialPath (2 * (Fintype.card ι - 1))
      (fun t ↦ Function.uncurry
        (LinearMap.toMatrix b b ((Units.conjLinear ℝ (ρ (u t))).restrict (hW t)))) := by
  refine ⟨fun ⟨i, j⟩ ↦ ?_⟩
  obtain ⟨p, hp, he⟩ :=
    (isPolynomialPath_conjLinear_restrict_of_unipotent_flow hc hm hn hW b (b j)).exists_polynomial i
  exact ⟨p, hp, fun t ↦ (he t).trans (LinearMap.toMatrix_apply b b _ i j).symm⟩

/-- Bounded returns in subspace coordinates force the adjoint orbit
to be a fixed point. -/
theorem conjLinear_restrict_eq_self_of_unipotent_flow_of_frequently_bounded
    [Fintype κ] {v : W} {R : ℝ}
    (hb : ∃ᶠ t in atTop,
      ‖fun i ↦ b.repr ((Units.conjLinear ℝ (ρ (u t))).restrict (hW t) v) i‖ ≤ R) (s : ℝ) :
    (Units.conjLinear ℝ (ρ (u s))).restrict (hW s) v = v := by
  have hp := isPolynomialPath_conjLinear_restrict_of_unipotent_flow hc hm hn hW b v
  have he := hp.eq_of_frequently_bounded hb s 0
  have h : (Units.conjLinear ℝ (ρ (u s))).restrict (hW s) v =
      (Units.conjLinear ℝ (ρ (u 0))).restrict (hW 0) v :=
    b.repr.injective (Finsupp.ext fun i ↦ congrFun he i)
  rw [h]
  apply Subtype.ext
  have hm' (s t : ℝ) : ρ (u (s + t)) = ρ (u s) * ρ (u t) := by rw [hm, map_mul]
  have h0 := map_zero_eq_one_of_map_add_eq_mul_of_isUnit
    (u := fun t ↦ ρ (u t)) hm' (Group.isUnit _)
  rw [LinearMap.coe_restrict_apply, h0, map_one, one_apply_eq_self]

end TauCeti.Polynomial
