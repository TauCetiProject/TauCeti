/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Real.Basic

/-!
# A split factor or compact powers modulo a subgroup

Suppose a subgroup `U` contains the unipotent elements of the identity
component of an algebraic group `H`. For each `g` in `H`, either its
integer powers stay in a compact set modulo `U`, or its hyperbolic
factor belongs to that component and lies outside `U`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §8, Proposition 8.2,
  and §10, Lemmas 10.1 and 10.2, for the split element in the classification argument.
-/

public section

open Matrix Module Set MvPolynomial Multiplicative

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : GeneralLinearGroup ι ℝ}
  {H U : Subgroup (GeneralLinearGroup ι ℝ)}

/-- If the last two factors lie in `U`, right multiplication by elements
of `U` puts all integral powers in one compact set. -/
theorem RealJordanDecomposition.exists_isCompact_modulo (d : RealJordanDecomposition g)
    (hh : d.hyperbolic (ofAdd 1) ∈ U) (hu : d.unipotent (ofAdd 1) ∈ U) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℤ, ∃ u ∈ U, g ^ n * u ∈ K := by
  obtain ⟨K, hk, he⟩ := d.exists_isCompact_forall_zpow_mem
  refine ⟨K, hk, fun n ↦ ⟨_, U.inv_mem (U.zpow_mem (U.mul_mem hh hu) n), ?_⟩⟩
  rw (occs := .pos [1]) [d.eq_mul]
  rw [((d.commute_elliptic_hyperbolic 1).mul_right (d.commute_elliptic_unipotent 1)).mul_zpow,
    mul_inv_cancel_right]
  exact he n

/-- Either the integer powers of `g` stay in a compact set modulo `U`, or the identity
component of `H` contains an element `x` outside `U` with a real eigenbasis and positive
eigenvalues. In the second case `x` commutes with `g` and belongs to every algebraic
subgroup containing `g`. -/
theorem exists_isCompact_modulo_or_exists_hyperbolic
    (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)))
    (hg : g ∈ H) (hU : ∀ x : H, x ∈ Subgroup.connectedComponentOfOne H →
      IsNilpotent (x.val.val - 1) → x.val ∈ U) :
    (∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℤ, ∃ u ∈ U, g ^ n * u ∈ K) ∨
    ∃ x : H, x ∈ Subgroup.connectedComponentOfOne H ∧ x.val ∉ U ∧ Commute g x.val ∧
      (∀ L : Subgroup (GeneralLinearGroup ι ℝ),
        IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) (L : Set (GeneralLinearGroup ι ℝ)) →
        g ∈ L → x.val ∈ L) ∧
      ∃ (b : Basis ι ℝ (ι → ℝ)) (r : ι → ℝ), (∀ i, 0 < r i) ∧
        ∀ i, x.val.val *ᵥ b i = r i • b i := by
  let d := g.realJordanDecomposition
  have hu := hU _ (d.unipotent_mem_connectedComponentOfOne hH hg 1)
    (d.isNilpotent_unipotent_sub_one 1)
  by_cases hh : d.hyperbolic (ofAdd 1) ∈ U
  · exact Or.inl (d.exists_isCompact_modulo hh hu)
  · obtain ⟨b, r, hr, hb⟩ := d.exists_basis
    refine Or.inr ⟨_, d.hyperbolic_mem_connectedComponentOfOne hH hg 1, hh, d.commute_hyperbolic 1,
      fun _ hL hg' ↦ d.hyperbolic_mem hL hg' 1, b, r, hr,
      fun i ↦ ?_⟩
    simpa using hb 1 i

end TauCeti
