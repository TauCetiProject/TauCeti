/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.Decomposition

/-!
# A split factor or compact powers modulo a subgroup

Suppose a subgroup `U` contains the unipotent elements of the identity
component of an algebraic group `H`. For each `g` in `H`, either its
integer powers stay in a compact set modulo `U`, or its hyperbolic
factor belongs to that component and lies outside `U`.
-/

public section

open Matrix Module Set MvPolynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : GeneralLinearGroup ι ℝ}
  {H U : Subgroup (GeneralLinearGroup ι ℝ)}

theorem RealJordanDecomposition.commute_hyperbolic (d : RealJordanDecomposition g) :
    Commute g (d.hyperbolic 1) := by
  rw (occs := .pos [1]) [d.eq_mul]
  exact (d.commute_eh 1).mul_left ((Commute.refl _).mul_left (d.commute_hu 1 1).symm)

/-- If the last two factors lie in `U`, right multiplication by elements
of `U` puts all integral powers in one compact set. -/
theorem RealJordanDecomposition.compact_modulo (d : RealJordanDecomposition g)
    (hh : d.hyperbolic 1 ∈ U) (hu : d.unipotent 1 ∈ U) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℤ, ∃ u ∈ U, g ^ n * u ∈ K := by
  obtain ⟨K, hk, he⟩ := d.compact
  refine ⟨K, hk, fun n ↦ ⟨_, U.inv_mem (U.zpow_mem (U.mul_mem hh hu) n), ?_⟩⟩
  rw (occs := .pos [1]) [d.eq_mul]
  rw [((d.commute_eh 1).mul_right (d.commute_eu 1)).mul_zpow, mul_inv_cancel_right]
  exact he n

/-- The split alternative belongs to every algebraic subgroup containing
`g`. In particular, it preserves any algebraic normalizer condition. -/
theorem exists_compact_modulo_or_positive_split
    (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) (H : Set (GeneralLinearGroup ι ℝ)))
    (hg : g ∈ H) (hU : ∀ x : H, x ∈ connectedComponent 1 →
      IsNilpotent (x.val.val - 1) → x.val ∈ U) :
    (∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℤ, ∃ u ∈ U, g ^ n * u ∈ K) ∨
    ∃ x : H, x ∈ connectedComponent 1 ∧ x.val ∉ U ∧ Commute g x.val ∧
      (∀ L : Subgroup (GeneralLinearGroup ι ℝ),
        IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) (L : Set (GeneralLinearGroup ι ℝ)) →
        g ∈ L → x.val ∈ L) ∧
      ∃ (b : Basis ι ℝ (ι → ℝ)) (r : ι → ℝ), (∀ i, 0 < r i) ∧
        ∀ i, x.val.val *ᵥ b i = r i • b i := by
  obtain ⟨d⟩ := nonempty_realJordanDecomposition g
  have hu := hU _ (d.unipotent_mem_connectedComponent hH hg 1) (d.nilpotent 1)
  by_cases hh : d.hyperbolic 1 ∈ U
  · exact Or.inl (d.compact_modulo hh hu)
  · refine Or.inr ⟨_, d.hyperbolic_mem_connectedComponent hH hg 1, hh, d.commute_hyperbolic,
      fun _ hL hg' ↦ d.hyperbolic_mem hL hg' 1, d.basis, d.eigenvalue, d.eigenvalue_pos,
      fun i ↦ ?_⟩
    simpa using d.mulVec_basis 1 i

end TauCeti
