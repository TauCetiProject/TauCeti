/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.MultiplierMatrix
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial

/-!
# Cyclic modular equations for lattice endomorphisms and sublattices

Let `α` preserve the lattice `ℤ τ + ℤ`. Its multiplication matrix gives a Möbius transformation
fixing `τ`, of determinant `|α|²` and denominator `α` at `τ`. At squarefree norm the matrix is
primitive, so the modular equation at that very level vanishes on the diagonal. For an
endomorphism of prime norm `p`, this gives the level required for subsequent reduction modulo `p`
in Cox, *Primes of the Form x² + ny²*, proof of Theorem 11.1(ii), p. 238.

## Provenance

The diagonal-root proof adapts Xiangmiao Yin’s `Cox.prime_norm_diagonal_root` from
[SmwYin/XYin](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L44-L77).

For an inclusion of period lattices of squarefree index, the smaller lattice’s invariant is a
root of the cyclic-isogeny polynomial for the larger lattice. The proof adapts the
cyclic-sublattice implication in Yin’s [proof of Cox’s Theorem 11.23][lattices].

[lattices]: https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CyclicSublattice/Classification.lean#L189-L218
-/

public section

open UpperHalfPlane FixedDetMatrices

namespace TauCeti.ModularForm

/-- At a squarefree norm of a lattice multiplier, `j(τ)` is a root of the cyclic-isogeny
polynomial of that level. In particular, a multiplier of norm `p` gives the diagonal equation
at the specified prime `p`. -/
theorem isRoot_cyclicIsogenyPolynomial_j_of_mem_leftOrder {τ : ℍ} {α : ℂ} {n : ℕ}
    (hn : Squarefree n) (hα : α ∈ τ.periodPair.lattice.leftOrder) (hN : Complex.normSq α = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    (cyclicIsogenyPolynomial n j τ).IsRoot (j τ) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨A, hfix, -⟩ :=
    UpperHalfPlane.exists_smul_eq_and_denom_eq_of_mem_leftOrder hn.ne_zero hα hN
  simpa only [hfix] using isRoot_cyclicIsogenyPolynomial j_smul_SL2Z
    (isPrimitive_of_squarefree (Int.squarefree_natCast.mpr hn) A) τ

end TauCeti.ModularForm

namespace PeriodPair

/-- A sublattice of squarefree index gives a cyclic-isogeny equation for the
elliptic invariant of the sublattice. -/
theorem exists_isRoot_cyclicIsogenyPolynomial_of_relIndex {L M : PeriodPair}
    {n : ℕ} (hn : Squarefree n) (hle : M.lattice ≤ L.lattice)
    (hidx : M.lattice.toAddSubgroup.relIndex L.lattice.toAddSubgroup = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    ∃ τ : ℍ, L.weierstrassCurve.j = TauCeti.ModularForm.j τ ∧
      (TauCeti.ModularForm.cyclicIsogenyPolynomial n TauCeti.ModularForm.j τ).IsRoot
        M.weierstrassCurve.j := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨v, τ, hτ⟩ := L.exists_lattice_eq_smul_periodPair
  obtain ⟨w, z, hz⟩ := M.exists_lattice_eq_smul_periodPair
  rw [hτ, hz] at hle hidx
  have hle' := Submodule.map_mono (f := LinearMap.mulLeft ℤ (↑v⁻¹ : ℂ)) hle
  rw [← lattice_smul, ← lattice_smul, inv_smul_smul, smul_smul] at hle'
  have hidx' : (v⁻¹ • w • z.periodPair).lattice.toAddSubgroup.relIndex
      (v⁻¹ • v • τ.periodPair).lattice.toAddSubgroup = n := by
    refine Eq.trans ?_ hidx
    simp only [lattice_smul, Submodule.map_toAddSubgroup]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ (mul_right_injective₀ v⁻¹.ne_zero)
  rw [inv_smul_smul, smul_smul] at hidx'
  obtain ⟨A, hA⟩ := exists_smul_eq_of_relIndex hn.ne_zero hle' hidx'
  refine ⟨τ, ?_, ?_⟩
  · rw [weierstrassCurve_j_eq_of_lattice_eq_smul hτ, weierstrassCurve_j_periodPair]
  · rw [weierstrassCurve_j_eq_of_lattice_eq_smul hz, weierstrassCurve_j_periodPair, ← hA]
    exact TauCeti.ModularForm.isRoot_cyclicIsogenyPolynomial TauCeti.ModularForm.j_smul_SL2Z
      (isPrimitive_of_squarefree (Int.squarefree_natCast.mpr hn) A) τ

end PeriodPair
