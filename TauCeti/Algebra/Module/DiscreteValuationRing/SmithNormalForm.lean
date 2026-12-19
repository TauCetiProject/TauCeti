/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FreeModule.SmithSubquotient
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Smith normal form over a discrete valuation ring

The diagonal coefficients of a Smith normal form for an inclusion of finite free modules
over a discrete valuation ring can be normalized to powers of the uniformizer by absorbing
their unit factors into the basis of the submodule. The resulting Smith normal form retains
the entire API of `Module.Basis.SmithNormalForm`, including its quotient and torsion
equivalences. The construction uses `Submodule.smithNormalForm`, `Basis.unitsSMul` and
`IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`.
-/

public section

namespace Submodule

open Module

variable {R M ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M]

/-- A submodule of a finite free module over a discrete valuation ring admits a Smith normal
form whose nonzero diagonal entries are powers of the chosen uniformizer. -/
theorem exists_smith_normal_form_pow [Finite ι] (N : Submodule R M) (b : Basis ι R M)
    {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ (n : ℕ) (snf : Basis.SmithNormalForm N ι n) (a : Fin n → ℕ),
      ∀ i, snf.a i = ϖ ^ a i := by
  obtain ⟨n, snf⟩ := N.smithNormalForm b
  choose a u hu using fun i ↦ IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (snf.a_ne_zero i) hϖ
  refine ⟨n, ⟨snf.bM, snf.bN.unitsSMul (fun i ↦ (u i)⁻¹), snf.f, (ϖ ^ a ·), ?_⟩,
    a, fun _ ↦ rfl⟩
  intro i
  rw [Basis.unitsSMul_apply, Submodule.coe_smul_of_tower, snf.snf, hu, mul_smul]
  exact inv_smul_smul (u i) _

end Submodule

namespace Module.Basis.SmithNormalForm

variable {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  {N : Submodule R M} {r : ℕ}

/-- When Smith coefficients are powers of a nonunit, the quotient is torsion-free exactly
when all exponents vanish. -/
theorem isTorsionFree_quotient_iff_forall_exponent_eq_zero (snf : Basis.SmithNormalForm N ι r)
    {ϖ : R} (hϖ : ¬ IsUnit ϖ) (a : Fin r → ℕ) (ha : ∀ i, snf.a i = ϖ ^ a i) :
    IsTorsionFree R (M ⧸ N) ↔ ∀ i, a i = 0 := by
  simp only [snf.isTorsionFree_quotient_iff, ha, isUnit_pow_iff_of_not_isUnit hϖ]

end Module.Basis.SmithNormalForm
