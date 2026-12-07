/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Lattice
public import TauCeti.NumberTheory.ModularForms.LevelOne.MultiplierModularEquation

/-!
# Cyclic modular equations for inclusions of fractional ideals

For two nonzero fractional ideals of an imaginary quadratic order, an inclusion of squarefree
relative index gives a cyclic modular equation for their elliptic invariants. The relative
index is computed before embedding the ideals in ℂ.

The criterion adapts Xiangmiao Yin’s [prime-norm ideal argument][ideals] for Theorem 11.1(ii)
of D. A. Cox, *Primes of the Form x² + ny²*.

[ideals]: https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L263-L279
-/

public section

open NumberField UpperHalfPlane

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- A subideal of squarefree relative index gives the cyclic modular equation
for its invariant and that of the ambient ideal. -/
theorem exists_isRoot_cyclicIsogenyPolynomial_of_relIndex (hK : Module.finrank ℚ K = 2)
    {σ : K →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ) {I J : O.nonzeroFractionalIdeals}
    {n : ℕ} (hn : Squarefree n) (hle : J.val ≤ I.val)
    (hidx : J.val.coeToSubmodule.toAddSubgroup.relIndex
      I.val.coeToSubmodule.toAddSubgroup = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    ∃ τ : ℍ, O.jInvariant hK hσ I = TauCeti.ModularForm.j τ ∧
      (TauCeti.ModularForm.cyclicIsogenyPolynomial n TauCeti.ModularForm.j τ).IsRoot
        (O.jInvariant hK hσ J) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨L, hL⟩ := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero I.property)
  obtain ⟨M, hM⟩ := exists_periodPair_lattice_eq hK hσ (nonZeroDivisors.ne_zero J.property)
  rw [jInvariant_eq hK hσ I hL, jInvariant_eq hK hσ J hM]
  apply PeriodPair.exists_isRoot_cyclicIsogenyPolynomial_of_relIndex hn
  · rw [← SetLike.coe_subset_coe, hL, hM]
    exact Set.image_mono hle
  · have hL' : L.lattice.toAddSubgroup =
        I.val.coeToSubmodule.toAddSubgroup.map σ.toAddMonoidHom :=
      SetLike.coe_injective hL
    have hM' : M.lattice.toAddSubgroup =
        J.val.coeToSubmodule.toAddSubgroup.map σ.toAddMonoidHom :=
      SetLike.coe_injective hM
    rwa [hL', hM', AddSubgroup.relIndex_map_map_of_injective _ _ σ.injective]

end TauCeti.GlobalNumberFields.NumberFieldOrder
