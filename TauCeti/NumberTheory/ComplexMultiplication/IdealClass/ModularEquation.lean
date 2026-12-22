/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.IdealClass.Picard
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import TauCeti.NumberTheory.ComplexMultiplication.Ideal.IndexEquation
import TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Index

/-!
# The modular equation for translation by an ideal of squarefree norm

If an ideal of squarefree norm `n` is coprime to the conductor of an imaginary quadratic order,
its action on any Picard class gives a pair of elliptic invariants on the modular curve
`Φ_n(X, Y) = 0`. The prime-norm case compares a class with its translate when proving that
the elliptic invariant generates the ring class field over the base field.

See Xiangmiao Yin’s [proof of Cox, Theorem 11.1(ii)](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L263-L280).
-/

public section

open NumberField Polynomial
open TauCeti.ModularForm

namespace TauCeti.GlobalNumberFields.IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

/-- For a conductor-coprime ideal of squarefree norm `n`, the invariants of a Picard class and
its translate satisfy the level-`n` modular equation. -/
theorem aevalAeval_picJInvariant_picClass_mul_modularPolynomial (hK : Module.finrank ℚ K = 2)
    {σ : K →+* ℂ} (hσ : ¬ ComplexEmbedding.IsReal σ)
    (q : integralIdealsPrimeTo O.conductorModulus) (c : Pic O)
    {n : ℕ} (hn : Squarefree n) (hq : (q : Ideal (𝓞 K)).absNorm = n) :
    have : NeZero n := ⟨hn.ne_zero⟩
    aevalAeval (picJInvariant hK hσ c) (picJInvariant hK hσ (O.picClass q * c))
      (modularPolynomial n) = 0 := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨I, rfl⟩ := O.mkPic_surjective c
  let a := O.integralIdealsAwayConductorToInvertible (O.integralIdealsAwayConductorEquiv.symm q)
  have hle : (a * I).val ≤ I.val := by
    apply mul_le_of_le_one_left'
    rw [O.coe_integralIdealsAwayConductorToInvertible_apply]
    exact FractionalIdeal.coeIdeal_le_one
  rw [O.picClass_apply q, ← O.mkPic.map_mul]
  simp only [picJInvariant_mkPic]
  obtain ⟨τ, hj, hroot⟩ := NumberFieldOrder.exists_isRoot_cyclicIsogenyPolynomial_of_relIndex
    (O := O) (I := ⟨I, I.isUnit.mem_nonZeroDivisors⟩)
    (J := ⟨a * I, (a * I).isUnit.mem_nonZeroDivisors⟩) hK hσ hn hle
    ((O.relIndex_integralIdealsAwayConductorToInvertible_mul_eq_absNorm q I).trans hq)
  rwa [hj, aevalAeval_j_modularPolynomial]

end TauCeti.GlobalNumberFields.IdealClassMonoid
