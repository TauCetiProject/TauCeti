/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Derivation
public import TauCeti.Algebra.Lie.TensorProduct.LieModule
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
import TauCeti.Algebra.Lie.KacMoody.Triangular
import TauCeti.Algebra.Lie.Weights.TensorProduct

/-!
# The standard Kac–Moody cobracket

For a realization of a symmetrizable generalized Cartan matrix over a field of characteristic zero,
the standard cobracket is the unique derivation into the tensor square of the adjoint module
that vanishes on the Cartan subalgebra and sends the raising and lowering generators to
`dᵢ hᵢ ∧ eᵢ` and `dᵢ hᵢ ∧ fᵢ`. The wedge denotes antisymmetrization in the tensor square.

## Main result

* `TauCeti.KacMoody.existsUnique_cobracket` characterizes the cobracket by its values on the
  generators.
-/

public section

open LieAlgebra LieModule TensorProduct TensorProduct.LieModule exteriorPower

open scoped TensorProduct

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : SymmetrizableDatum I} {R : CartanRealization (A.cartan.map (Int.cast : ℤ → K)) H}

/-- In the mixed-generator relation, symmetrizability cancels the term in `eᵢ ∧ fⱼ`. -/
private theorem cobracket_mixed (i j : I) :
    ⁅positiveGenerator R i, (A.symmetrizer j : K) •
        antisymmetrizeTwo (ιMulti K 2 ![cartanElement R (R.coroot j), negativeGenerator R j])⁆ -
      ⁅negativeGenerator R j, (A.symmetrizer i : K) •
        antisymmetrizeTwo (ιMulti K 2 ![cartanElement R (R.coroot i), positiveGenerator R i])⁆ =
    antisymmetrizeTwo (ιMulti K 2 ![
      (A.symmetrizer j : K) • cartanElement R (R.coroot j) +
        (A.symmetrizer i : K) • cartanElement R (R.coroot i),
      ⁅positiveGenerator R i, negativeGenerator R j⁆]) := by
  have hA : (A.symmetrizer i : K) * A.cartan i j = A.symmetrizer j * A.cartan j i := by
    exact_mod_cast A.symmetrizes i j
  simp only [← map_smul, ← ιMulti_two_smul_left]
  rw [lie_antisymmetrizeTwo_ιMulti_sub (positiveGenerator R i) (negativeGenerator R j)
    (cartanElement R ((A.symmetrizer j : K) • R.coroot j))
    (cartanElement R ((A.symmetrizer i : K) • R.coroot i))
    (lie_cartanElement_positiveGenerator R _ i)
    (by rw [lie_cartanElement_negativeGenerator, neg_smul])]
  simp only [map_smul, R.root_coroot, Matrix.map_apply, smul_eq_mul, hA, add_neg_cancel,
    zero_smul, sub_zero]

variable (R) in
/-- The standard cobracket is the unique Lie derivation `𝔤 → 𝔤 ⊗ 𝔤` vanishing on `H` with
`eᵢ ↦ dᵢ hᵢ ∧ eᵢ` and `fᵢ ↦ dᵢ hᵢ ∧ fᵢ`. -/
theorem existsUnique_cobracket :
    ∃! δ : LieDerivation K (PresentedLieAlgebra R)
        (PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R),
      (∀ h, δ (cartanElement R h) = 0) ∧
      (∀ i, δ (positiveGenerator R i) =
        (A.symmetrizer i : K) •
          antisymmetrizeTwo
            (ιMulti K 2 ![cartanElement R (R.coroot i), positiveGenerator R i])) ∧
      ∀ i, δ (negativeGenerator R i) =
        (A.symmetrizer i : K) •
        antisymmetrizeTwo (ιMulti K 2 ![cartanElement R (R.coroot i), negativeGenerator R i]) := by
  simpa only [LinearMap.zero_apply] using existsUnique_lieDerivation (R := R)
    (M := PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R) A.isGeneralizedCartan.diag
    A.isGeneralizedCartan.offDiag_nonpos
    (fun i => exists_pow_toEnd_tensorProduct_eq_zero
      (by simpa only [ad_eq_toEnd] using locallyNilpotent_positiveGenerator R i)
      (by simpa only [ad_eq_toEnd] using locallyNilpotent_positiveGenerator R i))
    (fun i => exists_pow_toEnd_tensorProduct_eq_zero
      (by simpa only [ad_eq_toEnd] using locallyNilpotent_negativeGenerator R i)
      (by simpa only [ad_eq_toEnd] using locallyNilpotent_negativeGenerator R i))
    (φ := 0)
    (E := fun i => (A.symmetrizer i : K) •
      antisymmetrizeTwo (ιMulti K 2 ![cartanElement R (R.coroot i), positiveGenerator R i]))
    (F := fun i => (A.symmetrizer i : K) •
      antisymmetrizeTwo (ιMulti K 2 ![cartanElement R (R.coroot i), negativeGenerator R i]))
    (by simp)
    (fun x i => by
      simp only [LinearMap.zero_apply, lie_zero, sub_zero, lie_smul, lie_antisymmetrizeTwo_ιMulti,
        lie_cartanElement_cartanElement, ιMulti_two_zero_left, map_zero,
        lie_cartanElement_positiveGenerator, ιMulti_two_smul_right, map_smul, zero_add,
        smul_comm (A.symmetrizer i : K)])
    (fun x i => by
      simp only [LinearMap.zero_apply, lie_zero, sub_zero, lie_smul, lie_antisymmetrizeTwo_ιMulti,
        lie_cartanElement_cartanElement, ιMulti_two_zero_left, map_zero,
        lie_cartanElement_negativeGenerator, ιMulti_two_neg_right, ιMulti_two_smul_right,
        map_smul, map_neg, zero_add, smul_neg, smul_comm (A.symmetrizer i : K)])
    (fun i => by
      rw [cobracket_mixed, lie_positiveGenerator_negativeGenerator_self]
      simp only [ιMulti_two_add_left, ιMulti_two_smul_left, ιMulti_two_self, smul_zero, add_zero,
        map_zero, LinearMap.zero_apply])
    (fun i j hij => by
      rw [← sub_eq_zero, cobracket_mixed, lie_positiveGenerator_negativeGenerator_of_ne R hij,
        ιMulti_two_zero_right, map_zero])

end TauCeti.KacMoody
