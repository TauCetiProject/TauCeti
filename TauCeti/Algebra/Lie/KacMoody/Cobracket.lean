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

open LieModule TensorProduct TensorProduct.LieModule

open scoped TensorProduct

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : SymmetrizableDatum I} {R : CartanRealization (A.cartan.map (Int.cast : ℤ → K)) H}

variable (R) in
/-- The standard cobracket is the unique Lie derivation `𝔤 → 𝔤 ⊗ 𝔤` vanishing on `H` with
`eᵢ ↦ dᵢ hᵢ ∧ eᵢ` and `fᵢ ↦ dᵢ hᵢ ∧ fᵢ`. -/
theorem existsUnique_cobracket :
    ∃! δ : LieDerivation K (PresentedLieAlgebra R)
        (PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R),
      (∀ h, δ (cartanElement R h) = 0) ∧
      (∀ i, δ (positiveGenerator R i) =
        (A.symmetrizer i : K) • wedge K (cartanElement R (R.coroot i)) (positiveGenerator R i)) ∧
      ∀ i, δ (negativeGenerator R i) =
        (A.symmetrizer i : K) • wedge K (cartanElement R (R.coroot i)) (negativeGenerator R i) := by
  simpa only [LinearMap.zero_apply] using existsUnique_lieDerivation (R := R)
    (M := PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R) A.isGeneralizedCartan.diag
    A.isGeneralizedCartan.offDiag_nonpos (fun i j => (A.isGeneralizedCartan.zero_comm i j).1)
    (fun i => exists_pow_toEnd_tensorProduct_eq_zero (locallyNilpotent_positiveGenerator R i)
      (locallyNilpotent_positiveGenerator R i))
    (fun i => exists_pow_toEnd_tensorProduct_eq_zero (locallyNilpotent_negativeGenerator R i)
      (locallyNilpotent_negativeGenerator R i))
    (φ := 0)
    (E := fun i => (A.symmetrizer i : K) •
      wedge K (cartanElement R (R.coroot i)) (positiveGenerator R i))
    (F := fun i => (A.symmetrizer i : K) •
      wedge K (cartanElement R (R.coroot i)) (negativeGenerator R i))
    (by simp)
    (fun x i => by
      simp only [LinearMap.zero_apply, lie_zero, sub_zero, lie_smul, lie_wedge,
        lie_cartanElement_cartanElement, map_zero, lie_cartanElement_positiveGenerator, map_smul,
        zero_add, smul_comm (A.symmetrizer i : K)])
    (fun x i => by
      simp only [LinearMap.zero_apply, lie_zero, sub_zero, lie_smul, lie_wedge,
        lie_cartanElement_cartanElement, map_zero, lie_cartanElement_negativeGenerator, map_smul,
        map_neg, zero_add, smul_neg, smul_comm (A.symmetrizer i : K)])
    (fun i => by
      simp only [lie_smul, lie_wedge, lie_positiveGenerator_cartanElement,
        lie_negativeGenerator_cartanElement, lie_positiveGenerator_negativeGenerator_self,
        ← lie_skew (negativeGenerator R i) (positiveGenerator R i), map_neg, map_smul,
        LinearMap.neg_apply, LinearMap.smul_apply, wedge_self,
        wedge_swap K (negativeGenerator R i), LinearMap.zero_apply]
      module)
    (fun i j hij => by
      have hA : (A.symmetrizer i : K) * A.cartan i j = A.symmetrizer j * A.cartan j i := by
        exact_mod_cast A.symmetrizes i j
      simp only [lie_smul, lie_wedge, lie_positiveGenerator_cartanElement,
        lie_negativeGenerator_cartanElement, lie_positiveGenerator_negativeGenerator_of_ne R hij,
        ← lie_skew (negativeGenerator R j) (positiveGenerator R i), map_neg, map_smul, map_zero,
        LinearMap.neg_apply, LinearMap.smul_apply, wedge_swap K (negativeGenerator R j), neg_zero,
        R.root_coroot, Matrix.map_apply, smul_neg, smul_smul, add_zero, hA])

end TauCeti.KacMoody
