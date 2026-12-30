/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Antipode
public import TauCeti.QuantumGroups.HalfAlgebra.Braiding
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Coproduct
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Flip
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Hopf

import TauCeti.Algebra.Group.AddChar.Nat

/-!
# The underlying coalgebra and antipode of the Serre half

The Cartan-braided coproduct and the augmentation define an ordinary coalgebra on the
Serre half. The weighted reversal is its two-sided convolution inverse of the identity
with respect to multiplication of the Serre half. The calculation uses the primitive
generator coproduct and the twisted reversed-product rule. In particular the antipode negates
primitive elements. The word reversal turns the coproduct into the opposite one.

See G. Lusztig, *Introduction to Quantum Groups*, §1.2, for the twisted coproduct, and §1.2.8 for
the reversal.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

open BraidedTensorProduct

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq I]

/-- **The reversal turns the coproduct of the Serre half into the opposite one.** For the word
reversal `σ`, the coproduct of `σ x` is the image of that of `x` under `a ⊗ b ↦ σ b ⊗ σ a`. -/
theorem halfSerreComul_halfSerreReverse (D : CartanDatum I X Y) (q : K)
    (ψ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) K))
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q i j)
    (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (x : HalfSerre D q) :
    halfSerreComul D q ψ hψ hfac (halfSerreReverse D q x) =
      flipMap (halfSerreReverse D q) (halfSerreReverse D q) (halfSerreComul D q ψ hψ hfac x) := by
  have h := apply_eq_flipMap_of_adjoin_eq_top (Δ := (halfSerreComul D q ψ hψ hfac).toAlgHom)
    (Δ' := (halfSerreComul D q ψ hψ hfac).toAlgHom)
    (fun m n => AddChar.apply_swap_of_single
      (fun i j => by rw [hψ, hψ, cartanBraiding_symm D q]) n m)
    (halfSerreReverse_one D q) (halfSerreReverse_mul D q)
    (fun _ _ => halfSerreReverse_mem_halfSerreGradedPiece D q)
    (adjoin_range_halfSerreGenerator D q) ?_ x
  · simpa only [GradedAlgHom.coe_toAlgHom] using h
  rintro _ ⟨i, rfl⟩
  simp [add_comm]

variable (D : CartanDatum I X Y) (q : K) (hq : q ≠ 0)
variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

local notation "H" => HalfSerre D q
local notation "G" => halfSerreGradedPiece D q
local notation "χ" => cartanBicharacter D.toSymmetrizableDatum (Units.mk0 q hq)
local notation "C" => halfSerreComul D q χ (cartanBicharacter_mk0_single_single D q hq) hfac
local notation "ε" => halfSerreAugmentation D q
local notation "S" => halfSerreAntipode D q

local notation "hε" => fun _ _ hν hx => halfSerreAugmentation_eq_zero_of_mem D q hν hx

/-- The coalgebra underlying the Cartan-braided Serre half, with counit the augmentation. -/
@[instance_reducible]
def halfSerreCoalgebra : Coalgebra K H :=
  coalgebraOfCoassoc C ε hε
    (halfSerreComul_coassoc D q χ (cartanBicharacter_mk0_single_single D q hq) hfac)
    (augmentLeft_comp_halfSerreComul D q χ (cartanBicharacter_mk0_single_single D q hq) hfac)
    (augmentRight_comp_halfSerreComul D q χ (cartanBicharacter_mk0_single_single D q hq) hfac)

/-- The underlying comultiplication is obtained by forgetting the twist on the tensor square. -/
theorem halfSerreCoalgebra_comul (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    Coalgebra.comul (R := K) x = (C x).toTensorProduct :=
  coalgebraOfCoassoc_comul _ _ _ _ _ _ x

/-- The counit of the Serre coalgebra is the augmentation. -/
@[simp] theorem halfSerreCoalgebra_counit (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    Coalgebra.counit (R := K) x = ε x :=
  coalgebraOfCoassoc_counit _ _ _ _ _ _ x

private theorem halfSerreAntipode_mul_of_mem' {m n : I →₀ ℕ} {x y : H} (hx : x ∈ G m)
    (hy : y ∈ G n) : S (x * y) = χ m n • (S y * S x) := by
  rw [halfSerreAntipode_mul_of_mem D q hq hx hy]
  simp [cartanBicharacter_apply]

/-- Multiplication after applying the braided antipode to the first coproduct factor
is the counit followed by the unit. -/
theorem halfSerreAntipode_rTensor_comul (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    TensorProduct.lift (LinearMap.mul K H)
        ((S).rTensor H (Coalgebra.comul (R := K) x)) = ε x • (1 : H) := by
  simp only [halfSerreCoalgebra_comul]
  exact lift_mul_rTensor_toTensorProduct_of_primitive
    (halfSerreGenerator_mem_halfSerreGradedPiece D q) (halfSerreAntipode_generator D q)
    (fun _ _ _ _ => halfSerreAntipode_mul_of_mem' D q hq) (adjoin_range_halfSerreGenerator D q)
    (halfSerreComul_generator D q χ _ hfac) (halfSerreAntipode_one D q)
    (halfSerreAugmentation_generator D q) x

/-- The braided antipode negates primitive elements of the Serre half. -/
theorem halfSerreAntipode_eq_neg_of_isSkewPrimitiveElem {x : H}
    (hx : let := halfSerreCoalgebra D q hq hfac; Coalgebra.IsSkewPrimitiveElem K 1 1 x) :
    S x = -x := by
  let := halfSerreCoalgebra D q hq hfac
  have hεx : ε x = 0 := (halfSerreCoalgebra_counit D q hq hfac x).symm.trans hx.counit_eq_zero
  have h := halfSerreAntipode_rTensor_comul D q hq hfac x
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa [hx.comul_eq_tmul_add_tmul, hεx] using h

/-- Multiplication after applying the braided antipode to the second coproduct factor
is the counit followed by the unit. -/
theorem halfSerreAntipode_lTensor_comul (x : H) :
    let := halfSerreCoalgebra D q hq hfac
    TensorProduct.lift (LinearMap.mul K H)
        ((S).lTensor H (Coalgebra.comul (R := K) x)) = ε x • (1 : H) := by
  simp only [halfSerreCoalgebra_comul]
  exact lift_mul_lTensor_toTensorProduct_of_primitive
    (halfSerreGenerator_mem_halfSerreGradedPiece D q) (halfSerreAntipode_generator D q)
    (fun _ _ _ _ => halfSerreAntipode_mul_of_mem' D q hq) (adjoin_range_halfSerreGenerator D q)
    (halfSerreComul_generator D q χ _ hfac) (halfSerreAntipode_one D q)
    (halfSerreAugmentation_generator D q) x

end TauCeti
