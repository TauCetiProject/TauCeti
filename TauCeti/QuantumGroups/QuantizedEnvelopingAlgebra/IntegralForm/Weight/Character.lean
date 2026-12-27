/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.DiagonalAction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.BaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Space
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded

/-!
# The characters of the toral part attached to the weights

Let `A = ℤ[v, v⁻¹]`, let `U_A⁰` be the toral part of Lusztig's integral form `U_A`, and let `R` be a
commutative `A`-algebra. Every weight `μ ∈ X` gives a character `K_y ↦ v^⟨μ, y⟩` of `R ⊗ U_A⁰` with
values in `R`. Its value at `[K_y; c choose m]` is the image of the quantum binomial coefficient
`[⟨μ, y⟩ + c choose m]`. If `R ≠ 0`, different weights have different characters, also when the
image of `v` in `R` is a root of unity or `1`.

The vectors of weight `μ` of an `R ⊗ U_A`-module are those on which `R ⊗ U_A⁰` acts by the character
of `μ`. Conversely, a grading of an `R`-module by `X` defines an action of `R ⊗ U_A⁰` on it, by the
character of `μ` in degree `μ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.torusWeightCharacter`: the character of `R ⊗ U_A⁰` attached
  to a weight.
* `TauCeti.QuantizedEnvelopingAlgebra.torusGradedAction`: the action of `R ⊗ U_A⁰` on an `R`-module
  graded by `X`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.torusWeightCharacter_injective`: the characters of different
  weights are different, if `R ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.mem_toralWeightSpace_iff_torusToForm_smul`: a vector has
  weight `μ` exactly when `R ⊗ U_A⁰` acts on it by the character of `μ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 23.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)

/-! ### The characters -/

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The character `K_y ↦ v^⟨μ, y⟩` of `R ⊗ U_A⁰` attached to a weight `μ`. -/
noncomputable def torusWeightCharacter (μ : X) : TorusBaseChange D R →ₐ[R] R :=
  Algebra.TensorProduct.liftEquivRight ℤ[T;T⁻¹] R (integralFormTorus D K₀) R
    ((Algebra.ofId ℤ[T;T⁻¹] R).comp ((D.pairing μ).toAddMonoidHom.integralToralCharacter.comp
      (integralToralEquiv D K₀).symm.toAlgHom))

/-- The value of the character of `μ` in terms of `AddMonoidHom.integralToralCharacter`. -/
@[simp]
theorem torusWeightCharacter_tmul (μ : X) (r : R) (t : integralFormTorus D K₀) :
    torusWeightCharacter D R μ (r ⊗ₜ t) = r * algebraMap ℤ[T;T⁻¹] R
      ((D.pairing μ).toAddMonoidHom.integralToralCharacter ((integralToralEquiv D K₀).symm t)) := by
  simp [torusWeightCharacter, Algebra.ofId_apply]

private theorem torusWeightCharacter_one_tmul (μ : X) {t : integralFormTorus D K₀}
    (x : integralToralSubalgebra K₀ Y)
    (h : torusAlgHom D (laurentParameter K₀) x = (t : QuantizedEnvelopingAlgebra D _)) :
    torusWeightCharacter D R μ (1 ⊗ₜ t) =
      algebraMap ℤ[T;T⁻¹] R ((D.pairing μ).toAddMonoidHom.integralToralCharacter x) := by
  obtain rfl : integralToralEquiv D K₀ x = t :=
    Subtype.ext ((coe_integralToralEquiv D x).trans h)
  rw [torusWeightCharacter_tmul, one_mul, AlgEquiv.symm_apply_apply]

@[simp]
theorem torusWeightCharacter_torusK (μ : X) (y : Y) :
    torusWeightCharacter D R μ (torusK D R y) = algebraMap ℤ[T;T⁻¹] R (T (D.pairing μ y)) := by
  rw [torusK_def, torusWeightCharacter_one_tmul D R μ ⟨_, single_mem_integralToralSubalgebra y⟩
    (by simp), AddMonoidHom.integralToralCharacter_single, LinearMap.toAddMonoidHom_coe]

/-- For `d > 0`, the value of the character of `μ` at `[K_(d y); c choose m]`, in the parameter
`v^d`, is `[⟨μ, y⟩ + c choose m]` in `v^d`. For `d = 0` and `m > 0` the element is `0`, since
`v^0 = 1` makes its denominator vanish. -/
theorem torusWeightCharacter_torusBinomialPow (μ : X) {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ)
    (m : ℕ) : torusWeightCharacter D R μ (torusBinomialPow D R d y c m) =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d)
        (signedLaurentQuantumBinomial (D.pairing μ y + c) m)) := by
  rw [torusBinomialPow_def, torusWeightCharacter_one_tmul D R μ
    ⟨_, groupAlgebraEval_toralBinomialPolynomial_pow_mem_integralToralSubalgebra
      (isGenericQuantumParameter_laurentParameter K₀) d y c m⟩
    ((toralBinomial_def ..).trans (torusAlgHom_groupAlgebraEval ..).symm).symm,
    AddMonoidHom.integralToralCharacter_toralBinomial_pow _ hd, LinearMap.toAddMonoidHom_coe]

@[simp]
theorem torusWeightCharacter_torusBinomial (μ : X) (y : Y) (c : ℤ) (m : ℕ) :
    torusWeightCharacter D R μ (torusBinomial D R y c m) =
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) m) := by
  simpa only [torusBinomialPow_one_left, pow_one, laurentEval_genericUnit_apply] using
    torusWeightCharacter_torusBinomialPow D R μ one_pos y c m

/-- **Different weights have different characters**, over every commutative `ℤ[v, v⁻¹]`-algebra
`R ≠ 0`. -/
theorem torusWeightCharacter_injective [Nontrivial R] :
    Function.Injective (torusWeightCharacter D R) := fun _ _ h =>
  toralBinomial_eigenvalue_injective D R <| funext fun t => by
    simpa using DFunLike.congr_fun h (torusBinomial D R t.1 t.2.1 t.2.2)

/-! ### Weight spaces -/

section WeightSpace

variable {D R} {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M] {μ : X} {m : M}

/-- `R ⊗ U_A⁰` acts on vectors of weight `μ` by the character of `μ`. -/
theorem torusToForm_smul_of_mem_toralWeightSpace (hm : m ∈ toralWeightSpace D R M μ)
    (t : TorusBaseChange D R) :
    torusToForm D R R t • m = torusWeightCharacter D R μ t • m := by
  induction t using TensorProduct.inductionOn with
  | add t t' h h' => rw [map_add, map_add, add_smul, add_smul, h, h']
  | tmul r t =>
    have h : torusToForm D R R (1 ⊗ₜ t) • m = torusWeightCharacter D R μ (1 ⊗ₜ t) • m := by
      rw [torusToForm_tmul, map_one, torusWeightCharacter_tmul, one_mul]
      exact one_tmul_smul_of_mem_toralWeightSpace hm _ (by simp)
    rw [tmul_eq_smul_one_tmul r t]
    simp only [map_smul, smul_assoc, h]

/-- A vector has weight `μ` exactly when `R ⊗ U_A⁰` acts on it by the character of `μ`. -/
theorem mem_toralWeightSpace_iff_torusToForm_smul : m ∈ toralWeightSpace D R M μ ↔
    ∀ t : TorusBaseChange D R, torusToForm D R R t • m = torusWeightCharacter D R μ t • m :=
  ⟨torusToForm_smul_of_mem_toralWeightSpace, fun h => mem_toralWeightSpace.2
    ⟨fun y => by simpa using h (torusK D R y),
      fun y c n => by simpa using h (torusBinomial D R y c n)⟩⟩

end WeightSpace

/-! ### The action on a graded module -/

section GradedAction

variable [DecidableEq X] {M : Type*} [AddCommMonoid M] [Module R M] (G : InternalGrading R M X)

variable {R} in
/-- The action of `R ⊗ U_A⁰` on an `R`-module graded by `X`, by the character of `μ` in degree
`μ`. -/
noncomputable def torusGradedAction : TorusBaseChange D R →ₐ[R] Module.End R M :=
  G.isInternal.diagonalAlgHom.comp (AlgHom.pi (torusWeightCharacter D R))

variable {D R G} in
theorem torusGradedAction_apply_of_mem {μ : X} {m : M} (hm : m ∈ G.piece μ)
    (t : TorusBaseChange D R) :
    torusGradedAction D G t m = torusWeightCharacter D R μ t • m :=
  G.isInternal.diagonalAlgHom_apply_of_mem _ hm

end GradedAction

end TauCeti.QuantizedEnvelopingAlgebra
