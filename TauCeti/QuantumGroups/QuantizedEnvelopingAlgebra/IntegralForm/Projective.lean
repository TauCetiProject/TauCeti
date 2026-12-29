/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.Matrix.Cartan.Projective
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BraidOperator.Factorization
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Flat
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# The integral form is flat in finite type

Let `D` be a Cartan datum of finite type, let `A = ℤ[v, v⁻¹]`, and let `U_A` be Lusztig's integral
form of the quantized enveloping algebra, with positive and negative parts `U_A^+` and `U_A^-`. This
file proves that `U_A^+`, `U_A^-` and their graded pieces are projective over `A`, and that `U_A` is
flat over `A`.

Here `U_A` is a subalgebra of `U_v` over a field `K` with a map `A → K`. Projectivity needs this map
to be injective, and flatness of `U_A` is proved when `K` is a fraction field of `A`.

For a simple root `αᵢ`, each graded piece of `U_A^+` is the direct sum of graded pieces of
`U_A^+ ∩ Tᵢ(U_A^+)` times the divided powers of `Eᵢ`, and also of the divided powers of `Eᵢ` times
graded pieces of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`. The braid operator `Tᵢ⁻¹` identifies the pieces of the two
intersections, up to the simple reflection of the degrees. So the criterion
`Matrix.IsFiniteCartan.projective_of_reflection` applies. The Chevalley involution gives the results
for `U_A^-`.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.projective_integralFormPositivePiece`,
  `TauCeti.CartanDatum.IsFiniteType.projective_integralFormNegativePiece`: the graded pieces of
  `U_A^+` and `U_A^-` are projective.
* `TauCeti.CartanDatum.IsFiniteType.projective_integralFormPositive`,
  `TauCeti.CartanDatum.IsFiniteType.projective_integralFormNegative`: `U_A^+` and `U_A^-` are
  projective.
* `TauCeti.CartanDatum.IsFiniteType.flat_integralForm`: `U_A` is flat.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 38 and 41.
-/

public section

open DirectSum LaurentPolynomial TauCeti.QuantizedEnvelopingAlgebra

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

section

variable [FaithfulSMul ℤ[T;T⁻¹] K]

/-- **The graded pieces of `U_A^+` are projective over `A = ℤ[v, v⁻¹]`** for a Cartan datum of
finite type. -/
theorem projective_integralFormPositivePiece (hD : D.IsFiniteType) (β : ι →₀ ℤ) :
    Module.Projective ℤ[T;T⁻¹] (integralFormPositivePiece D K β) := by
  have hgen := isGenericQuantumParameter_laurentParameter_pow_symmetrizer (D := D) K
  have h0 : Module.Projective ℤ[T;T⁻¹] (integralFormPositivePiece D K 0) := by
    rw [integralFormPositivePiece_zero]
    have : Module.IsTorsionFree ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter K)) :=
      .trans_faithfulSMul _ K _
    exact Module.Projective.of_equiv (LinearEquiv.toSpanNonzeroSingleton ℤ[T;T⁻¹] _ 1 one_ne_zero)
  exact (D.isFiniteType_iff.1 hD).projective_of_reflection
    (M := fun β => integralFormPositivePiece D K β)
    (S := fun i β => integralFormPositiveBraidPiece hgen i β)
    (S' := fun i β => integralFormPositiveBraidSymmPiece hgen i β) h0
    (fun i β => ⟨integralFormPositivePieceEquiv hgen i β⟩)
    (fun i β => ⟨integralFormPositivePieceEquivLeft hgen i β⟩)
    (fun i β => by
      rw [← D.rootLatticeReflection_apply]
      exact ⟨integralFormPositiveBraidPieceEquiv hgen i β⟩) β

/-- **The graded pieces of `U_A^-` are projective over `A = ℤ[v, v⁻¹]`** for a Cartan datum of
finite type. -/
theorem projective_integralFormNegativePiece (hD : D.IsFiniteType) (β : ι →₀ ℤ) :
    Module.Projective ℤ[T;T⁻¹] (integralFormNegativePiece D K β) := by
  let e := (chevalleyInvolution D (laurentParameter K)).toLinearEquiv.restrictScalars ℤ[T;T⁻¹]
  have he : (integralFormPositivePiece D K (-β)).map e.toLinearMap =
      integralFormNegativePiece D K β :=
    Submodule.map_equiv_eq_iff.2 fun _ => chevalleyInvolution_mem_integralFormNegativePiece_iff
  have := hD.projective_integralFormPositivePiece K (-β)
  exact Module.Projective.of_equiv (e.ofSubmodules _ _ he)

/-- **`U_A^+` is projective over `A = ℤ[v, v⁻¹]`** for a Cartan datum of finite type. -/
theorem projective_integralFormPositive (hD : D.IsFiniteType) :
    Module.Projective ℤ[T;T⁻¹] (integralFormPositive D K) := by
  let 𝒜 := (integralFormPositive D K).grading
    fun β => (gradedPiece D (laurentParameter K) β).restrictScalars ℤ[T;T⁻¹]
  have h (β : ι →₀ ℤ) : Module.Projective ℤ[T;T⁻¹] (𝒜 β) := by
    have := hD.projective_integralFormPositivePiece K β
    rw [← map_val_grading_integralFormPositive] at this
    exact Module.Projective.of_equiv
      (Submodule.equivMapOfInjective (integralFormPositive D K).val.toLinearMap
        Subtype.val_injective (𝒜 β)).symm
  exact Module.Projective.of_equiv (decomposeLinearEquiv 𝒜).symm

/-- **`U_A^-` is projective over `A = ℤ[v, v⁻¹]`** for a Cartan datum of finite type. -/
theorem projective_integralFormNegative (hD : D.IsFiniteType) :
    Module.Projective ℤ[T;T⁻¹] (integralFormNegative D K) :=
  have := hD.projective_integralFormPositive K
  Module.Projective.of_equiv (integralFormPositiveEquivNegative D K).toLinearEquiv

end

/-- **`U_A` is flat over `A = ℤ[v, v⁻¹]`** for a Cartan datum of finite type. -/
theorem flat_integralForm [IsFractionRing ℤ[T;T⁻¹] K] (hD : D.IsFiniteType) :
    Module.Flat ℤ[T;T⁻¹] (integralForm D K) :=
  have := hD.projective_integralFormPositive K
  QuantizedEnvelopingAlgebra.flat_integralForm D K

end TauCeti.CartanDatum.IsFiniteType
