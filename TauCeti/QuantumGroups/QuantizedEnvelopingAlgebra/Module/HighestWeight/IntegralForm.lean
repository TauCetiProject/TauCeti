/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Demazure

/-!
# The integral form on a highest-weight vector

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of the quantized enveloping algebra, with
negative part `U_A⁻`, and let `m` be a vector of weight `λ` in a `U`-module `M` that is killed by
every `Eᵢ`. Then `U_A m = U_A⁻ m`, for every `v`. If `v` is not a root of unity, the vectors of
weight `λ - γ` in `U_A m` are the `z⁻ m` with `z ∈ f` homogeneous of degree `γ` and `z⁻ ∈ U_A⁻`.

The first statement is the Chevalley twist of the one for `U_A⁺` and a vector killed by every `Fᵢ`.
The second follows from the first, because the homogeneous components of an integral element of `f`
are integral, and because `x⁻ m = (x_γ)⁻ m` when `x⁻ m` has weight `λ - γ` and `v` is not a root of
unity.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_mem_integralFormNegative_smul_eq`: `U_A m = U_A⁻ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_mem_halfGradedPiece_negativeHalf_smul_eq`: the vectors
  of weight `λ - γ` in `U_A m`, for `v` not a root of unity.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "𝒢" => halfGradedPiece (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M] {lam mu : X} {m : M}

/-- **`U_A m = U_A⁻ m`** for a weight vector `m` killed by every `Eᵢ`. This holds for every `v`. -/
theorem exists_mem_integralFormNegative_smul_eq (hm : m ∈ weightSpace D v M lam)
    (he : ∀ i, e D v i • m = 0) {x : U} (hx : x ∈ integralForm D K) :
    ∃ y ∈ integralFormNegative D K, y • m = x • m := by
  let : Module ℤ[T;T⁻¹] (ChevalleyTwist D v M) := Module.compHom _ (algebraMap ℤ[T;T⁻¹] K)
  have : IsScalarTower ℤ[T;T⁻¹] K (ChevalleyTwist D v M) :=
    .of_algebraMap_smul fun a z => (MulAction.compHom_smul_def _ a z).symm
  have : IsScalarTower ℤ[T;T⁻¹] U (ChevalleyTwist D v M) := .to₁₃₄ _ K _ _
  obtain ⟨u, hu, h⟩ := mem_integralFormPositiveSpan.1 <|
    smul_mem_integralFormPositiveSpan_of_mem_integralForm (lam := -lam)
      (chevalleyTwist_mem_weightSpace_iff.2 (by rwa [neg_neg]))
      (fun i => by rw [smul_chevalleyTwist, chevalleyInvolution_f, he, map_zero])
      (chevalleyInvolution_mem_integralForm hx)
      (self_mem_integralFormPositiveSpan D K (chevalleyTwist D v M m))
  rw [smul_chevalleyTwist, smul_chevalleyTwist, chevalleyInvolution_chevalleyInvolution,
    EmbeddingLike.apply_eq_iff_eq] at h
  refine ⟨chevalleyInvolution D v u, ?_, h⟩
  rw [← map_chevalleyInvolution_integralFormPositive, Subalgebra.mem_map]
  exact ⟨u, hu, by rw [AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply]⟩

/-- **The vectors of weight `λ - γ` in `U_A m`**, for a vector `m` of weight `λ` killed by every
`Eᵢ`, are the `z⁻ m` with `z ∈ f` homogeneous of degree `γ` and `z⁻ ∈ U_A⁻`, when `v` is not a root
of unity. -/
theorem exists_mem_halfGradedPiece_negativeHalf_smul_eq (hv : IsGenericQuantumParameter v)
    (hm : m ∈ weightSpace D v M lam) (he : ∀ i, e D v i • m = 0) {x : U}
    (hx : x ∈ integralForm D K) (hxm : x • m ∈ weightSpace D v M mu) {γ : ι →₀ ℕ}
    (hγ : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    ∃ z ∈ 𝒢 γ, negativeHalf D v z ∈ integralFormNegative D K ∧ negativeHalf D v z • m = x • m := by
  obtain ⟨y, hy, h⟩ := exists_mem_integralFormNegative_smul_eq hm he hx
  obtain ⟨z, rfl⟩ : ∃ z : H, negativeHalf D v z = y := by
    have hy' := integralFormNegative_le_adjoin_f D K hy
    rw [Subalgebra.mem_restrictScalars, ← range_negativeHalf] at hy'
    exact (AlgHom.mem_range _).1 hy'
  exact ⟨_, SetLike.coe_mem (decompose 𝒢 z γ), negativeHalf_decompose_mem_integralFormNegative hy γ,
    (negativeHalf_decompose_smul_eq hv hm (h ▸ hxm) hγ).trans h⟩

end TauCeti.QuantizedEnvelopingAlgebra
