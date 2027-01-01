/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RestrictedWeight
public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.TensorProduct
import TauCeti.QuantumGroups.Frobenius.ShortStrings
import TauCeti.QuantumGroups.Frobenius.SimpleModule
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.BoundedStrings
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Dominance

/-!
# The quantum Steinberg tensor product theorem

Let `k` be a field over `ℤ[v, v⁻¹]` in which the image `ζ` of `v` has `ζ²` of order `L`, and let
`U_k` be the specialized integral form of the quantized enveloping algebra of a Cartan datum. Let
`ℓᵢ` be the order of `ζ^(2 dᵢ)`, where `dᵢ` is the symmetrizer, and let `X*` be the modified weight
lattice: the weights `λ'` with `ℓᵢ ∣ ⟨λ', hᵢ⟩` for every `i`.

This file proves that `L(λ₀ + λ') ≅ L(λ₀) ⊗ L(λ')` if `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i` and
`λ' ∈ X*`. The inequalities imply `L ≥ 1`, unless there are no simple roots. The only condition on
the Cartan datum and the field is `IsIntegralFormTensorSeparated`, under which the coproduct of
`U_k`, and so the tensor product, is defined. It holds in finite type over every field, and for
every datum in characteristic zero. Lusztig's conditions on the orders `ℓᵢ` are not assumed.

If `L` is coprime to the symmetrizers, then `ℓᵢ = L`. Without this one cannot replace `ℓᵢ` by `L`:
in type `B₂` with `L = 2` and `α₁` short, `ω₂` satisfies `0 ≤ ⟨ω₂, hᵢ⟩ < 2`, but `L(ω₂ + 2ω₁)` is
not `L(ω₂) ⊗ L(2ω₁)`.

## The proof

Suppose first that `λ'` is dominant. Then `L(λ₀)` and `L(λ')` are simple and have highest-weight
vectors `m` and `n`. By the choice of `λ₀`, `Fᵢ^(r) m = 0` for `r ≥ ℓᵢ`, and because `λ' ∈ X*` the
`Eᵢ` and `Fᵢ` with `ℓᵢ ≥ 2` act by `0` on `L(λ')`. Since `[r]ᵢ ≠ 0` for `0 < r < ℓᵢ`, the criterion
`IsHighestWeightVector.isSimpleModule_tensor_of_le_stringBound`, with the bounds `bᵢ = ℓᵢ`, shows
that `L(λ₀) ⊗ L(λ')` is simple. Its vector `m ⊗ n` is a highest-weight vector of weight `λ₀ + λ'`.

If `λ'` is not dominant, neither is `λ₀ + λ'`, and both sides are zero.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `IsHighestWeightVector.isSimpleModule_tensor`: `M ⊗ N` is simple if `M` is simple with highest
  weight `λ₀` and `N` is simple with highest weight in `X*`.
* `existsUnique_simpleModule_add_linearEquiv_tensor`: the **Steinberg tensor product theorem**.
* `finrank_simpleModule_add`: the dimension formula.

## References

* H. H. Andersen, K. X. Wen, *Representations of quantum algebras. The mixed case*, J. reine angew.
  Math. 427 (1992), 35--50, §1.10, for the simply connected datum over a field with a suitable root
  of unity.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

open BialgebraModule

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}
  [IsIntegralFormTensorSeparated D k]

local notation "𝒰" => IntegralFormBaseChange D k

/-! ### Simplicity -/

/-- **`M ⊗ N` is simple** if `M` is a simple type-1 module with a highest-weight vector of weight
`λ₀`, where `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` for every `i`, and `N` is a simple type-1 module with a
highest-weight vector of weight `μ`, where `ℓᵢ ∣ ⟨μ, hᵢ⟩` for every `i`. Here `ζ²` has order `L` and
`ℓᵢ` is the order of `ζ^(2 dᵢ)`. -/
theorem IsHighestWeightVector.isSimpleModule_tensor [DecidableEq X]
    {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
    [IsScalarTower k (IntegralFormBaseChange D k) M]
    {N : Type*} [AddCommGroup N] [Module k N] [Module (IntegralFormBaseChange D k) N]
    [IsScalarTower k (IntegralFormBaseChange D k) N]
    [IsSimpleModule (IntegralFormBaseChange D k) M] [IsSimpleModule (IntegralFormBaseChange D k) N]
    {G : InternalGrading k M X} {H : InternalGrading k N X} {lam mu : X} {m : M} {n : N}
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M G.piece)
    (hm : IsHighestWeightVector D G.piece lam m) (hlam : D.IsRestricted (D.frobeniusOrder L) lam)
    (h' : SatisfiesWeightLaws D N H.piece) (hn : IsHighestWeightVector D H.piece mu n)
    (hmu : mu ∈ D.modifiedWeightLattice L) : IsSimpleModule 𝒰 (Tensor k 𝒰 M N) := by
  have hdvd (i : ι) (hi : 2 ≤ D.frobeniusOrder L i) : ¬ D.frobeniusOrder L i ∣ 1 := fun h1 => by
    have := Nat.le_of_dvd one_pos h1
    omega
  refine hm.isSimpleModule_tensor_of_le_stringBound h hn h'
    (fun i => frobeniusOrder_le_stringBound hζ i) (fun i r hr => ?_)
    (fun i hi => hn.dividedE_smul_eq_zero_of_not_dvd hζ h' hmu (hdvd i hi))
    (fun i hi => hn.dividedF_smul_eq_zero_of_not_dvd hζ h' hmu (hdvd i hi))
  have h1 := D.isRestricted_iff.1 hlam i
  exact hm.dividedF_smul_eq_zero_of_lt h h1.1 (h1.2.trans_le (Int.ofNat_le.2 hr))

/-! ### The Steinberg tensor product theorem -/

section Steinberg

variable {lam₀ lam' : X} (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
  (h₀ : D.IsRestricted (D.frobeniusOrder L) lam₀) (hmem : lam' ∈ D.modifiedWeightLattice L)

include hζ h₀ hmem

/-- **`L(λ₀) ⊗ L(λ')` is simple** if `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` and `ℓᵢ ∣ ⟨λ', hᵢ⟩` for every `i`
and `λ'` is dominant, where `ζ²` has order `L` and `ℓᵢ` is the order of `ζ^(2 dᵢ)`. -/
theorem isSimpleModule_tensor_simpleModule (hlam' : D.IsDominant lam') :
    IsSimpleModule 𝒰 (Tensor k 𝒰 (simpleModule D k lam₀) (simpleModule D k lam')) := by
  classical
  have := isSimpleModule_simpleModule k h₀.isDominant
  have := isSimpleModule_simpleModule k hlam'
  exact (isHighestWeightVector_simpleModuleHighestVector k h₀.isDominant).isSimpleModule_tensor
    hζ satisfiesWeightLaws_simpleModule h₀ satisfiesWeightLaws_simpleModule
    (isHighestWeightVector_simpleModuleHighestVector k hlam') hmem

/-- **The Steinberg tensor product theorem at a root of unity**: `L(λ₀ + λ') ≅ L(λ₀) ⊗ L(λ')`, by
exactly one isomorphism that maps the highest-weight vector to the tensor product of the
highest-weight vectors, if `0 ≤ ⟨λ₀, hᵢ⟩ < ℓᵢ` and `ℓᵢ ∣ ⟨λ', hᵢ⟩` for every `i`.
Here `ζ²` has order `L` and `ℓᵢ` is the order of `ζ^(2 dᵢ)`. If `λ'` is not dominant, both sides
are zero. -/
theorem existsUnique_simpleModule_add_linearEquiv_tensor :
    ∃! e : simpleModule D k (lam₀ + lam') ≃ₗ[𝒰]
        Tensor k 𝒰 (simpleModule D k lam₀) (simpleModule D k lam'),
      e (simpleModuleHighestVector D k (lam₀ + lam')) =
        tmul k 𝒰 (simpleModuleHighestVector D k lam₀) (simpleModuleHighestVector D k lam') := by
  classical
  by_cases hlam' : D.IsDominant lam'
  · have hdom : D.IsDominant (lam₀ + lam') := D.isDominant_iff.2 fun i => by
      rw [D.coweight_add]
      exact add_nonneg (D.isRestricted_iff.1 h₀ i).1 (D.isDominant_iff.1 hlam' i)
    have := isSimpleModule_simpleModule k hdom
    have := isSimpleModule_tensor_simpleModule hζ h₀ hmem hlam'
    exact (isHighestWeightVector_simpleModuleHighestVector k hdom).existsUnique_linearEquiv
      ((isHighestWeightVector_simpleModuleHighestVector k h₀.isDominant).tmul
        (isHighestWeightVector_simpleModuleHighestVector k hlam'))
      satisfiesWeightLaws_simpleModule
      (satisfiesWeightLaws_simpleModule.tensorProduct satisfiesWeightLaws_simpleModule)
  · have hdom : ¬ D.IsDominant (lam₀ + lam') := fun h1 => hlam' (h₀.isDominant_of_add
      (by simpa only [D.coweight_def] using (D.mem_modifiedWeightLattice_iff L lam').1 hmem) h1)
    have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam'
    have := subsingleton_simpleModule_of_not_isDominant (k := k) hdom
    have : Subsingleton (Tensor k 𝒰 (simpleModule D k lam₀) (simpleModule D k lam')) :=
      (tensorEquiv k 𝒰 _ _).toEquiv.subsingleton
    exact ⟨0, Subsingleton.elim _ _, fun _ _ => LinearEquiv.ext fun _ => Subsingleton.elim _ _⟩

/-- **The dimension formula** `dim L(λ₀ + λ') = dim L(λ₀) · dim L(λ')` of the Steinberg tensor
product theorem. Here `finrank` is `0` for a module of infinite dimension. -/
theorem finrank_simpleModule_add :
    Module.finrank k (simpleModule D k (lam₀ + lam')) =
      Module.finrank k (simpleModule D k lam₀) * Module.finrank k (simpleModule D k lam') := by
  obtain ⟨e, -, -⟩ := existsUnique_simpleModule_add_linearEquiv_tensor hζ h₀ hmem
  have := Module.Free.of_divisionRing k (simpleModule D k lam₀)
  have := Module.Free.of_divisionRing k (simpleModule D k lam')
  rw [(e.restrictScalars k).finrank_eq, (tensorEquiv k 𝒰 _ _).finrank_eq,
    Module.finrank_tensorProduct]

end Steinberg

end TauCeti.QuantizedEnvelopingAlgebra
