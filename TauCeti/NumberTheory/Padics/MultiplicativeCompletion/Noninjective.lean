/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.TensorProduct
public import TauCeti.NumberTheory.Padics.PadicInt.TensorProduct
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.NumberTheory.LocalField.DeepUnits.Coordinates
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Noninjectivity of the local multiplicative tensor comparison

For a finite extension `K/ℚ_[ℓ]` and any prime `p`, the canonical map
`ℤ_[p] ⊗[ℤ] Additive Kˣ → Additive (padicCompletionUnits p K)` is not injective.
A deep principal-unit subgroup contains an additive copy of `ℤ_[ℓ]`, by the logarithm.
When `ℓ = p`, if `f` is this embedding and `a` is irrational, the nonzero tensor
`a ⊗ f(1) - 1 ⊗ f(a)` maps to zero. Flatness over `ℤ` preserves its nonvanishing.
The argument includes the dyadic case by choosing a sufficiently deep unit subgroup.
When `ℓ ≠ p`, multiplication by `p` is invertible on `ℤ_[ℓ]`, so its entire
tensor image is killed by completion, although `1 ⊗ 1` is nonzero.

More generally any additive embedding of `ℤ_[p]` into the unit group supplies this
obstruction. The completed image of an additive homomorphism from `ℤ_[p]` respects
p-adic multiplication because its finite-level quotients are killed by powers of `p`.
No continuity assumption on that homomorphism is needed.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.5, (10.8).
* J. Neukirch, *Algebraic Number Theory*, Chapter II, Propositions (5.5) and (5.7),
  for the logarithmic coordinates used in `nonempty_deepUnitEquivPiPadicInt`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace AddMonoidHom

variable {p : ℕ} [Fact p.Prime] {L : Type*} [CommMonoid L]

open TauCeti

/-- An additive copy of `ℤ_[p]` in the units gives a nonzero tensor killed by completion. -/
theorem exists_ne_zero_mem_ker_padicCompletionUnitsOfTensorProduct
    (f : ℤ_[p] →+ Additive Lˣ) (hf : Function.Injective f) :
    ∃ z : ℤ_[p] ⊗[ℤ] Additive Lˣ, z ≠ 0 ∧
      padicCompletionUnitsOfTensorProduct p L z = 0 := by
  obtain ⟨a, ha⟩ := PadicInt.exists_coe_notMem_range_algebraMap p
  refine ⟨a ⊗ₜ f 1 - 1 ⊗ₜ f a, ?_, ?_⟩
  · intro hz
    apply PadicInt.tmul_one_sub_one_tmul_ne_zero a ha
    apply Module.Flat.lTensor_preserves_injective_linearMap f.toIntLinearMap hf
    simpa using hz
  · simp only [map_sub, padicCompletionUnitsOfTensorProduct_tmul, one_smul]
    rw [← f.padicCompletionUnitsOf_mul a 1, mul_one, sub_self]

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- An additive embedding of any p-adic integer ring into the units obstructs
injectivity of the algebraic tensor comparison, also at a different prime. -/
theorem padicCompletionUnitsOfTensorProduct_not_injective_of_injective
    (f : ℤ_[ℓ] →+ Additive Lˣ) (hf : Function.Injective f) :
    ¬ Function.Injective (padicCompletionUnitsOfTensorProduct p L) := by
  by_cases h : ℓ = p
  · subst ℓ
    obtain ⟨z, hz, hzero⟩ := f.exists_ne_zero_mem_ker_padicCompletionUnitsOfTensorProduct hf
    exact fun hinj ↦ hz (hinj (hzero.trans (map_zero _).symm))
  have hp : IsUnit (p : ℤ_[ℓ]) :=
    PadicInt.isUnit_natCast_of_coprime ((Nat.coprime_primes Fact.out Fact.out).mpr h)
  have : Nontrivial (ℤ_[p] ⊗[ℤ] ℤ_[ℓ]) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℤ ℤ_[p] ℤ_[ℓ]
      (algebraMap ℤ ℤ_[p]).injective_int (algebraMap ℤ ℤ_[ℓ]).injective_int
  have ht : (1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ_[ℓ]) ≠ 0 := by
    rw [← Algebra.TensorProduct.one_def]
    exact one_ne_zero
  intro hinj
  apply ht
  apply Module.Flat.lTensor_preserves_injective_linearMap f.toIntLinearMap hf
  apply hinj
  have hz := f.padicCompletionUnitsOfTensorProduct_lTensor_eq_zero_of_isUnit hp
    ((1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ_[ℓ]))
  exact hz.trans (map_zero _).symm

end AddMonoidHom

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

section LocalField

open _root_.ValuativeRel _root_.IsNonarchimedeanLocalField

variable (p) (K : Type*) [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For every finite extension of `ℚ_[ℓ]` and every prime `p`, the algebraic tensor
map to the multiplicative `p`-adic completion is not injective. -/
theorem padicCompletionUnitsOfTensorProduct_not_injective (ℓ : ℕ) [Fact ℓ.Prime]
    [FinitePadicExtension K ℓ] :
    ¬ Function.Injective (padicCompletionUnitsOfTensorProduct p K) := by
  classical
  let i := absoluteRamificationIndex K ℓ + 1
  have hi : absoluteRamificationIndex K ℓ < (ℓ - 1) * i :=
    absoluteRamificationIndex_lt_sub_one_mul_of_lt (Nat.lt_succ_self _)
  let := deepUnitPadicIntModule K ℓ hi
  obtain ⟨e⟩ := nonempty_deepUnitEquivPiPadicInt K ℓ hi
  let j : Fin (Module.finrank ℚ_[ℓ] K) := ⟨0, Module.finrank_pos⟩
  let s : ℤ_[ℓ] →ₗ[ℤ_[ℓ]] (Fin (Module.finrank ℚ_[ℓ] K) → ℤ_[ℓ]) :=
    LinearMap.single ℤ_[ℓ] (fun _ ↦ ℤ_[ℓ]) j
  let f : ℤ_[ℓ] →+ Additive Kˣ :=
    (unitFiltration K i).subtype.toAdditive.comp
      (e.symm.toLinearMap.toAddMonoidHom.comp s.toAddMonoidHom)
  apply f.padicCompletionUnitsOfTensorProduct_not_injective_of_injective
  intro a b h
  have he : e.symm (s a) = e.symm (s b) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg Additive.toMul h
  have hs := congrArg (fun x ↦ e x j) he
  simpa [s] using hs

end LocalField

end TauCeti
