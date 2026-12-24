/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.TensorProduct
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Weight multiplicities of a real coweight

Let `D(X) → G` be a homomorphism from the diagonalizable group with character group `X`, given by a
bialgebra morphism `π : C → k[X]`, for instance the inclusion of a split maximal torus of `G`. A
*real coweight* is an additive map `ν : X → ℝ`; when `X` is free of finite rank, it is an element of
`X_*(D(X)) ⊗ ℝ`. For a representation `V` of `G` and an integer `i`, this file defines the
multiplicity `TauCeti.DiagonalizableGroup.realWeightMultiplicity V π ν i`, the number of weights `χ`
of `V`, counted with multiplicity, with `2 ν(χ) = i`. If `q > 1` is a real number, this is the
number of eigenvalues of absolute value `q ^ (i / 2)` of the semisimple element `q ^ ν` on `V`.

The multiplicity function is finitely supported. It sees every weight of `V` when `ν` is
*geometric* (`TauCeti.DiagonalizableGroup.IsGeometric`), that is when `2 ν(χ)` is an integer for
every `χ`. Then `2 ν` is the pairing with a cocharacter `ψ` of `D(X)`, and the multiplicities of `ν`
are the dimensions of the weight spaces of `V` for the cocharacter of `ψ`. For the diagonal torus of
`SL₂` and `ν = (1/4, -1/4)`, which is not geometric, the multiplicity function of the standard
representation is zero.

## Main definitions

* `TauCeti.DiagonalizableGroup.IsGeometric`: the geometric real coweights.
* `TauCeti.DiagonalizableGroup.realWeightMultiplicity`: the multiplicity function `i ↦ n_{ν,V}(i)`.

## Main statements

* `TauCeti.DiagonalizableGroup.isGeometric_iff_exists_pairing`: `ν` is geometric exactly when `2 ν`
  is the pairing with a cocharacter.
* `TauCeti.DiagonalizableGroup.realWeightMultiplicity_eq_finrank_cocharacterWeightSpace`: the
  multiplicities as dimensions of cocharacter weight spaces.
* `TauCeti.DiagonalizableGroup.finite_support_realWeightMultiplicity`: finite support.
* `TauCeti.DiagonalizableGroup.realWeightMultiplicity_dual`: duality changes the sign of the degree.
* `TauCeti.DiagonalizableGroup.IsGeometric.finsum_realWeightMultiplicity` and
  `TauCeti.DiagonalizableGroup.IsGeometric.realWeightMultiplicity_tensor`: for geometric `ν` the
  multiplicities add up to the dimension, and tensor products give convolutions.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields* (2023), arXiv:2311.15300, §10, for weight multiplicities of real Satake parameters.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

section Geometric

variable {X : Type*} [CommGroup X]

/-- A real coweight `ν : X → ℝ` is **geometric** if `2 ν(χ)` is an integer for every character
`χ : X`. -/
def IsGeometric (ν : Additive X →+ ℝ) : Prop :=
  ∀ χ : X, ∃ n : ℤ, 2 * ν (.ofMul χ) = n

/-- Being geometric, unfolded: `2 ν(χ)` is an integer for every character `χ`. -/
theorem isGeometric_iff {ν : Additive X →+ ℝ} :
    IsGeometric ν ↔ ∀ χ : X, ∃ n : ℤ, 2 * ν (.ofMul χ) = n :=
  Iff.rfl

/-- **A real coweight `ν` is geometric exactly when `2 ν` is the pairing with a cocharacter.** -/
theorem isGeometric_iff_exists_pairing {ν : Additive X →+ ℝ} :
    IsGeometric ν ↔ ∃ ψ : X →* Multiplicative ℤ, ∀ χ, 2 * ν (.ofMul χ) = pairing χ ψ := by
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ χ ↦ ⟨_, hψ χ⟩⟩
  choose n hn using h
  let ψ : X →* Multiplicative ℤ := .mk' (fun χ ↦ .ofAdd (n χ)) fun χ χ' ↦ by
    have := hn (χ * χ')
    rw [ofMul_mul, map_add, mul_add, hn, hn] at this
    rw [← ofAdd_add]
    exact congrArg _ (mod_cast this.symm)
  exact ⟨ψ, fun χ ↦ by simp [hn, pairing_def, ψ]⟩

end Geometric

variable {k C X : Type*} [Field k] [CommGroup X]

section Bialgebra

variable [Semiring C] [Bialgebra k C] (V W : Type*) [AddCommGroup V] [Module k V] [Comodule k C V]
  [AddCommGroup W] [Module k W] [Comodule k C W]
  (π : C →ₐc[k] MonoidAlgebra k X) (ν : Additive X →+ ℝ)

/-- The **weight multiplicity function** `n_{ν,V}` of a real coweight `ν` on a representation `V`:
`n_{ν,V}(i)` is the number of weights `χ` of `V`, counted with multiplicity, with `2 ν(χ) = i`. -/
noncomputable def realWeightMultiplicity (i : ℤ) : ℕ :=
  ∑ᶠ (χ : X) (_ : 2 * ν (.ofMul χ) = i), finrank k (weightSpace V π.toCoalgHom χ)

/-- The multiplicity of `i` as a sum of dimensions of weight spaces. -/
theorem realWeightMultiplicity_def (i : ℤ) :
    realWeightMultiplicity V π ν i =
      ∑ᶠ (χ : X) (_ : 2 * ν (.ofMul χ) = i), finrank k (weightSpace V π.toCoalgHom χ) :=
  (rfl)

variable {V W}

/-- In a basis of weight vectors, `n_{ν,V}(i)` is the number of basis vectors whose weight `χ` has
`2 ν(χ) = i`. -/
theorem _root_.Module.Basis.realWeightMultiplicity_eq_ncard {ι : Type*} [Finite ι]
    (b : Basis ι k V) {wt : ι → X} (hb : ∀ j, b j ∈ weightSpace V π.toCoalgHom (wt j)) (i : ℤ) :
    realWeightMultiplicity V π ν i = {j | 2 * ν (.ofMul (wt j)) = i}.ncard := by
  have hfin (χ : X) : finrank k (weightSpace V π.toCoalgHom χ) = ∑ᶠ j ∈ wt ⁻¹' {χ}, 1 := by
    rw [finsum_one, b.finrank_diagonalizableGroupWeightSpace_eq_card _ hb, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp)
  simp only [realWeightMultiplicity, hfin]
  exact (finsum_mem_fiberwise wt {χ | 2 * ν (.ofMul χ) = i} 1 (Set.toFinite _)).trans
    (finsum_one (s := {j | 2 * ν (.ofMul (wt j)) = i}))

variable [Module.Finite k V] [Module.Finite k W]

variable (V) in
/-- **The weight multiplicity function is finitely supported.** -/
theorem finite_support_realWeightMultiplicity :
    (Function.support (realWeightMultiplicity V π ν)).Finite := by
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace V π.toCoalgHom
  refine ((Set.finite_range fun j ↦ 2 * ν (.ofMul (wt j))).preimage
    Int.cast_injective.injOn).subset fun i hi ↦ ?_
  rw [Function.mem_support, b.realWeightMultiplicity_eq_ncard π ν hb] at hi
  exact Set.nonempty_of_ncard_ne_zero hi

variable {π ν}

variable (V) in
/-- **For geometric `ν` the weight multiplicities add up to the dimension.** -/
theorem IsGeometric.finsum_realWeightMultiplicity (hν : IsGeometric ν) :
    ∑ᶠ i, realWeightMultiplicity V π ν i = finrank k V := by
  obtain ⟨ψ, hψ⟩ := isGeometric_iff_exists_pairing.mp hν
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace V π.toCoalgHom
  simp only [b.realWeightMultiplicity_eq_ncard π ν hb, hψ, Int.cast_inj, ← finsum_one]
  rw [← finsum_mem_univ]
  refine (finsum_mem_fiberwise (fun j ↦ pairing (wt j) ψ) .univ (fun _ ↦ 1)
    (Set.toFinite _)).trans ?_
  rw [Set.preimage_univ, finsum_one, Set.ncard_univ, finrank_eq_nat_card_basis b]

attribute [local instance] Comodule.tensor

variable (V W) in
/-- **For geometric `ν` the weight multiplicities of a tensor product are the convolution of those
of the factors.** -/
theorem IsGeometric.realWeightMultiplicity_tensor (hν : IsGeometric ν) (i : ℤ) :
    realWeightMultiplicity (V ⊗[k] W) π ν i =
      ∑ᶠ a, realWeightMultiplicity V π ν a * realWeightMultiplicity W π ν (i - a) := by
  obtain ⟨ψ, hψ⟩ := isGeometric_iff_exists_pairing.mp hν
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace V π.toCoalgHom
  obtain ⟨κ, _, c, wt', hc⟩ := exists_basis_mem_weightSpace W π.toCoalgHom
  rw [(b.tensorProduct c).realWeightMultiplicity_eq_ncard π ν (wt := fun p ↦ wt p.1 * wt' p.2)
    fun p ↦ by
      rw [Basis.tensorProduct_apply']
      exact tmul_mem_weightSpace_tensor π (hb p.1) (hc p.2)]
  simp only [b.realWeightMultiplicity_eq_ncard π ν hb, c.realWeightMultiplicity_eq_ncard π ν hc,
    ← Set.ncard_prod, hψ, Int.cast_inj]
  simp only [← finsum_one]
  rw [← finsum_mem_fiberwise_of_mapsTo (g := fun p ↦ pairing (wt p.1) ψ) (t := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) (Set.toFinite _), finsum_mem_univ]
  refine finsum_congr fun a ↦ finsum_mem_congr (Set.ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp [pairing_mul_left]
  grind

end Bialgebra

section Cocharacter

variable [CommRing C] [Bialgebra k C] {V : Type*} [AddCommGroup V] [Module k V] [Comodule k C V]
  [Module.Finite k V] {π : C →ₐc[k] MonoidAlgebra k X} {ν : Additive X →+ ℝ}

/-- If `2 ν` is the pairing with a cocharacter `ψ`, the multiplicities of `ν` are the dimensions of
the weight spaces for the cocharacter of `ψ`. -/
theorem realWeightMultiplicity_eq_finrank_cocharacterWeightSpace {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ, 2 * ν (.ofMul χ) = pairing χ ψ) (i : ℤ) :
    realWeightMultiplicity V π ν i = finrank k ((π.cocharacter ψ).cocharacterWeightSpace V i) := by
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace V π.toCoalgHom
  rw [b.realWeightMultiplicity_eq_ncard π ν hb, b.finrank_cocharacterWeightSpace_eq_card _
    fun j ↦ π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ _ (hb j), ← Nat.card_coe_set_eq]
  simp only [hψ, Int.cast_inj, Set.coe_ofPred]

end Cocharacter

section Hopf

variable [Semiring C] [HopfAlgebra k C] (V : Type*) [AddCommGroup V] [Module k V] [Comodule k C V]
  [Module.Finite k V] (π : C →ₐc[k] MonoidAlgebra k X) (ν : Additive X →+ ℝ)

attribute [local instance] Comodule.dual

/-- **Duality changes the sign of the degree**: `n_{ν,V*}(i) = n_{ν,V}(-i)`. -/
theorem realWeightMultiplicity_dual (i : ℤ) :
    realWeightMultiplicity (Module.Dual k V) π ν i = realWeightMultiplicity V π ν (-i) := by
  simp only [realWeightMultiplicity, finrank_weightSpace_dual]
  refine finsum_eq_of_bijective _ (Equiv.inv X).bijective fun χ ↦ ?_
  refine finsum_congr_Prop ?_ fun _ ↦ rfl
  simp [neg_eq_iff_eq_neg]

end Hopf

end TauCeti.DiagonalizableGroup
