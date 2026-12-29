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
multiplicity `TauCeti.DiagonalizableGroup.realWeightMultiplicity V π ν i`. It is defined over every
commutative semiring, as the `finsum` of the `Module.finrank` of the weight spaces of `V` for the
characters `χ` with `2 ν(χ) = i`. By the conventions of these two functions, a weight space of
infinite rank contributes `0`, and the sum is `0` if infinitely many of its terms are nonzero. Over
a field and for finite-dimensional `V`, it is the number of weights `χ` of `V` with `2 ν(χ) = i`,
counted with multiplicity. If moreover `q > 1` is a real number and the field is `ℂ`, this is the
number of eigenvalues of absolute value `q ^ (i / 2)` of the semisimple element `q ^ ν` on `V`.

For `V` finitely generated over a nontrivial base the multiplicity function is finitely supported.
Now let `V` be finite-dimensional over a field. The multiplicity function sees every weight of `V`
when `ν` is *geometric* (`AddMonoidHom.IsGeometric`), that is when `2 ν(χ)` is an integer for every
`χ`; if `D(X)` is a closed subgroup of `G`, it is enough that `2 ν(χ)` is an integer for the weights
`χ` of the finite-dimensional representations of `G`. Then `2 ν` is the pairing with a cocharacter
`ψ` of `D(X)`, and the multiplicities of `ν` are the dimensions of the weight spaces of `V` for the
cocharacter of `ψ`. For the diagonal torus of `SL₂` and `ν = (1/4, -1/4)`, which is not geometric,
the multiplicity function of the standard representation is zero.

## Main definitions

* `AddMonoidHom.IsGeometric`: the geometric real coweights.
* `TauCeti.DiagonalizableGroup.realWeightMultiplicity`: the multiplicity function `i ↦ n_{ν,V}(i)`.

## Main statements

* `AddMonoidHom.isGeometric_iff_exists_pairing`: `ν` is geometric exactly when `2 ν`
  is the pairing with a cocharacter.
* `AddMonoidHom.isGeometric_iff_forall_weightSpace_ne_bot`: for a closed subgroup `D(X)` of an
  affine group `G` over a field, geometricity is tested on the weights of the finite-dimensional
  representations of `G`.
* `TauCeti.DiagonalizableGroup.realWeightMultiplicity_eq_finrank_cocharacterWeightSpace`: if `2 ν`
  is the pairing with a cocharacter `ψ`, the multiplicities of `ν` on a finite-dimensional `V` over
  a field are the dimensions of the weight spaces of `V` for the cocharacter of `ψ`.
* `TauCeti.DiagonalizableGroup.finite_support_realWeightMultiplicity`: finite support, for `V`
  finitely generated over a nontrivial base.
* `TauCeti.DiagonalizableGroup.realWeightMultiplicity_dual`: duality changes the sign of the degree,
  for finite-dimensional `V` over a field.
* `AddMonoidHom.IsGeometric.finsum_realWeightMultiplicity` and
  `AddMonoidHom.IsGeometric.realWeightMultiplicity_tensor`: for geometric `ν` and finite-dimensional
  representations over a field, the multiplicities add up to the dimension, and tensor products give
  convolutions.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields* (2023), arXiv:2311.15300, §10, for weight multiplicities of real Satake parameters.
-/

public section

open Module
open scoped TensorProduct

universe v

namespace AddMonoidHom

open TauCeti TauCeti.DiagonalizableGroup

section Geometric

variable {X : Type*} [CommGroup X]

/-- A real coweight `ν : X → ℝ` is **geometric** if `2 ν(χ)` is an integer for every character
`χ : X`. For a closed diagonalizable subgroup `D(X)` of an affine group `G` over a field, it is
enough to check the weights of the finite-dimensional representations of `G`
(`AddMonoidHom.isGeometric_iff_forall_weightSpace_ne_bot`). -/
def IsGeometric (ν : Additive X →+ ℝ) : Prop :=
  ∀ χ : X, ∃ n : ℤ, 2 * ν (.ofMul χ) = n

/-- Being geometric, unfolded: `2 ν(χ)` is an integer for every character `χ`. -/
theorem isGeometric_iff {ν : Additive X →+ ℝ} :
    ν.IsGeometric ↔ ∀ χ : X, ∃ n : ℤ, 2 * ν (.ofMul χ) = n :=
  Iff.rfl

/-- **A real coweight `ν` is geometric exactly when `2 ν` is the pairing with a cocharacter.** -/
theorem isGeometric_iff_exists_pairing {ν : Additive X →+ ℝ} :
    ν.IsGeometric ↔ ∃ ψ : X →* Multiplicative ℤ, ∀ χ, 2 * ν (.ofMul χ) = pairing χ ψ := by
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ χ ↦ ⟨_, hψ χ⟩⟩
  choose n hn using h
  let ψ : X →* Multiplicative ℤ := .mk' (fun χ ↦ .ofAdd (n χ)) fun χ χ' ↦ by
    have := hn (χ * χ')
    rw [ofMul_mul, map_add, mul_add, hn, hn] at this
    rw [← ofAdd_add]
    exact congrArg _ (mod_cast this.symm)
  exact ⟨ψ, fun χ ↦ by simp [hn, pairing_def, ψ]⟩

/-- **Geometricity is tested on representations.** Let `D(X)` be a closed diagonalizable subgroup of
an affine group `G` over a nontrivial commutative ring, with projective coordinate ring, for
instance over a field. A real coweight `ν` of `D(X)` is geometric exactly when `2 ν(χ)` is an
integer for every weight `χ` of every finitely generated representation of `G`. -/
theorem isGeometric_iff_forall_weightSpace_ne_bot {R : Type*} {C : Type v} [CommRing R]
    [Nontrivial R] [Ring C] [Bialgebra R C] [Module.Projective R C] {π : C →ₐc[R] MonoidAlgebra R X}
    (hπ : Function.Surjective π) {ν : Additive X →+ ℝ} :
    ν.IsGeometric ↔ ∀ (V : Type v) [AddCommGroup V] [Module R V] [Module.Finite R V]
      [Comodule R C V] (χ : X), weightSpace V π.toCoalgHom χ ≠ ⊥ →
        ∃ n : ℤ, 2 * ν (.ofMul χ) = n := by
  refine ⟨fun h V _ _ _ _ χ _ ↦ h χ, fun h χ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hπ (MonoidAlgebra.single χ 1)
  obtain ⟨N, hN, hχ⟩ := exists_finite_subcomodule_weightSpace_ne_bot π.toCoalgHom hc
  exact h N χ hχ

end Geometric

end AddMonoidHom

namespace TauCeti.DiagonalizableGroup

section Semiring

variable {R C X : Type*} [CommSemiring R] [CommGroup X] [Semiring C] [Bialgebra R C]
  (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]
  (π : C →ₐc[R] MonoidAlgebra R X) (ν : Additive X →+ ℝ)

/-- The **weight multiplicity function** `n_{ν,V}` of a real coweight `ν` on a representation `V`:
`n_{ν,V}(i)` is the `finsum` of the `Module.finrank` of the weight spaces of `V` for the characters
`χ` with `2 ν(χ) = i`. A weight space of infinite rank contributes `0`, and the value is `0` if
infinitely many terms are nonzero. Over a field and for finite-dimensional `V`, this is the number
of weights `χ` of `V` with `2 ν(χ) = i`, counted with multiplicity. -/
noncomputable def realWeightMultiplicity (i : ℤ) : ℕ :=
  ∑ᶠ (χ : X) (_ : 2 * ν (.ofMul χ) = i), finrank R (weightSpace V π.toCoalgHom χ)

/-- The multiplicity of `i`, unfolded: the `finsum` of the `Module.finrank` of the weight spaces for
the characters `χ` with `2 ν(χ) = i`. -/
theorem realWeightMultiplicity_def (i : ℤ) :
    realWeightMultiplicity V π ν i =
      ∑ᶠ (χ : X) (_ : 2 * ν (.ofMul χ) = i), finrank R (weightSpace V π.toCoalgHom χ) :=
  (rfl)

/-- **The weight multiplicity function is finitely supported** when `V` is finitely generated over a
nontrivial `R`. -/
theorem finite_support_realWeightMultiplicity [Nontrivial R] [Module.Finite R V] :
    (Function.support (realWeightMultiplicity V π ν)).Finite := by
  refine (((finite_setOf_weightSpace_ne_bot V π.toCoalgHom).image fun χ ↦
    2 * ν (.ofMul χ)).preimage Int.cast_injective.injOn).subset fun i hi ↦ ?_
  rw [Function.mem_support, realWeightMultiplicity_def] at hi
  obtain ⟨χ, hi, hχ⟩ :=
    exists_ne_zero_of_finsum_mem_ne_zero (s := {χ : X | 2 * ν (.ofMul χ) = i}) hi
  exact ⟨χ, fun h ↦ hχ (by rw [h, finrank_bot]), hi⟩

variable {V}

/-- Over a semiring with the strong rank condition, in a finite basis of weight vectors,
`n_{ν,V}(i)` is the number of basis vectors whose weight `χ` has `2 ν(χ) = i`. -/
theorem _root_.Module.Basis.realWeightMultiplicity_eq_ncard [StrongRankCondition R] {ι : Type*}
    [Finite ι] (b : Basis ι R V) {wt : ι → X}
    (hb : ∀ j, b j ∈ weightSpace V π.toCoalgHom (wt j)) (i : ℤ) :
    realWeightMultiplicity V π ν i = {j | 2 * ν (.ofMul (wt j)) = i}.ncard := by
  have hfin (χ : X) : finrank R (weightSpace V π.toCoalgHom χ) = ∑ᶠ j ∈ wt ⁻¹' {χ}, 1 := by
    rw [finsum_one, b.finrank_diagonalizableGroupWeightSpace_eq_card _ hb, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp)
  simp only [realWeightMultiplicity, hfin]
  exact (finsum_mem_fiberwise wt {χ | 2 * ν (.ofMul χ) = i} 1 (Set.toFinite _)).trans
    (finsum_one (s := {j | 2 * ν (.ofMul (wt j)) = i}))

end Semiring

variable {k C X : Type*} [Field k] [CommGroup X]

section Bialgebra

variable [Semiring C] [Bialgebra k C] (V W : Type*) [AddCommGroup V] [Module k V] [Comodule k C V]
  [AddCommGroup W] [Module k W] [Comodule k C W] [Module.Finite k V] [Module.Finite k W]
  {π : C →ₐc[k] MonoidAlgebra k X} {ν : Additive X →+ ℝ}

/-- **For geometric `ν` the weight multiplicities add up to the dimension**, for a
finite-dimensional representation over a field. -/
theorem _root_.AddMonoidHom.IsGeometric.finsum_realWeightMultiplicity (hν : ν.IsGeometric) :
    ∑ᶠ i, realWeightMultiplicity V π ν i = finrank k V := by
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.isGeometric_iff_exists_pairing.mp hν
  obtain ⟨ι, _, b, wt, hb⟩ := exists_basis_mem_weightSpace V π.toCoalgHom
  simp only [b.realWeightMultiplicity_eq_ncard π ν hb, hψ, Int.cast_inj, ← finsum_one]
  rw [← finsum_mem_univ]
  refine (finsum_mem_fiberwise (fun j ↦ pairing (wt j) ψ) .univ (fun _ ↦ 1)
    (Set.toFinite _)).trans ?_
  rw [Set.preimage_univ, finsum_one, Set.ncard_univ, finrank_eq_nat_card_basis b]

attribute [local instance] Comodule.tensor

/-- **For geometric `ν` the weight multiplicities of a tensor product are the convolution of those
of the factors**, for finite-dimensional representations over a field. -/
theorem _root_.AddMonoidHom.IsGeometric.realWeightMultiplicity_tensor (hν : ν.IsGeometric) (i : ℤ) :
    realWeightMultiplicity (V ⊗[k] W) π ν i =
      ∑ᶠ a, realWeightMultiplicity V π ν a * realWeightMultiplicity W π ν (i - a) := by
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.isGeometric_iff_exists_pairing.mp hν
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

/-- If `2 ν` is the pairing with a cocharacter `ψ`, the multiplicities of `ν` on a
finite-dimensional representation over a field are the dimensions of the weight spaces for the
cocharacter of `ψ`. -/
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

/-- **Duality changes the sign of the degree**: `n_{ν,V*}(i) = n_{ν,V}(-i)`, for finite-dimensional
`V` over a field. -/
@[simp]
theorem realWeightMultiplicity_dual (i : ℤ) :
    realWeightMultiplicity (Module.Dual k V) π ν i = realWeightMultiplicity V π ν (-i) := by
  simp only [realWeightMultiplicity, finrank_weightSpace_dual]
  refine finsum_eq_of_bijective _ (Equiv.inv X).bijective fun χ ↦ ?_
  refine finsum_congr_Prop ?_ fun _ ↦ rfl
  simp [neg_eq_iff_eq_neg]

end Hopf

end TauCeti.DiagonalizableGroup
