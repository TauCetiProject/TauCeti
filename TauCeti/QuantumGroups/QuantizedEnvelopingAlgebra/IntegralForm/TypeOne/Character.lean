/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.FormalCharacter
public import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded

/-!
# Characters of type-1 modules

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at any `q ∈ kˣ` and in any
characteristic, and let `M = ⊕_(μ ∈ X) M_μ` be a finite-dimensional type-1 `U_k`-module, with its
grading by weights. The **character** of `M` is

`ch M = ∑_μ dim M_μ · [μ] ∈ ℤ[X]`,

the formal character of the grading. Every `U_k`-linear map between type-1 modules is graded
(`SatisfiesWeightLaws.isHomogeneous`). So the character depends only on the `U_k`-module `M`, up to
isomorphism, and it is additive on short exact sequences of `U_k`-linear maps.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.formalCharacter`: the character of a
  finite-dimensional type-1 module.

## Main results

* `SatisfiesWeightLaws.formalCharacter_eq_sum_of_basis`: the character is the sum of the weights of
  a basis of weight vectors.
* `SatisfiesWeightLaws.formalCharacter_congr`: isomorphic type-1 modules have the same character.
* `SatisfiesWeightLaws.formalCharacter_unique`: the character does not depend on the grading.
* `SatisfiesWeightLaws.formalCharacter_eq_add_of_exact`: additivity on short exact sequences.
* `SatisfiesWeightLaws.formalCharacter_submodule_add_quotient`: additivity for a `U_k`-submodule
  and the quotient by it.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 31.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M N P : Type*}
  [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [Module (IntegralFormBaseChange D k) N]
  [IsScalarTower k (IntegralFormBaseChange D k) N] [FiniteDimensional k N]
  [AddCommGroup P] [Module k P] [Module (IntegralFormBaseChange D k) P]
  [IsScalarTower k (IntegralFormBaseChange D k) P] [FiniteDimensional k P]
  {G : InternalGrading k M X} {H : InternalGrading k N X} {L : InternalGrading k P X}

/-- **The character** `∑_μ dim M_μ · [μ] ∈ ℤ[X]` of a finite-dimensional type-1 `U_k`-module `M`,
for its given weight grading. -/
noncomputable def SatisfiesWeightLaws.formalCharacter (_h : SatisfiesWeightLaws D M G.piece) :
    AddMonoidAlgebra ℤ X :=
  G.formalCharacter

/-- The character of a type-1 module is the formal character of its grading. -/
theorem SatisfiesWeightLaws.formalCharacter_def (h : SatisfiesWeightLaws D M G.piece) :
    h.formalCharacter = G.formalCharacter :=
  (rfl)

/-- The coefficient of the character at `μ` is the dimension of the weight space `M_μ`. -/
@[simp]
theorem SatisfiesWeightLaws.formalCharacter_coeff (h : SatisfiesWeightLaws D M G.piece) (μ : X) :
    h.formalCharacter.coeff μ = (Module.finrank k (G.piece μ) : ℤ) := by
  rw [h.formalCharacter_def, InternalGrading.formalCharacter_coeff]

/-- The character of a type-1 module is the sum of the weights of a basis of weight vectors. -/
theorem SatisfiesWeightLaws.formalCharacter_eq_sum_of_basis (h : SatisfiesWeightLaws D M G.piece)
    {α : Type*} [Fintype α] (b : Module.Basis α k M) (wt : α → X)
    (hb : ∀ a, b a ∈ G.piece (wt a)) :
    h.formalCharacter = ∑ a, AddMonoidAlgebra.single (wt a) 1 :=
  G.formalCharacter_eq_sum_of_basis b wt hb

/-- **Isomorphic type-1 modules have the same character**, whatever their gradings. -/
theorem SatisfiesWeightLaws.formalCharacter_congr (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece) (e : M ≃ₗ[IntegralFormBaseChange D k] N) :
    hG.formalCharacter = hH.formalCharacter :=
  LinearEquiv.formalCharacter_congr (e.restrictScalars k) (hG.isHomogeneous hH e.toLinearMap)

/-- **The character of a type-1 module does not depend on its grading.** -/
theorem SatisfiesWeightLaws.formalCharacter_unique {G' : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) (h' : SatisfiesWeightLaws D M G'.piece) :
    h.formalCharacter = h'.formalCharacter :=
  h.formalCharacter_congr h' (.refl _ M)

/-- **The character is additive on short exact sequences** `0 → M → N → P → 0` of `U_k`-linear maps
between type-1 modules: `ch N = ch M + ch P`. The maps are graded by
`SatisfiesWeightLaws.map_mem_piece`. -/
theorem SatisfiesWeightLaws.formalCharacter_eq_add_of_exact (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece) (hL : SatisfiesWeightLaws D P L.piece)
    {f : M →ₗ[IntegralFormBaseChange D k] N} {g : N →ₗ[IntegralFormBaseChange D k] P}
    (hinj : Function.Injective f) (hex : Function.Exact f g) (hsurj : Function.Surjective g) :
    hH.formalCharacter = hG.formalCharacter + hL.formalCharacter :=
  InternalGrading.formalCharacter_eq_add_of_exact
    (LinearMap.isHomogeneous_def.2 fun _ _ hm ↦ by
      rw [add_zero]; exact hG.map_mem_piece hH f hm)
    (LinearMap.isHomogeneous_def.2 fun _ _ hm ↦ by
      rw [add_zero]; exact hH.map_mem_piece hL g hm) hinj hex hsurj

/-- The character of a type-1 module is the sum of those of a `U_k`-submodule and of the quotient by
it. Every `U_k`-submodule is graded, by `SatisfiesWeightLaws.isHomogeneous_submodule`. -/
theorem SatisfiesWeightLaws.formalCharacter_submodule_add_quotient
    (h : SatisfiesWeightLaws D M G.piece) (U : Submodule (IntegralFormBaseChange D k) M) :
    (h.submodule U (h.isHomogeneous_submodule U)).formalCharacter +
        (h.quotient U (h.isHomogeneous_submodule U)).formalCharacter = h.formalCharacter :=
  G.formalCharacter_submodule_add_quotient U (h.isHomogeneous_submodule U)

end QuantizedEnvelopingAlgebra

end TauCeti
