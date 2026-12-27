/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Module.GradedModule.FormalCharacter
public import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Weyl
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded

/-!
# Characters of type-1 modules

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at any `q ∈ kˣ` and in any
characteristic, and let `M = ⊕_(μ ∈ X) M_μ` be a finite-dimensional type-1 `U_k`-module, with its
grading by weights. The **character** of `M` is

`ch M = ∑_μ dim M_μ · [μ] ∈ ℤ[X]`,

the formal character `TauCeti.InternalGrading.formalCharacter` of the grading. Its coefficients, its
value from a basis of weight vectors and its additivity on products are the general results
`TauCeti.InternalGrading.formalCharacter_coeff`,
`TauCeti.InternalGrading.formalCharacter_eq_sum_of_basis` and
`TauCeti.InternalGrading.formalCharacter_prod`.

Every `U_k`-linear map between type-1 modules is graded
(`SatisfiesWeightLaws.isHomogeneous`). So the character depends only on the `U_k`-module `M`, up to
isomorphism, and it is additive on short exact sequences of `U_k`-linear maps.

## Main results

* `SatisfiesWeightLaws.formalCharacter_congr`: isomorphic type-1 modules have the same character,
  for any gradings of them that satisfy the weight laws.
* `SatisfiesWeightLaws.formalCharacter_eq_add_of_exact`: additivity on short exact sequences.
* `SatisfiesWeightLaws.formalCharacter_submodule_add_quotient`: additivity for a `U_k`-submodule
  and the quotient by it.
* `SatisfiesWeightLaws.trace_specializedK` evaluates the character along a coweight to compute
  the trace of `K_y`. In finite type, `SatisfiesWeightLaws.trace_specializedK_weylGroup` shows
  that for a Weyl-invariant character this trace is constant on Weyl orbits.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 31.
-/

public section

open AddMonoidAlgebra LaurentPolynomial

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

/-- **Isomorphic type-1 modules have the same character**: any gradings of them that satisfy the
weight laws give the same formal character. -/
theorem SatisfiesWeightLaws.formalCharacter_congr (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece) (e : M ≃ₗ[IntegralFormBaseChange D k] N) :
    G.formalCharacter = H.formalCharacter :=
  LinearEquiv.formalCharacter_congr (e.restrictScalars k) (hG.isHomogeneous hH e.toLinearMap)

/-- **The character is additive on short exact sequences** `0 → M → N → P → 0` of `U_k`-linear maps
between type-1 modules: `ch N = ch M + ch P`. The maps are graded by
`SatisfiesWeightLaws.isHomogeneous`. -/
theorem SatisfiesWeightLaws.formalCharacter_eq_add_of_exact (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece) (hL : SatisfiesWeightLaws D P L.piece)
    {f : M →ₗ[IntegralFormBaseChange D k] N} {g : N →ₗ[IntegralFormBaseChange D k] P}
    (hinj : Function.Injective f) (hex : Function.Exact f g) (hsurj : Function.Surjective g) :
    H.formalCharacter = G.formalCharacter + L.formalCharacter :=
  InternalGrading.formalCharacter_eq_add_of_exact (hG.isHomogeneous hH f) (hH.isHomogeneous hL g)
    hinj hex hsurj

/-- The character of a type-1 module is the sum of those of a `U_k`-submodule and of the quotient by
it. Every `U_k`-submodule is graded, by `SatisfiesWeightLaws.isHomogeneous_submodule`. -/
theorem SatisfiesWeightLaws.formalCharacter_submodule_add_quotient
    (h : SatisfiesWeightLaws D M G.piece) (U : Submodule (IntegralFormBaseChange D k) M) :
    (G.submodule U (h.isHomogeneous_submodule U)).formalCharacter +
        (G.quotient U (h.isHomogeneous_submodule U)).formalCharacter = G.formalCharacter :=
  G.formalCharacter_submodule_add_quotient U (h.isHomogeneous_submodule U)

/-- **Toral trace formula.** The trace of `K_y` is the evaluation of the character
at `e^μ ↦ q^⟨μ,y⟩` over every field and for every specialization. -/
theorem SatisfiesWeightLaws.trace_specializedK (h : SatisfiesWeightLaws D M G.piece) (y : Y) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k y)) =
      algebraMap ℤ[T;T⁻¹] k (mapDomain (D.pairing.flip y) G.formalCharacter) := by
  classical
  let b := G.isInternal.collectedBasis fun μ => Module.finBasis k (G.piece μ)
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Σ μ, Fin (Module.finrank k (G.piece μ)))
  have hb (a) : b a ∈ G.piece a.1 := G.isInternal.collectedBasis_mem _ a
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace,
    G.formalCharacter_eq_sum_of_basis b Sigma.fst hb]
  rw [← LinearMap.toAddMonoidHom_coe, ← mapDomainRingHom_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Algebra.lsmul_apply, h.k_smul (hb a) y]
  simp [single_eq_C_mul_T]

/-- For a Weyl-invariant character the trace of `K_y` is constant on the Weyl orbit of `y`. -/
theorem SatisfiesWeightLaws.trace_specializedK_weylGroup [Fintype ι]
    (h : SatisfiesWeightLaws D M G.piece) (hD : D.IsFiniteType)
    (hf : IsWeylInvariant hD.toRootPairing G.formalCharacter) (w : D.weylGroup) (y : Y) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k ((w : Y ≃ₗ[ℤ] Y) y))) =
      LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k y)) := by
  rw [h.trace_specializedK, h.trace_specializedK, hD.mapDomain_pairing_weylGroup hf]

end QuantizedEnvelopingAlgebra

end TauCeti
