/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.FormalCharacter
public import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Weyl
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Dual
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

When `U_k` is a Hopf algebra (`IsIntegralFormTensorSeparated D k`), the character is multiplicative,
`ch (M ⊗ N) = ch M * ch N` for the action through the coproduct, with unit the character `1` of the
trivial module, and the character of the dual
`M*`, with the action through the antipode or through its inverse, is obtained from `ch M` by
`[μ] ↦ [-μ]`. These hold for every grading of `M ⊗ N` and of `M*` that satisfies the weight laws.

## Main results

* `SatisfiesWeightLaws.formalCharacter_congr`: isomorphic type-1 modules have the same character,
  for any gradings of them that satisfy the weight laws.
* `SatisfiesWeightLaws.formalCharacter_eq_add_of_exact`: additivity on short exact sequences.
* `SatisfiesWeightLaws.formalCharacter_submodule_add_quotient`: additivity for a `U_k`-submodule
  and the quotient by it.
* `SatisfiesWeightLaws.formalCharacter_tensor`: multiplicativity, `ch (M ⊗ N) = ch M * ch N`.
* `SatisfiesWeightLaws.formalCharacter_trivial`: the trivial module has character `1`.
* `SatisfiesWeightLaws.formalCharacter_dual`, `SatisfiesWeightLaws.formalCharacter_leftDual`: the
  character of the dual is the image of `ch M` under `[μ] ↦ [-μ]`.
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
  refine G.trace_eq_map_formalCharacter _ ((algebraMap ℤ[T;T⁻¹] k).toAddMonoidHom.comp
    (mapDomainRingHom ℤ (D.pairing.flip y).toAddMonoidHom).toAddMonoidHom) ?_
  intro μ m hm
  rw [Algebra.lsmul_apply, h.k_smul hm y]
  simp [single_eq_C_mul_T]

/-- For a Weyl-invariant character the trace of `K_y` is constant on the Weyl orbit of `y`. -/
theorem SatisfiesWeightLaws.trace_specializedK_weylGroup [Fintype ι]
    (h : SatisfiesWeightLaws D M G.piece) (hD : D.IsFiniteType)
    (hf : IsWeylInvariant hD.toRootPairing G.formalCharacter) (w : D.weylGroup) (y : Y) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k ((w : Y ≃ₗ[ℤ] Y) y))) =
      LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k y)) := by
  rw [h.trace_specializedK, h.trace_specializedK, hD.mapDomain_pairing_weylGroup hf]

section Hopf

open BialgebraModule

variable [IsIntegralFormTensorSeparated D k]

local notation "𝒰" => IntegralFormBaseChange D k

/-- **The character is multiplicative on tensor products** of finite-dimensional type-1 modules:
`ch (M ⊗ N) = ch M * ch N`, for the action of `U_k` on `M ⊗ N` through the coproduct and any grading
of `M ⊗ N` that satisfies the weight laws. -/
theorem SatisfiesWeightLaws.formalCharacter_tensor (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece)
    {J : InternalGrading k (Tensor k 𝒰 M N) X}
    (hJ : SatisfiesWeightLaws D _ J.piece) :
    J.formalCharacter = G.formalCharacter * H.formalCharacter := by
  rw [hJ.formalCharacter_congr (hG.tensorProduct hH) (LinearEquiv.refl _ _),
    InternalGrading.formalCharacter_map, InternalGrading.formalCharacter_tensorProduct]

/-- **The character of the trivial module is `1`**, for any grading of it that satisfies the weight
laws: the trivial module is one-dimensional, of weight `0`. -/
theorem SatisfiesWeightLaws.formalCharacter_trivial {J : InternalGrading k (Trivial k 𝒰) X}
    (hJ : SatisfiesWeightLaws D _ J.piece) : J.formalCharacter = 1 := by
  rw [hJ.formalCharacter_congr satisfiesWeightLaws_trivial (LinearEquiv.refl _ _),
    InternalGrading.formalCharacter_concentrated, (trivialEquiv k 𝒰).finrank_eq,
    Module.finrank_self, Nat.cast_one, one_def]

/-- **The character of the dual** of a finite-dimensional type-1 module, with the action of `U_k`
through the antipode, is obtained from `ch M` by `[μ] ↦ [-μ]`, for any grading of the dual that
satisfies the weight laws. -/
theorem SatisfiesWeightLaws.formalCharacter_dual (hG : SatisfiesWeightLaws D M G.piece)
    {J : InternalGrading k (Dual k 𝒰 M) X} (hJ : SatisfiesWeightLaws D _ J.piece) :
    J.formalCharacter = G.formalCharacter.mapDomain Neg.neg := by
  rw [hJ.formalCharacter_congr (hG.dual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot))
    (LinearEquiv.refl _ _), InternalGrading.formalCharacter_map,
    InternalGrading.formalCharacter_dual]

/-- **The character of the dual** of a finite-dimensional type-1 module, with the action of `U_k`
through the inverse of the antipode, is obtained from `ch M` by `[μ] ↦ [-μ]`, for any grading of
the dual that satisfies the weight laws. -/
theorem SatisfiesWeightLaws.formalCharacter_leftDual (hG : SatisfiesWeightLaws D M G.piece)
    (hS : Function.Bijective (HopfAlgebra.antipode k : 𝒰 →ₗ[k] 𝒰))
    {J : InternalGrading k (LeftDual k 𝒰 M hS) X} (hJ : SatisfiesWeightLaws D _ J.piece) :
    J.formalCharacter = G.formalCharacter.mapDomain Neg.neg := by
  rw [hJ.formalCharacter_congr (hG.leftDual (G.finite_dualPiece_ne_bot G.finite_piece_ne_bot) hS)
    (LinearEquiv.refl _ _), InternalGrading.formalCharacter_map,
    InternalGrading.formalCharacter_dual]

end Hopf

end QuantizedEnvelopingAlgebra

end TauCeti
