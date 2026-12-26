/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.TwoRho
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Character
public import TauCeti.QuantumGroups.RootOfUnity.QuantumDimension

/-!
# Toral traces and the quantum Weyl dimension

On a type-1 module the trace of `K_y` is the specialization of the formal character at
`e^μ ↦ q^⟨μ,y⟩`. When the character is Weyl invariant, this trace is constant on the
Weyl orbit of the coweight `y`. In particular the two traces for the pivotal element
`K_(-2ρ)` and its inverse agree. These are the linear traces occurring in
`FiniteHopfModuleCat.rightDim_eq_smul` and `FiniteHopfModuleCat.leftDim_eq_smul`.

For the Weyl character the common value is the specialization of
`RootPairing.qWeylDimension`. Computing in Laurent polynomials before specializing
allows any parameter, including those at which the Weyl denominator vanishes.
-/

public section

open AddMonoidAlgebra LaurentPolynomial

namespace TauCeti

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  [DecidableEq ι]

namespace CartanDatum.IsFiniteType

variable [Fintype ι] (hD : D.IsFiniteType)

/-- The exponent functional of the quantum Weyl dimension is pairing with the canonical
coweight representing `2ρ`. -/
theorem twoRhoPairing_eq {d : hD.toRealisation.idx → ℕ} (hd : hD.toRootPairing.IsSymmetrizer d)
    (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    hD.toRootPairing.twoRhoPairing hD.base d = D.pairing.flip hD.twoRho := by
  ext x
  rw [RootPairing.twoRhoPairing_apply, hD.twoRho_eq_sum hd hs]
  simp [RootPairing.coroot']

/-- Specializing a Weyl-invariant character along a coweight depends only on its Weyl orbit. -/
theorem mapDomain_pairing_weylGroup {f : AddMonoidAlgebra ℤ X}
    (hf : IsWeylInvariant hD.toRootPairing f) (w : D.weylGroup) (y : Y) :
    mapDomain (D.pairing.flip ((w : Y ≃ₗ[ℤ] Y) y)) f = mapDomain (D.pairing.flip y) f := by
  have hw := FixedPoints.mem_subring.mp hf (hD.weylGroupEquiv w)
  rw [comapSMul_eq_mapDomain] at hw
  conv_lhs => rw [← hw, mapDomain_mapDomain]
  refine congrArg (mapDomain · f) (funext fun x => ?_)
  rw [Function.comp_apply, hD.weylGroupEquiv_smul, LinearMap.flip_apply,
    D.pairing_weightAction, LinearMap.flip_apply]

end CartanDatum.IsFiniteType

namespace QuantizedEnvelopingAlgebra.SatisfiesWeightLaws

variable [DecidableEq X] {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] [FiniteDimensional k M]
  {G : InternalGrading k M X} (h : SatisfiesWeightLaws D M G.piece)

include h

/-- **Toral trace formula.** The trace of `K_y` is the evaluation of the character
at `e^μ ↦ q^⟨μ,y⟩` over every field and for every specialization. -/
theorem trace_specializedK (y : Y) :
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

variable [Fintype ι] (hD : D.IsFiniteType)

/-- The pivotal element and its inverse have the same trace on a type-1 module with
Weyl-invariant character. -/
theorem trace_specializedK_neg_twoRho (hf : IsWeylInvariant hD.toRootPairing G.formalCharacter) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k (-hD.twoRho))) =
      LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k hD.twoRho)) := by
  rw [h.trace_specializedK, h.trace_specializedK, ← hD.longestElement_twoRho,
    hD.mapDomain_pairing_weylGroup hf]

/-- On a type-1 module of Weyl character `χ(λ)`, the trace of `K_(2ρ)` is `d_λ(q)`. -/
theorem trace_specializedK_twoRho_eq_qWeylDimension {d : hD.toRealisation.idx → ℕ}
    (hd : hD.toRootPairing.IsSymmetrizer d) (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i)
    {lam : X} (hχ : G.formalCharacter = hD.toRootPairing.weylCharacter hD.base lam) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k hD.twoRho)) =
      algebraMap ℤ[T;T⁻¹] k (hD.toRootPairing.qWeylDimension hD.base d lam) := by
  rw [h.trace_specializedK, RootPairing.qWeylDimension_def, hD.twoRhoPairing_eq hd hs, hχ]

end QuantizedEnvelopingAlgebra.SatisfiesWeightLaws

end TauCeti
