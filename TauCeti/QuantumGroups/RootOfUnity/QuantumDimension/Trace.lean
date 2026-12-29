/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

open LaurentPolynomial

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

end CartanDatum.IsFiniteType

namespace QuantizedEnvelopingAlgebra.SatisfiesWeightLaws

variable [DecidableEq X] {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] [FiniteDimensional k M]
  {G : InternalGrading k M X} (h : SatisfiesWeightLaws D M G.piece)

include h

variable [Fintype ι] (hD : D.IsFiniteType)

/-- The pivotal element and its inverse have the same trace on a type-1 module with
Weyl-invariant character. -/
theorem trace_specializedK_neg_twoRho (hf : IsWeylInvariant hD.toRootPairing G.formalCharacter) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k (-hD.twoRho))) =
      LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k hD.twoRho)) := by
  rw [← hD.longestElement_twoRho, h.trace_specializedK_weylGroup hD hf]

/-- On a type-1 module of Weyl character `χ(λ)`, the trace of `K_(2ρ)` is `d_λ(q)`. -/
theorem trace_specializedK_twoRho_eq_qWeylDimension {d : hD.toRealisation.idx → ℕ}
    (hd : hD.toRootPairing.IsSymmetrizer d) (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i)
    {lam : X} (hχ : G.formalCharacter = hD.toRootPairing.weylCharacter hD.base lam) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k hD.twoRho)) =
      algebraMap ℤ[T;T⁻¹] k (hD.toRootPairing.qWeylDimension hD.base d lam) := by
  rw [h.trace_specializedK, RootPairing.qWeylDimension_def, hD.twoRhoPairing_eq hd hs, hχ]

end QuantizedEnvelopingAlgebra.SatisfiesWeightLaws

end TauCeti
