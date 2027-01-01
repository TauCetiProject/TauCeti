/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf.FiniteType
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Spherical
public import
  TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.FiniteType
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Character

/-!
# Weyl modules as objects of `Rep_q(G)`

Let `Rep_q(G)` be the category of finite-dimensional type-1 modules over the specialized integral
form `U_k`, over a field `k` and at any `q ∈ kˣ`. A finite-dimensional Weyl module `Δ(λ)` is an
object of it. In finite type every `Δ(λ)` is finite-dimensional (`finite_weylModule`).

Suppose that the Cartan datum is of finite type and that `λ` is dominant. Then `U_k` is a Hopf
algebra (`CartanDatum.IsFiniteType.isIntegralFormTensorSeparated`), and the quantum dimension of
`Δ(λ)`, for the pivotal structure of the coweight `2ρ`, is the value `d_λ(q)` of the quantum Weyl
dimension. So are its left and right dimensions. The condition on `k` is that the kernel of
`ℤ[v, v⁻¹] → k` is not a maximal ideal. It holds in characteristic zero at every `q ∈ kˣ`, roots of
unity included (`RingHom.not_isMaximal_ker_algebraMap_of_charZero`), and in characteristic `p` if
`q` is not a root of unity. The remaining fields are those of characteristic `p` with `q` a root of
unity. There the character of `Δ(λ)` is not computed in this library.

For `λ` not dominant, `Δ(λ) = 0`, while `d_λ(q)` can be nonzero.

## Main definitions and results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat`:

* `weylObject`: the object `Δ(λ)` of `Rep_q(G)`.
* `formalCharacter_grading_weylObject`: its character is that of the module `Δ(λ)`.
* `quantumDim_weylObject`, `leftDim_weylObject`, `rightDim_weylObject`: its dimensions are `d_λ(q)`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104 (1991),
  1--59: §1.20 and Proposition 1.22.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.simpleObject` and
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.simpleObjectEquiv`, in the file
  `IntegralForm/TypeOne/Simple.lean` of this library: the construction of the object `L(λ)`, which
  `weylObject` and `weylObjectEquiv` follow.
-/

public noncomputable section

open CategoryTheory MonoidalCategory LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] (D : CartanDatum ι X Y) (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]

section Object

variable (lam : X) [Module.Finite k (weylModule D k lam)]

/-- **The object `Δ(λ)` of `Rep_q(G)`**, when `Δ(λ)` is finite-dimensional, for instance in finite
type. Its carrier is a copy of `Δ(λ)` in the universe of `k`. -/
def weylObject : TypeOneModuleCat D k :=
  ⟨FiniteHopfModuleCat.ofShrink k (IntegralFormBaseChange D k) (weylModule D k lam),
    satisfiesWeightLaws_weylModule.isTypeOne.of_linearEquiv
      (FiniteHopfModuleCat.ofShrinkEquiv k (IntegralFormBaseChange D k) (weylModule D k lam)).symm⟩

/-- The underlying module of the object `Δ(λ)` is the module `Δ(λ)`. -/
def weylObjectEquiv :
    (weylObject D k lam).obj ≃ₗ[IntegralFormBaseChange D k] weylModule D k lam :=
  FiniteHopfModuleCat.ofShrinkEquiv k (IntegralFormBaseChange D k) (weylModule D k lam)

/-- The character of the object `Δ(λ)` is the character of the module `Δ(λ)`. -/
@[simp]
theorem formalCharacter_grading_weylObject :
    (weylObject D k lam).grading.formalCharacter = (weylModuleGrading D k lam).formalCharacter :=
  (weylObject D k lam).satisfiesWeightLaws_grading.formalCharacter_congr
    satisfiesWeightLaws_weylModule (weylObjectEquiv D k lam)

end Object

variable {D k} [Fintype ι] {lam : X}

/-- **The quantum dimension of `Δ(λ)` is the quantum Weyl dimension `d_λ(q)`**, for a datum of
finite type, `λ` dominant and the pivotal structure of the coweight `2ρ`, if the kernel of
`ℤ[v, v⁻¹] → k` is not a maximal ideal. In characteristic zero this holds at every `q ∈ kˣ`, roots
of unity included (`RingHom.not_isMaximal_ker_algebraMap_of_charZero`). -/
theorem quantumDim_weylObject (hD : D.IsFiniteType) (hlam : D.IsDominant lam)
    (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) {d : hD.toRealisation.idx → ℕ}
    (hd : hD.toRootPairing.IsSymmetrizer d) (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    haveI := hD.isIntegralFormTensorSeparated k
    haveI := finite_weylModule k hD lam
    letI := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
    haveI := sphericalCategory_of_isFiniteType k hD
    quantumDim (weylObject D k lam) =
      algebraMap ℤ[T;T⁻¹] k (hD.toRootPairing.qWeylDimension hD.base d lam) •
        𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  have := hD.isIntegralFormTensorSeparated k
  have := finite_weylModule k hD lam
  exact quantumDim_eq_smul_qWeylDimension hD hd hs _
    ((formalCharacter_grading_weylObject D k lam).trans
      (formalCharacter_weylModuleGrading hD hlam hk))

/-- **The left dimension of `Δ(λ)` is the quantum Weyl dimension `d_λ(q)`**, under the hypotheses of
`quantumDim_weylObject`. -/
theorem leftDim_weylObject (hD : D.IsFiniteType) (hlam : D.IsDominant lam)
    (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) {d : hD.toRealisation.idx → ℕ}
    (hd : hD.toRootPairing.IsSymmetrizer d) (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    haveI := hD.isIntegralFormTensorSeparated k
    haveI := finite_weylModule k hD lam
    letI := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
    leftDim (weylObject D k lam) =
      algebraMap ℤ[T;T⁻¹] k (hD.toRootPairing.qWeylDimension hD.base d lam) •
        𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  have := hD.isIntegralFormTensorSeparated k
  have := finite_weylModule k hD lam
  let := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
  have := sphericalCategory_of_isFiniteType k hD
  rw [← quantumDim_eq_leftDim, quantumDim_weylObject hD hlam hk hd hs]

/-- **The right dimension of `Δ(λ)` is the quantum Weyl dimension `d_λ(q)`**, under the hypotheses
of `quantumDim_weylObject`. -/
theorem rightDim_weylObject (hD : D.IsFiniteType) (hlam : D.IsDominant lam)
    (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) {d : hD.toRealisation.idx → ℕ}
    (hd : hD.toRootPairing.IsSymmetrizer d) (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    haveI := hD.isIntegralFormTensorSeparated k
    haveI := finite_weylModule k hD lam
    letI := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
    rightDim (weylObject D k lam) =
      algebraMap ℤ[T;T⁻¹] k (hD.toRootPairing.qWeylDimension hD.base d lam) •
        𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  have := hD.isIntegralFormTensorSeparated k
  have := finite_weylModule k hD lam
  let := pivotalCategory k hD.isTwoRho_twoRho.pairing_root
  have := sphericalCategory_of_isFiniteType k hD
  rw [← quantumDim_eq_rightDim, quantumDim_weylObject hD hlam hk hd hs]

end TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat
