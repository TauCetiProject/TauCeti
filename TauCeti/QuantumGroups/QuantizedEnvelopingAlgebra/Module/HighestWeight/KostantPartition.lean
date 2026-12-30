/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Verma.Symmetry

import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dot.Denominator
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.DotAction
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.KostantPartition.WeylCharacter
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.CharacterFormula

/-!
# The weight multiplicities of quantum Verma modules in finite type

Let `D` be a Cartan datum of finite type, let `q` be a generic parameter in a field of any
characteristic, and let `p` be the Kostant partition function: `p(ξ)` is the number of ways of
writing `ξ` as a sum of positive roots with multiplicity. This file proves that the weight space of
weight `μ` of the Verma module `M(λ)` over the quantized enveloping algebra has dimension
`p(λ - μ)`, as for the classical Verma module, and that the component of degree `γ` of Lusztig's
algebra `f` has dimension `p(∑ᵢ γᵢ αᵢ)`.

Both sides satisfy the denominator identity: `∑_w (-1)^ℓ(w) p(w ∘ 0 + ξ)` is `1` for `ξ = 0` and `0`
otherwise. A function supported on sums of simple roots is determined by these sums
(`TauCeti.CartanDatum.eq_of_finsum_dotAction_eq`). The proof uses no basis of `f` of
Poincaré--Birkhoff--Witt type; the ordered monomials in root vectors of degree `γ` are counted by
the same number.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.vermaMultiplicity_eq_kostantPartition`,
  `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_vermaModule_eq_kostantPartition`: the
  weight multiplicities of Verma modules.
* `TauCeti.QuantizedEnvelopingAlgebra.finrank_halfGradedPiece_eq_kostantPartition`: the dimensions
  of the graded components of `f`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 33.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §24.1.
-/

public section

open _root_.Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y] [Field K]
  {D : CartanDatum ι X Y} {q : K}

/-- The Kostant partition function is supported on the sums of simple roots. -/
private theorem exists_degreeWeight_eq_of_kostantPartition_ne_zero (hD : D.IsFiniteType) {ξ : X}
    (h : kostantPartition hD.toRootPairing hD.base ξ ≠ 0) :
    ∃ γ : ι →₀ ℕ, D.degreeWeight γ = ξ := by
  obtain ⟨c, hc⟩ := (kostantPartition_pos_iff _ _ _).mp (Nat.pos_of_ne_zero h)
  rw [← D.mem_closure_range_root_iff, hD.closure_range_root_eq_posRootCone,
    ← ((isKostantPartition_iff _ _ _ _).mp hc).2]
  exact sum_mem fun i hi => nsmul_mem
    ((mem_posRoots_iff_root_mem_posRootCone ..).mp ((mem_posRootsFinset ..).mp hi)) _

/-- **The multiplicities `dim M(0)_(-ξ)` are the values of the Kostant partition function**, for a
datum of finite type and `q` generic. -/
theorem vermaMultiplicity_eq_kostantPartition (hD : D.IsFiniteType)
    (hq : IsGenericQuantumParameter q) (ξ : X) :
    vermaMultiplicity D q ξ = kostantPartition hD.toRootPairing hD.base ξ := by
  classical
  have := hD.finite_weylGroup
  let _ := Fintype.ofFinite D.weylGroup
  let _ : Fintype hD.toRootPairing.weylGroup := Fintype.ofEquiv _ hD.weylGroupEquiv.toEquiv
  have h := D.eq_of_finsum_dotAction_eq (p := fun ξ => (vermaMultiplicity D q ξ : ℤ))
    (p' := fun ξ => (kostantPartition hD.toRootPairing hD.base ξ : ℤ))
    (fun ξ h => exists_degreeWeight_eq_of_vermaMultiplicity_ne_zero hq (Nat.cast_ne_zero.mp h))
    (fun ξ h => exists_degreeWeight_eq_of_kostantPartition_ne_zero hD (Nat.cast_ne_zero.mp h))
    fun ξ => by
      have hk := hD.finsum_neg_one_pow_length_smul_dotAction
        (fun η => (kostantPartition hD.toRootPairing hD.base (η + ξ) : ℤ)) 0
      simp only [smul_eq_mul, RootPairing.latticeDotAction_def, smul_zero, zero_sub,
        neg_add_eq_sub] at hk ⊢
      refine (finsum_weylGroup_vermaMultiplicity hq ξ).trans (Eq.trans ?_
        (hk.trans (RootPairing.sum_weylSign_mul_kostantPartition _ _ ξ)).symm)
      congr
  exact Nat.cast_injective (congrFun h ξ)

/-- **The weight multiplicities of a quantum Verma module are given by the Kostant partition
function**: `dim M(λ)_μ` is the number of ways of writing `λ - μ` as a sum of positive roots with
multiplicity, for a datum of finite type and `q` generic. -/
theorem finrank_weightSpace_vermaModule_eq_kostantPartition (hD : D.IsFiniteType)
    (hq : IsGenericQuantumParameter q) (lam mu : X) :
    finrank K (weightSpace D q (VermaModule D q lam) mu) =
      kostantPartition hD.toRootPairing hD.base (lam - mu) := by
  rw [VermaModule.finrank_weightSpace_eq_vermaMultiplicity hq.ne_zero,
    vermaMultiplicity_eq_kostantPartition hD hq]

/-- **The dimensions of the graded components of Lusztig's algebra `f`**: the component of degree
`γ` has dimension the number of ways of writing `∑ᵢ γᵢ αᵢ` as a sum of positive roots with
multiplicity, for a datum of finite type and `q` generic. -/
theorem finrank_halfGradedPiece_eq_kostantPartition (hD : D.IsFiniteType)
    (hq : IsGenericQuantumParameter q) (γ : ι →₀ ℕ) :
    finrank K (halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ) =
      kostantPartition hD.toRootPairing hD.base (D.degreeWeight γ) := by
  rw [← vermaMultiplicity_degreeWeight hq, vermaMultiplicity_eq_kostantPartition hD hq]

end TauCeti.QuantizedEnvelopingAlgebra
