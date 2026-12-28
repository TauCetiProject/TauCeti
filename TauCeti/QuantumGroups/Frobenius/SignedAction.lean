/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre.SignedAction
public import TauCeti.QuantumGroups.Frobenius.Contraction
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.SignedAction

/-!
# The Frobenius contraction as an action of the Chevalley generators up to signs

Let `k` be a field with a parameter `ζ`, and `D` a Cartan datum. If `ζ²` has order `L ≥ 1`, then
`ζᵢ* = ζ^(dᵢ ℓᵢ²)` is a sign for every `i`, by
`TauCeti.CartanDatum.exists_pow_modifiedDatum_symmetrizer_eq`. The operators `Eᵢ^(ℓᵢ)` and
`Fᵢ^(ℓᵢ)` on the contraction of a type-1 module satisfy the relations between the Chevalley
generators `eᵢ` and `fⱼ` of the modified datum `D*` up to the signs `ζᵢ*`, in the sense of
`TauCeti.IsSignedChevalleyAction`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isSignedChevalleyAction_contraction`: these relations.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35, for the modified datum and the quantum Frobenius map.
* M. Gros, M. Kaneda, *Un scindage du morphisme de Frobenius quantique*, arXiv:1302.2437v2, §6, for
  the contraction.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X}

/-- **The contraction of a type-1 module.** Let `ζ²` have order `L ≥ 1`, and let `σᵢ` be the sign
`ζᵢ* = ζ^(dᵢ ℓᵢ²)`. The operators `Eᵢ^(ℓᵢ)` and `Fᵢ^(ℓᵢ)` satisfy the relations between the
Chevalley generators `eᵢ` and `fⱼ` of the modified datum up to the signs `σᵢ`. -/
theorem isSignedChevalleyAction_contraction {L : ℕ} (hL : 0 < L)
    (h : SatisfiesWeightLaws D M G.piece) (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    {σ : ι → ℤˣ}
    (hσ : ∀ i, laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = ((σ i : ℤ) : k)) :
    IsSignedChevalleyAction (D.modifiedDatum L hL).root
      (fun i => ((D.modifiedDatum L hL).pairing.flip
        ((D.modifiedDatum L hL).coroot i)).toAddMonoidHom) σ
      (contractionGrading D L G) (fun i => contractionE L h i 1) fun i => contractionF L h i 1 where
  isHomogeneous_e i := LinearMap.isHomogeneous_def.2 fun ν x hx => by
    simpa [D.modifiedDatum_root] using contractionE_mem_piece h i 1 hx
  isHomogeneous_f i := LinearMap.isHomogeneous_def.2 fun ν x hx => by
    simpa [D.modifiedDatum_root, sub_eq_add_neg] using contractionF_mem_piece h i 1 hx
  e_f_of_ne hij x := LinearMap.congr_fun (commute_contractionE_contractionF h hij 1 1).eq x
  e_f_self {ν x} hx i := by
    rw [contractionE_contractionF_apply h hL hζ hx, min_self,
      sum_range_two_laurentEval_smul (by simpa using hσ i)]
    simp

end TauCeti.QuantizedEnvelopingAlgebra
