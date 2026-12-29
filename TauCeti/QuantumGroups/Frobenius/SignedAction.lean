/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre.Signed.Action
public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.QuantumGroups.Frobenius.Contraction
import TauCeti.Algebra.Lie.Presentation.Serre.Signed.SerreSystem
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.SignedAction

/-!
# The Frobenius contraction as an action of the Chevalley generators up to signs

Let `k` be a field with a parameter `ζ`, and `D` a Cartan datum. If `ζ²` has order `L ≥ 1`, then
`ζᵢ* = ζ^(dᵢ ℓᵢ²)` is a sign for every `i`, by
`TauCeti.CartanDatum.exists_pow_modifiedDatum_symmetrizer_eq`. The operators `Eᵢ^(ℓᵢ)` and
`Fᵢ^(ℓᵢ)` on the contraction of a type-1 module satisfy the relations between the Chevalley
generators `eᵢ` and `fⱼ` of the modified datum `D*` up to the signs `ζᵢ*`, in the sense of
`TauCeti.IsSignedChevalleyAction`.

If `L` is odd and `ζ` itself has order `L`, all these signs are `1`. In characteristic zero, if the
contraction is finite-dimensional, the operators and their commutators are then a Serre system for
the Cartan matrix of `D*`, so that the Lie algebra of this matrix acts on the contraction. The
module itself may be infinite-dimensional.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isSignedChevalleyAction_contraction`: these relations.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_isSerreSystem_contraction`: the Serre system for
  odd `L`, in characteristic zero and for a finite-dimensional contraction.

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

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The contraction as a module over a classical Lie algebra.** Let `k` have characteristic zero,
let `ζ` have odd order `L`, and let the contraction of the type-1 module `M` be finite-dimensional.
Then the operators `Eᵢ^(ℓᵢ)` and `Fᵢ^(ℓᵢ)` on the contraction are part of a Serre system for the
Cartan matrix of the modified datum `D*`, in which `Hᵢ` is multiplication by `⟨ν, hᵢ*⟩` on the piece
of weight `ν`. -/
theorem exists_isSerreSystem_contraction [CharZero k] {L : ℕ}
    [FiniteDimensional k (contraction D L G)] (hL : Odd L)
    (h : SatisfiesWeightLaws D M G.piece) (hζ : IsPrimitiveRoot (laurentParameter k) L) :
    ∃ H : ι → Module.End k (contraction D L G),
      IsSerreSystem k (D.modifiedDatum L hL.pos).cartan H (fun i => contractionE L h i 1)
        (fun i => contractionF L h i 1) ∧
      ∀ i ν, ∀ x ∈ (contractionGrading D L G).piece ν, H i x =
        (D.modifiedDatum L hL.pos).pairing ν ((D.modifiedDatum L hL.pos).coroot i) • x := by
  -- The signs `ζᵢ*` are `1`.
  have hσ (i : ι) : laurentParameter k ^ (D.modifiedDatum L hL.pos).symmetrizer i =
      (((1 : ℤˣ) : ℤ) : k) := by
    simpa only [D.toSymmetrizableDatum.frobeniusTarget_eq_pow_modifiedDatum_symmetrizer _ L hL.pos,
      ← D.toSymmetrizableDatum_modifiedDatum, CartanDatum.toSymmetrizableDatum_symmetrizer,
      Units.val_one, Int.cast_one] using
      D.toSymmetrizableDatum.frobeniusTarget_eq_one_of_pow_eq_one hζ.pow_eq_one i
  obtain ⟨H, hS, hH⟩ := (isSignedChevalleyAction_contraction hL.pos h
    (hζ.pow_of_coprime 2 (Nat.coprime_two_left.2 hL)) hσ).exists_isSerreSystem
      (C := (D.modifiedDatum L hL.pos).cartan) (e := fun _ _ => 1) (h := fun _ _ => 1)
      (fun i => CartanDatum.cartan_apply_self _ i)
      (fun i j => (D.modifiedDatum L hL.pos).pairing_root_coroot i j) (by simp)
      (fun i μ => by simp)
  have h1 (T : Module.End k (contraction D L G)) :
      (contractionGrading D L G).signTwist (fun _ => 1) T = T := InternalGrading.signTwist_one _ T
  simp only [h1] at hS
  exact ⟨H, hS, hH⟩

end TauCeti.QuantizedEnvelopingAlgebra
