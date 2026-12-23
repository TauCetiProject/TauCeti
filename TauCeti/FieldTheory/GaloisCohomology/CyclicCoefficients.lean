/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Bockstein.CharacterCarry

/-!
# The Brauer class of the connecting class of a character

Let `K` be a field, `n ≥ 1`, and `ζ ∈ K` a primitive `n`-th root of unity. Let `G_K` act trivially
on `ℤ/n`. The equivariant map `ℤ/n → (Kˢ)ˣ`, `k ↦ ζ ^ k` (`IsPrimitiveRoot.zmodCoeffToUnits`),
identifies `H²(G_K, ℤ/n)` with the `n`-torsion of the cohomological Brauer group
`H²(G_K, (Kˢ)ˣ)` (`IsPrimitiveRoot.h2ZModEquivTorsionBy`).

Under this identification the connecting class `δχ ∈ H²(G_K, ℤ/n)` of a character
`χ : G_K → ℚ/ℤ`, for the sequence `0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0`, is the class of the carry cocycle
`(g, h) ↦ ζ ^ (χ'(g) + χ'(h) - χ'(gh))`, with sign `+1`. This is the Brauer class `ζ ∪ δχ` whose
local invariants class field theory computes. So a Brauer class killed by `n` can be compared with
the connecting classes of characters by means of local invariants.

## Main results

* `IsPrimitiveRoot.explicitCoeff2_zmodCoeffToUnits_explicitDelta1_characterCocycle`: the image of
  `δχ` is the carry class of `χ` and `ζ`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, §1 and §2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1).
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

universe u v

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n)
  [DistribMulAction (AbsoluteGaloisGroup K) (ZMod n)]
  [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n)]
  (hZ : ∀ (g : AbsoluteGaloisGroup K) (x : ZMod n), g • x = x)
  {C : Type v} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction (AbsoluteGaloisGroup K) C] [ContinuousSMul (AbsoluteGaloisGroup K) C]
  (e : C ≃+ AddCircle (1 : ℚ)) (hC : ∀ (g : AbsoluteGaloisGroup K) (x : C), g • x = x)

/-- **The Brauer class of the connecting class of a character.** Let `ζ ∈ K` be a primitive `n`-th
root of unity and `χ : G_K → ℚ/ℤ` a character with open kernel. The coefficient map `k ↦ ζ ^ k`
sends the image of `χ` under the connecting map `H¹(G_K, ℚ/ℤ) → H²(G_K, ℤ/n)` of
`0 → ℤ/n → ℚ/ℤ → ℚ/ℤ → 0` to the class of the carry cocycle of `χ` and `ζ`. -/
theorem _root_.IsPrimitiveRoot.explicitCoeff2_zmodCoeffToUnits_explicitDelta1_characterCocycle
    (χ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) :
    explicitCoeff2 _ _ (hζ.zmodCoeffToUnits hZ) continuous_of_discreteTopology
        ((zmodRatCircleShortExact (AbsoluteGaloisGroup K) C e n hZ hC).explicitDelta1
          (characterCocycle e hC χ hχ : H1 (AbsoluteGaloisGroup K) C)) =
      (characterCarryCocycle χ hχ (baseUnitsEquivInvariants K (.ofMul ζ)) :
        H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) := by
  -- the coefficient map sends the invariant `1` to the invariant `ζ`
  have h : explicitCoeff0 (AbsoluteGaloisGroup K) (ZMod n) (hζ.zmodCoeffToUnits hZ)
      ⟨1, (FixedPoints.mem_addSubgroup (AbsoluteGaloisGroup K) (ZMod n) 1).2 fun g ↦ hZ g 1⟩ =
        baseUnitsEquivInvariants K (.ofMul ζ) :=
    Subtype.ext <| (coe_explicitCoeff0 _ _ _ _).trans <| Additive.toMul.injective <|
      (hζ.toMul_zmodCoeffToUnits_one hZ).trans
        (toMul_coe_baseUnitsEquivInvariants K (.ofMul ζ)).symm
  exact (congrArg (explicitCoeff2 _ _ (hζ.zmodCoeffToUnits hZ) continuous_of_discreteTopology)
    (explicitDelta1_zmodRatCircleShortExact_characterCocycle e hZ hC χ hχ)).trans <|
    (explicitCoeff2_characterCarryCocycle _ _ χ hχ _).trans <|
      congrArg (fun a : H0 (AbsoluteGaloisGroup K) (UnitsCoeff K) ↦
        (characterCarryCocycle χ hχ a : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))) h

end TauCeti
