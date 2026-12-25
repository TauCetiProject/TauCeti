/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.TateShafarevich
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange

/-!
# Restriction of roots-of-unity classes and splitting of Brauer classes

A class in `H²(G_K, μₙ)` has an image in the Brauer group of `K` (`h2MuToBr`). If the class
restricts to zero over an extension `L` of `K`, then `L` splits this Brauer class. Here the
restriction is Mathlib's `ContinuousCohomology.resMap` along
`Field.absoluteGaloisGroup.map (algebraMap K L)`, the map in the definition of
`ContinuousCohomology.tateShafarevich`.

## Main results

* `TauCeti.ClassFieldTheory.brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero`: vanishing of the
  restriction to `L` implies that `L` splits the Brauer class.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §6.3 and §8.6.
-/

public section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

open ContCohomology

universe u

/-- Let `y` be a class of `H²(Gal(Kˢ/K), μₙ)` whose image in `H²(G_K, μₙ)` restricts to zero
over an extension `L` of `K`. Then `L` splits the Brauer class of `y`. The restriction is that of
`μₙ` as a representation over any ring `R` of scalars. -/
theorem brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero {K L : Type u} [Field K] [Field L]
    [Algebra K L] {n : ℕ} {R : Type*} [Ring R] [TopologicalSpace R] [Module R (KummerCoeff K n)]
    [SMulCommClass (AbsoluteGaloisGroup K) R (KummerCoeff K n)] [ContinuousSMul R (KummerCoeff K n)]
    {y : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n)}
    (hy : (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 2).hom (galRepOfModuleH2Equiv R K (KummerCoeff K n) y) = 0) :
    brBaseChange K L (h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n) y)) = 0 := by
  obtain ⟨τ⟩ : Nonempty (SeparableClosure K →ₐ[K] SeparableClosure L) := ⟨IsSepClosed.lift⟩
  have hlocal : explicitMap2 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
      (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ) y = 0 :=
    explicitMap2_absoluteGaloisGroupMap_eq_zero_of_resMap_eq_zero R τ (kummerCoeffBaseChange n τ)
      (kummerCoeffBaseChange_smul n τ) hy
  rw [brBaseChange_h2MuToBr_galRepOfModuleH2Equiv n τ, hlocal, map_zero, map_zero]

end TauCeti.ClassFieldTheory
