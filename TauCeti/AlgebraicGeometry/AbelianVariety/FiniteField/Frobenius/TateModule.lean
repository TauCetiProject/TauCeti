/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FiniteField.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Galois
import TauCeti.AlgebraicGeometry.Frobenius.FieldPoints

/-!
# Arithmetic Frobenius on the Tate module of an abelian variety

On points over the separable closure, the Frobenius endomorphism has the same action as the
arithmetic Frobenius field automorphism. The comparison holds at every torsion level and hence on
the integral Tate module.

## References

* J. S. Milne, *Abelian Varieties*, Chapter II, §1.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Over

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [Fintype K] (A : AbelianVariety K)

/-- Postcomposition by the Frobenius endomorphism on separable-closure points agrees with
the arithmetic Frobenius Galois action. -/
theorem comp_toOverHom_frobenius (x : A.geometricPoints) :
    x.toMul ≫ Hom.toOverHom A.frobenius.toHom =
      FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K) • x.toMul := by
  let : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  let a := Nat.log (ringChar K) (Nat.card K)
  have ha : Nat.card K = ringChar K ^ a := FiniteField.natCard_eq_ringChar_pow_log K
  have hSpec := Scheme.qPowerFrobeniusOver_pow_left_eq_SpecMap K a ha
    (SeparableClosure K) 1
  simp only [pow_one] at hSpec
  have hF : (Hom.toOverHom A.frobenius.toHom).left =
      Scheme.qPowerFrobenius K A.toOver.hom a ha := toSchemeHom_frobenius A
  apply Over.OverMorphism.ext
  rw [Over.comp_left, hF, Over.pointGaloisAction_smul_left, ← hSpec,
    Scheme.qPowerFrobeniusOver_left]
  exact (Scheme.qPowerFrobenius_naturality K _ _ x.toMul.left a ha).symm

/-- The endomorphism induced by Frobenius on the integral Tate module is the action of
arithmetic Frobenius in the absolute Galois representation. -/
theorem tateMap_frobenius (ℓ : ℕ) [Fact ℓ.Prime] :
    tateMap ℓ A.frobenius.toHom =
      A.tateModuleGaloisRepresentation ℓ
        (FiniteField.frobeniusAlgEquivOfAlgebraic K (SeparableClosure K)) := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  apply Additive.toMul.injective
  simpa only [coe_proj_tateMap, coe_proj_tateModuleGaloisRepresentation] using
    A.comp_toOverHom_frobenius (TateModule.proj n x : A.geometricPoints)

end TauCeti.AlgebraicGeometry.AbelianVariety
