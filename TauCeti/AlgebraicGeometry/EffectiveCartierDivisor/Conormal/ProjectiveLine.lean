/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Conormal powers along the projective line

Let `ι : D ⟶ X` be an effective Cartier divisor cut out by the ideal sheaf `I`. If the conormal
bundle `ι^* I` pulls back to `𝒪(1)` along a morphism `ℙ¹_κ ⟶ D`, then `ι^* Iⁿ` pulls back to
`𝒪(n)` (`IsEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf`).

## References

* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Conormal.lean`.
-/

public section

open CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- Let `ι` be the inclusion of an effective Cartier divisor with ideal sheaf `I`.
If the conormal bundle pulls back to `𝒪(1)` along `e : ℙ¹_κ ⟶ E`, then `ι^* Iʲ` pulls back
along `e` to the twisting sheaf `𝒪(j)`. -/
theorem IsEffectiveCartier.nonempty_iso_pullback_pow_twistingSheaf
    (hI : I.IsEffectiveCartier) {κ : Type u} [Field κ] (e : projectiveLine κ ⟶ I.subscheme)
    (ha : Nonempty (((InvertibleSheaf.pullback (e ≫ I.subschemeι)).obj
      hI.toInvertibleSheaf).obj ≅ Proj.twistingSheaf
        (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) 1)) (j : ℕ) :
    Nonempty ((pullback e).obj ((pullback I.subschemeι).obj (I ^ j).sheaf) ≅
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) j) := by
  let f := e ≫ I.subschemeι
  let conormal := (InvertibleSheaf.pullback f).obj hI.toInvertibleSheaf
  let L := (InvertibleSheaf.pullback f).obj (isEffectiveCartier_pow hI j).toInvertibleSheaf
  have hdeg : conormal.eulerDegree κ = 1 :=
    (projectiveLine.nonempty_iso_twistingSheaf_iff κ _ 1).mp ha
  have hpow : LineBundleClass.mk L = LineBundleClass.mk conormal ^ j := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_toInvertibleSheaf_pow,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_mk]
  have hd : L.eulerDegree κ = j := by
    rw [← LineBundleClass.eulerDegree_mk, hpow, LineBundleClass.eulerDegree_pow_of_isIntegral,
      LineBundleClass.eulerDegree_mk, hdeg, mul_one]
  obtain ⟨d⟩ := (projectiveLine.nonempty_iso_twistingSheaf_iff κ L j).mpr hd
  have hL : L.obj = (pullback f).obj (I ^ j).sheaf := by
    rw [InvertibleSheaf.pullback_obj_obj, IsEffectiveCartier.toInvertibleSheaf_obj]
  exact ⟨(pullbackComp e I.subschemeι).app (I ^ j).sheaf ≪≫ eqToIso hL.symm ≪≫ d⟩

end AlgebraicGeometry.Scheme.IdealSheafData
