/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The idelic reflex norm

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The reflex norm on `R`-points `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`
(`TauCeti.CMType.reflexNormUnits`) with `R = 𝔸_ℚ` the adeles of `ℚ` gives the **idelic reflex
norm** `𝔸_kˣ → 𝔸_Eˣ` (Milne, *Complex Multiplication*, p.16, as cited by the roadmap
ShimuraVarieties §5.1: "Taking `R` to be the adeles gives the idelic map"), through the base
change of adeles `𝔸_ℚ ⊗_ℚ L ≃ 𝔸_L` (`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv`),
with its factors swapped by `AlgEquiv.ofCommRight`, for `L = k` and `L = E`. On the principal
ideles `kˣ ⊆ 𝔸_kˣ` it is the reflex norm `N_{k,Φ} : k → E` on rational points.

## Main definitions

* `TauCeti.CMType.idelicReflexNorm Φ hk`: the idelic reflex norm `𝔸_kˣ →* 𝔸_Eˣ`.

## Main results

* `TauCeti.CMType.coe_idelicReflexNorm`: the idelic reflex norm is the reflex norm on
  `𝔸_ℚ`-points, transported by the base change of adeles.
* `TauCeti.CMType.idelicReflexNorm_algebraMap`: on a principal idele `a ∈ kˣ` it is the
  principal idele `N_{k,Φ}(a) ∈ Eˣ`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The idelic reflex norm** `𝔸_kˣ → 𝔸_Eˣ` of a CM type `Φ` on `E`, for a number field
`k ⊆ ℂ` containing the reflex field: the reflex norm `N_{k,Φ}` on `𝔸_ℚ`-points, transported by
`k ⊗_ℚ 𝔸_ℚ ≃ 𝔸_k` and `E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E`. -/
def idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (AdeleRing (𝓞 k) k)ˣ →* (AdeleRing (𝓞 E) E)ˣ :=
  (Units.mapEquiv ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight
      (adeleBaseChangeAlgEquiv_one_tmul ℚ E)).toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk (AdeleRing (𝓞 ℚ) ℚ)).comp
      (Units.mapEquiv ((adeleBaseChangeAlgEquiv ℚ k).ofCommRight
        (adeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm.toMulEquiv).toMonoidHom)

/-- The idelic reflex norm is the reflex norm on `𝔸_ℚ`-points, transported by the base change of
adeles. -/
theorem coe_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (AdeleRing (𝓞 k) k)ˣ) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E) =
      (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (Φ.reflexNormBaseChange hk (AdeleRing (𝓞 ℚ) ℚ)
          (((adeleBaseChangeAlgEquiv ℚ k).ofCommRight
            (adeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm a)) := by
  simp only [idelicReflexNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Units.coe_mapEquiv, coe_reflexNormUnits_apply]
  rfl

/-- **The idelic reflex norm on principal ideles.** For `a ∈ kˣ`, the idelic reflex norm of the
principal idele `a` is the principal idele `N_{k,Φ}(a)`. -/
theorem idelicReflexNorm_algebraMap (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    (Φ.idelicReflexNorm hk (Units.map (algebraMap k (AdeleRing (𝓞 k) k)).toMonoidHom a) :
        AdeleRing (𝓞 E) E) =
      algebraMap E (AdeleRing (𝓞 E) E) (Φ.reflexNorm hk a) := by
  rw [coe_idelicReflexNorm, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, reflexNormBaseChange_tmul_one]
  exact AlgEquiv.commutes _ (Φ.reflexNorm hk a)

end CMType

end TauCeti
