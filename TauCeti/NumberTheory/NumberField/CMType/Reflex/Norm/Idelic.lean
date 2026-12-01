/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange

/-!
# The idelic reflex norm

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The reflex norm on `R`-points `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`
(`TauCeti.CMType.reflexNormUnits`) with `R = 𝔸_ℚ` the adeles of `ℚ` gives the **idelic reflex
norm** `𝔸_kˣ → 𝔸_Eˣ` (Milne, *Complex Multiplication*, p.16, as cited by the roadmap
ShimuraVarieties §5.1: "Taking `R` to be the adeles gives the idelic map"), through the base
change of adeles `𝔸_ℚ ⊗_ℚ L ≃ 𝔸_L` (`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv`) for
`L = k` and `L = E`. On the principal ideles `kˣ ⊆ 𝔸_kˣ` it is the reflex norm `N_{k,Φ} : k → E`
on rational points.

## Main definitions

* `TauCeti.GlobalNumberFields.adeleTensorRingEquiv L`: the ring isomorphism
  `L ⊗_ℚ 𝔸_ℚ ≃ 𝔸_L`.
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

namespace GlobalNumberFields

variable (L : Type*) [Field L] [NumberField L]

/-- **The adeles of `L` as the `𝔸_ℚ`-points of `L`.** The ring isomorphism
`L ⊗_ℚ 𝔸_ℚ ≃ 𝔸_L`: the base change of adeles `𝔸_ℚ ⊗_ℚ L ≃ 𝔸_L` after swapping the factors. -/
def adeleTensorRingEquiv : L ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ ≃+* AdeleRing (𝓞 L) L :=
  (Algebra.TensorProduct.comm ℚ L (AdeleRing (𝓞 ℚ) ℚ)).toRingEquiv.trans
    (adeleBaseChangeAlgEquiv ℚ L).toRingEquiv

theorem adeleTensorRingEquiv_apply (t : L ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ) :
    adeleTensorRingEquiv L t =
      adeleBaseChangeAlgEquiv ℚ L (Algebra.TensorProduct.comm ℚ L (AdeleRing (𝓞 ℚ) ℚ) t) :=
  (rfl)

/-- `L ⊗_ℚ 𝔸_ℚ ≃ 𝔸_L` sends `x ⊗ 1` to the principal adele `x`. -/
@[simp]
theorem adeleTensorRingEquiv_tmul_one (x : L) :
    adeleTensorRingEquiv L (x ⊗ₜ 1) = algebraMap L (AdeleRing (𝓞 L) L) x := by
  simp [adeleTensorRingEquiv]

/-- The inverse of `L ⊗_ℚ 𝔸_ℚ ≃ 𝔸_L` sends the principal adele `x` to `x ⊗ 1`. -/
@[simp]
theorem adeleTensorRingEquiv_symm_algebraMap (x : L) :
    (adeleTensorRingEquiv L).symm (algebraMap L (AdeleRing (𝓞 L) L) x) = x ⊗ₜ 1 :=
  (RingEquiv.symm_apply_eq _).2 (adeleTensorRingEquiv_tmul_one L x).symm

end GlobalNumberFields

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
  (Units.mapEquiv (adeleTensorRingEquiv E).toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk (AdeleRing (𝓞 ℚ) ℚ)).comp
      (Units.mapEquiv (adeleTensorRingEquiv k).symm.toMulEquiv).toMonoidHom)

/-- The idelic reflex norm is the reflex norm on `𝔸_ℚ`-points, transported by the base change of
adeles. -/
theorem coe_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (AdeleRing (𝓞 k) k)ˣ) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E) =
      adeleTensorRingEquiv E (Φ.reflexNormBaseChange hk (AdeleRing (𝓞 ℚ) ℚ)
        ((adeleTensorRingEquiv k).symm a)) := by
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
    adeleTensorRingEquiv_symm_algebraMap, reflexNormBaseChange_tmul_one,
    adeleTensorRingEquiv_tmul_one]

end CMType

end TauCeti
