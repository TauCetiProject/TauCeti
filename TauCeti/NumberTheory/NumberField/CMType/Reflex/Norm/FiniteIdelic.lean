/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange

/-!
# The reflex norm on finite ideles

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The reflex norm on `R`-points `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`
(`TauCeti.CMType.reflexNormUnits`) with `R = 𝔸_{ℚ,f}` the finite adeles of `ℚ` gives the reflex
norm on finite ideles `𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ`, through the base change of finite adeles
`𝔸_{ℚ,f} ⊗_ℚ L ≃ 𝔸_{L,f}` (`TauCeti.GlobalNumberFields.finiteAdeleBaseChangeAlgEquiv`) for
`L = k` and `L = E`. This is the form of the reflex norm in the reciprocity laws of roadmap
ShimuraVarieties (§5.1, with Milne, *Complex Multiplication*, p.16, as cited there). On the
principal finite ideles `kˣ ⊆ 𝔸_{k,f}ˣ` it is the reflex norm `N_{k,Φ} : k → E` on rational
points.

## Main definitions

* `TauCeti.GlobalNumberFields.finiteAdeleTensorRingEquiv L`: the ring isomorphism
  `L ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{L,f}`.
* `TauCeti.CMType.finiteIdelicReflexNorm Φ hk`: the reflex norm `𝔸_{k,f}ˣ →* 𝔸_{E,f}ˣ`.

## Main results

* `TauCeti.CMType.coe_finiteIdelicReflexNorm`: it is the reflex norm on `𝔸_{ℚ,f}`-points,
  transported by the base change of finite adeles.
* `TauCeti.CMType.finiteIdelicReflexNorm_algebraMap`: on a principal finite idele `a ∈ kˣ` it is
  the principal finite idele `N_{k,Φ}(a) ∈ Eˣ`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct FiniteAdeleExtension

namespace TauCeti

namespace GlobalNumberFields

variable (L : Type*) [Field L] [NumberField L]

/-- **The finite adeles of `L` as the `𝔸_{ℚ,f}`-points of `L`.** The ring isomorphism
`L ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{L,f}`: the base change of finite adeles `𝔸_{ℚ,f} ⊗_ℚ L ≃ 𝔸_{L,f}` after
swapping the factors. -/
def finiteAdeleTensorRingEquiv : L ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ ≃+* FiniteAdeleRing (𝓞 L) L :=
  (Algebra.TensorProduct.comm ℚ L (FiniteAdeleRing (𝓞 ℚ) ℚ)).toRingEquiv.trans
    (finiteAdeleBaseChangeAlgEquiv ℚ L).toRingEquiv

theorem finiteAdeleTensorRingEquiv_apply (t : L ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) :
    finiteAdeleTensorRingEquiv L t = finiteAdeleBaseChangeAlgEquiv ℚ L
      (Algebra.TensorProduct.comm ℚ L (FiniteAdeleRing (𝓞 ℚ) ℚ) t) :=
  (rfl)

/-- `L ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{L,f}` sends `x ⊗ 1` to the principal finite adele `x`. -/
@[simp]
theorem finiteAdeleTensorRingEquiv_tmul_one (x : L) :
    finiteAdeleTensorRingEquiv L (x ⊗ₜ 1) = algebraMap L (FiniteAdeleRing (𝓞 L) L) x := by
  simp [finiteAdeleTensorRingEquiv]

/-- The inverse of `L ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{L,f}` sends the principal finite adele `x` to `x ⊗ 1`. -/
@[simp]
theorem finiteAdeleTensorRingEquiv_symm_algebraMap (x : L) :
    (finiteAdeleTensorRingEquiv L).symm (algebraMap L (FiniteAdeleRing (𝓞 L) L) x) = x ⊗ₜ 1 :=
  (RingEquiv.symm_apply_eq _).2 (finiteAdeleTensorRingEquiv_tmul_one L x).symm

end GlobalNumberFields

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm on finite ideles** `𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ` of a CM type `Φ` on `E`, for a
number field `k ⊆ ℂ` containing the reflex field: the reflex norm `N_{k,Φ}` on
`𝔸_{ℚ,f}`-points, transported by `k ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{k,f}` and `E ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{E,f}`. -/
def finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (FiniteAdeleRing (𝓞 k) k)ˣ →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
  (Units.mapEquiv (finiteAdeleTensorRingEquiv E).toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk (FiniteAdeleRing (𝓞 ℚ) ℚ)).comp
      (Units.mapEquiv (finiteAdeleTensorRingEquiv k).symm.toMulEquiv).toMonoidHom)

/-- The reflex norm on finite ideles is the reflex norm on `𝔸_{ℚ,f}`-points, transported by the
base change of finite adeles. -/
theorem coe_finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    (Φ.finiteIdelicReflexNorm hk a : FiniteAdeleRing (𝓞 E) E) =
      finiteAdeleTensorRingEquiv E (Φ.reflexNormBaseChange hk (FiniteAdeleRing (𝓞 ℚ) ℚ)
        ((finiteAdeleTensorRingEquiv k).symm a)) := by
  simp only [finiteIdelicReflexNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Units.coe_mapEquiv, coe_reflexNormUnits_apply]
  rfl

/-- **The reflex norm on principal finite ideles.** For `a ∈ kˣ`, the reflex norm of the
principal finite idele `a` is the principal finite idele `N_{k,Φ}(a)`. -/
theorem finiteIdelicReflexNorm_algebraMap (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    (Φ.finiteIdelicReflexNorm hk
        (Units.map (algebraMap k (FiniteAdeleRing (𝓞 k) k)).toMonoidHom a) :
        FiniteAdeleRing (𝓞 E) E) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) (Φ.reflexNorm hk a) := by
  rw [coe_finiteIdelicReflexNorm, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, finiteAdeleTensorRingEquiv_symm_algebraMap,
    reflexNormBaseChange_tmul_one, finiteAdeleTensorRingEquiv_tmul_one]

end CMType

end TauCeti
