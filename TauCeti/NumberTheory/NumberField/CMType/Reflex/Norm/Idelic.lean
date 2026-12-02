/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Continuous

/-!
# The idelic reflex norm

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The reflex norm on `R`-points `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`
(`TauCeti.CMType.reflexNormUnits`) with `R = 𝔸_ℚ` the adeles of `ℚ` gives the **idelic reflex
norm** `𝔸_kˣ → 𝔸_Eˣ` between the idele groups (Milne, *Complex Multiplication*, p.16), through
the base change of adeles `𝔸_ℚ ⊗_ℚ L ≃ 𝔸_L` (`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv`),
with its factors swapped by `AlgEquiv.ofCommRight`, for `L = k` and `L = E`. On the principal
ideles `kˣ ⊆ 𝔸_kˣ` it is the reflex norm `N_{k,Φ} : k → E` on rational points.

## Main definitions

* `TauCeti.CMType.idelicReflexNorm Φ hk`: the idelic reflex norm `𝔸_kˣ →* 𝔸_Eˣ`.

## Main results

* `TauCeti.CMType.coe_idelicReflexNorm_apply`: the idelic reflex norm is the reflex norm on
  `𝔸_ℚ`-points, transported by the base change of adeles.
* `TauCeti.CMType.idelicReflexNorm_unitEmbedding`: on a principal idele `a ∈ kˣ` it is the
  principal idele `N_{k,Φ}(a) ∈ Eˣ`.
* `TauCeti.CMType.continuous_idelicReflexNorm`: the idelic reflex norm is continuous.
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
    IdeleGroup (𝓞 k) k →* IdeleGroup (𝓞 E) E :=
  (Units.mapEquiv ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight
      (adeleBaseChangeAlgEquiv_one_tmul ℚ E)).toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk (AdeleRing (𝓞 ℚ) ℚ)).comp
      (Units.mapEquiv ((adeleBaseChangeAlgEquiv ℚ k).ofCommRight
        (adeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm.toMulEquiv).toMonoidHom)

/-- The idelic reflex norm is the reflex norm on `𝔸_ℚ`-points, transported by the base change of
adeles. -/
theorem coe_idelicReflexNorm_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E) =
      (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (Φ.reflexNormBaseChange hk (AdeleRing (𝓞 ℚ) ℚ)
          (((adeleBaseChangeAlgEquiv ℚ k).ofCommRight
            (adeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm a)) := by
  simp [idelicReflexNorm]

/-- **The idelic reflex norm on principal ideles.** For `a ∈ kˣ`, the idelic reflex norm of the
principal idele `a` is the principal idele `N_{k,Φ}(a)`. -/
@[simp]
theorem idelicReflexNorm_unitEmbedding (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    Φ.idelicReflexNorm hk (IdeleGroup.unitEmbedding (𝓞 k) k a) =
      IdeleGroup.unitEmbedding (𝓞 E) E (Units.map (Φ.reflexNorm hk) a) := by
  ext
  simp [coe_idelicReflexNorm_apply, Algebra.TensorProduct.algebraMap_apply]

/-- **Continuity of the idelic reflex norm.** The idelic reflex norm `𝔸_kˣ → 𝔸_Eˣ` is continuous
for the topologies of the idele groups. -/
theorem continuous_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    Continuous (Φ.idelicReflexNorm hk) := by
  let A := AdeleRing (𝓞 ℚ) ℚ
  let : TopologicalSpace (A ⊗[ℚ] k) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] k) := ⟨rfl⟩
  let : TopologicalSpace (A ⊗[ℚ] E) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] E) := ⟨rfl⟩
  -- The reflex norm on adeles, through the base changes of adeles.
  let N : AdeleRing (𝓞 k) k →* AdeleRing (𝓞 E) E :=
    ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight
        (adeleBaseChangeAlgEquiv_one_tmul ℚ E)).toMonoidHom.comp
      ((Φ.reflexNormBaseChange hk A).comp ((adeleBaseChangeAlgEquiv ℚ k).ofCommRight
        (adeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm.toMonoidHom)
  have hf : Φ.idelicReflexNorm hk = Units.map N := by
    ext
    simp [N, A, coe_idelicReflexNorm_apply]
  have hN : Continuous N := by
    convert (adeleBaseChangeEquiv ℚ E).continuous.comp
      ((Φ.continuous_comm_reflexNormBaseChange_comm hk A).comp
        (adeleBaseChangeEquiv ℚ k).symm.continuous) using 1
    ext a
    simp [N, A, Algebra.TensorProduct.comm_symm, ← ContinuousAlgEquiv.coe_toAlgEquiv,
      ContinuousAlgEquiv.symm_toAlgEquiv]
  exact hf ▸ hN.units_map N

end CMType

end TauCeti
