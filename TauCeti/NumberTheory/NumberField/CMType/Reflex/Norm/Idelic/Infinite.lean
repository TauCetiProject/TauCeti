/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfiniteBaseChange
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Continuous

/-!
# The reflex norm on infinite ideles

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The reflex norm on `R`-points `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`
(`TauCeti.CMType.reflexNormUnits`) with `R = 𝔸_{ℚ,∞}` the infinite adeles of `ℚ` gives the reflex
norm on infinite ideles `𝔸_{k,∞}ˣ → 𝔸_{E,∞}ˣ`, through the base change of infinite adeles
`𝔸_{ℚ,∞} ⊗_ℚ L ≃ 𝔸_{L,∞}` (`TauCeti.GlobalNumberFields.infiniteAdeleBaseChangeAlgEquiv`), with its
tensor factors swapped by `AlgEquiv.ofCommRight`, for `L = k` and `L = E`. On the principal
infinite ideles `kˣ ⊆ 𝔸_{k,∞}ˣ` it is the reflex norm `N_{k,Φ} : k → E` on rational points.

## Main definitions

* `TauCeti.CMType.infiniteIdelicReflexNorm Φ hk`: the reflex norm `𝔸_{k,∞}ˣ →* 𝔸_{E,∞}ˣ`.

## Main results

* `TauCeti.CMType.coe_infiniteIdelicReflexNorm_apply`: it is the reflex norm on
  `𝔸_{ℚ,∞}`-points, transported by the base change of infinite adeles.
* `TauCeti.CMType.infiniteIdelicReflexNorm_algebraMap`: on a principal infinite idele `a ∈ kˣ`
  it is the principal infinite idele `N_{k,Φ}(a) ∈ Eˣ`.
* `TauCeti.CMType.continuous_infiniteIdelicReflexNorm`: it is continuous.
-/

public section

noncomputable section

open NumberField
open scoped TensorProduct InfiniteAdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm on infinite ideles** `𝔸_{k,∞}ˣ → 𝔸_{E,∞}ˣ` of a CM type `Φ` on `E`, for a
number field `k ⊆ ℂ` containing the reflex field: the reflex norm `N_{k,Φ}` on `𝔸_{ℚ,∞}`-points,
transported (`TauCeti.CMType.reflexNormUnitsCongr`) by `k ⊗_ℚ 𝔸_{ℚ,∞} ≃ 𝔸_{k,∞}` and
`E ⊗_ℚ 𝔸_{ℚ,∞} ≃ 𝔸_{E,∞}`. -/
def infiniteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (InfiniteAdeleRing k)ˣ →* (InfiniteAdeleRing E)ˣ :=
  Φ.reflexNormUnitsCongr hk
    ((infiniteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
      (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ k))
    ((infiniteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight
      (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ E))

/-- The reflex norm on infinite ideles is the reflex norm on `𝔸_{ℚ,∞}`-points, transported by the
base change of infinite adeles. -/
theorem coe_infiniteIdelicReflexNorm_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (InfiniteAdeleRing k)ˣ) :
    (Φ.infiniteIdelicReflexNorm hk a : InfiniteAdeleRing E) =
      (infiniteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight
          (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (Φ.reflexNormBaseChange hk (InfiniteAdeleRing ℚ)
          (((infiniteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
            (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm a)) :=
  coe_reflexNormUnitsCongr_apply ..

/-- **The reflex norm on principal infinite ideles.** For `a ∈ kˣ`, the reflex norm of the
principal infinite idele `a` is the principal infinite idele `N_{k,Φ}(a)`. -/
@[simp]
theorem infiniteIdelicReflexNorm_algebraMap (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    (Φ.infiniteIdelicReflexNorm hk
        (Units.map (algebraMap k (InfiniteAdeleRing k) : k →* InfiniteAdeleRing k) a) :
        InfiniteAdeleRing E) =
      algebraMap E (InfiniteAdeleRing E) (Φ.reflexNorm hk a) :=
  reflexNormUnitsCongr_algebraMap ..

/-- **Continuity of the reflex norm on infinite ideles.** The reflex norm `𝔸_{k,∞}ˣ → 𝔸_{E,∞}ˣ`
is continuous for the topologies of the infinite idele groups. -/
theorem continuous_infiniteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    Continuous (Φ.infiniteIdelicReflexNorm hk) := by
  let A := InfiniteAdeleRing ℚ
  let : TopologicalSpace (A ⊗[ℚ] k) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] k) := ⟨rfl⟩
  let : TopologicalSpace (A ⊗[ℚ] E) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] E) := ⟨rfl⟩
  convert Φ.continuous_units_map_reflexNormBaseChange hk A (infiniteAdeleBaseChangeEquiv ℚ k)
    (infiniteAdeleBaseChangeEquiv_one_tmul ℚ k) (infiniteAdeleBaseChangeEquiv ℚ E)
    (infiniteAdeleBaseChangeEquiv_one_tmul ℚ E) using 1
  ext
  simp [A, coe_infiniteIdelicReflexNorm_apply]

end CMType

end TauCeti
