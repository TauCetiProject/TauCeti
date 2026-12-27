/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Continuous
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# The reflex norm on finite ideles

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The reflex norm on `R`-points `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ`
(`TauCeti.CMType.reflexNormUnits`) with `R = 𝔸_{ℚ,f}` the finite adeles of `ℚ` gives the reflex
norm on finite ideles `𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ`, through the base change of finite adeles
`𝔸_{ℚ,f} ⊗_ℚ L ≃ 𝔸_{L,f}` (`TauCeti.GlobalNumberFields.finiteAdeleBaseChangeAlgEquiv`),
with its tensor factors swapped by `AlgEquiv.ofCommRight`, for `L = k` and `L = E`. This is the
form of the reflex norm used in the reciprocity laws of complex multiplication (Milne,
*Complex Multiplication*, §1, p.16). On the principal finite ideles `kˣ ⊆ 𝔸_{k,f}ˣ` it is the
reflex norm `N_{k,Φ} : k → E` on rational points.

## Main definitions

* `TauCeti.CMType.finiteIdelicReflexNorm Φ hk`: the reflex norm `𝔸_{k,f}ˣ →* 𝔸_{E,f}ˣ`.

## Main results

* `TauCeti.CMType.coe_finiteIdelicReflexNorm_apply`: it is the reflex norm on `𝔸_{ℚ,f}`-points,
  transported by the base change of finite adeles.
* `TauCeti.CMType.finiteIdelicReflexNorm_algebraMap`: on a principal finite idele `a ∈ kˣ` it is
  the principal finite idele `N_{k,Φ}(a) ∈ Eˣ`;
  `TauCeti.CMType.finiteIdelicReflexNorm_unitEmbedding` states this in the finite idele group.
* `TauCeti.CMType.continuous_finiteIdelicReflexNorm`: it is continuous.
* `TauCeti.CMType.finiteIdelicReflexNorm_mem_integralUnits`: it maps everywhere-integral units to
  everywhere-integral units.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct FiniteAdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm on finite ideles** `𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ` of a CM type `Φ` on `E`, for a
number field `k ⊆ ℂ` containing the reflex field: the reflex norm `N_{k,Φ}` on
`𝔸_{ℚ,f}`-points, transported (`TauCeti.CMType.reflexNormUnitsCongr`) by
`k ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{k,f}` and `E ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{E,f}`. -/
def finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (FiniteAdeleRing (𝓞 k) k)ˣ →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
  Φ.reflexNormUnitsCongr hk
    ((finiteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ k))
    ((finiteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ E))

/-- The reflex norm on finite ideles is the reflex norm on `𝔸_{ℚ,f}`-points, transported by the
base change of finite adeles. -/
theorem coe_finiteIdelicReflexNorm_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    (Φ.finiteIdelicReflexNorm hk a : FiniteAdeleRing (𝓞 E) E) =
      (finiteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (Φ.reflexNormBaseChange hk (FiniteAdeleRing (𝓞 ℚ) ℚ)
          (((finiteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
            (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm a)) :=
  coe_reflexNormUnitsCongr_apply ..

/-- **The reflex norm on principal finite ideles.** For `a ∈ kˣ`, the reflex norm of the
principal finite idele `a` is the principal finite idele `N_{k,Φ}(a)`. -/
@[simp]
theorem finiteIdelicReflexNorm_algebraMap (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    (Φ.finiteIdelicReflexNorm hk
        (Units.map (algebraMap k (FiniteAdeleRing (𝓞 k) k) : k →* FiniteAdeleRing (𝓞 k) k) a) :
        FiniteAdeleRing (𝓞 E) E) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) (Φ.reflexNorm hk a) :=
  reflexNormUnitsCongr_algebraMap ..

/-- **The reflex norm on principal finite ideles**, in the finite idele groups: the reflex norm of
the principal finite idele of `a ∈ kˣ` is the principal finite idele of `N_{k,Φ}(a)`. -/
@[simp]
theorem finiteIdelicReflexNorm_unitEmbedding (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    Φ.finiteIdelicReflexNorm hk (FiniteAdeleRing.unitEmbedding (𝓞 k) k a) =
      FiniteAdeleRing.unitEmbedding (𝓞 E) E (Units.map (Φ.reflexNorm hk) a) := by
  have h : FiniteAdeleRing.unitEmbedding (𝓞 k) k a =
      Units.map (algebraMap k (FiniteAdeleRing (𝓞 k) k) : k →* FiniteAdeleRing (𝓞 k) k) a :=
    Units.ext (FiniteAdeleRing.unitEmbedding_apply (𝓞 k) a)
  refine Units.ext ?_
  rw [h, finiteIdelicReflexNorm_algebraMap, FiniteAdeleRing.unitEmbedding_apply, Units.coe_map]

/-- **Continuity of the reflex norm on finite ideles.** The reflex norm `𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ` is
continuous for the topologies of the finite idele groups. -/
theorem continuous_finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    Continuous (Φ.finiteIdelicReflexNorm hk) := by
  let A := FiniteAdeleRing (𝓞 ℚ) ℚ
  let : TopologicalSpace (A ⊗[ℚ] k) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] k) := ⟨rfl⟩
  let : TopologicalSpace (A ⊗[ℚ] E) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] E) := ⟨rfl⟩
  convert Φ.continuous_units_map_reflexNormBaseChange hk A (finiteAdeleBaseChangeEquiv ℚ k)
    (finiteAdeleBaseChangeEquiv_one_tmul ℚ k) (finiteAdeleBaseChangeEquiv ℚ E)
    (finiteAdeleBaseChangeEquiv_one_tmul ℚ E) using 1
  ext
  simp [A, coe_finiteIdelicReflexNorm_apply]

/-- **The reflex norm of an integral finite idele is integral.** The reflex norm
`𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ` maps the everywhere-integral units `∏_v 𝓞_{k,v}ˣ` into `∏_w 𝓞_{E,w}ˣ`. -/
theorem finiteIdelicReflexNorm_mem_integralUnits (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    {a : (FiniteAdeleRing (𝓞 k) k)ˣ} (ha : a ∈ FiniteAdeleRing.integralUnits (𝓞 k) k) :
    Φ.finiteIdelicReflexNorm hk a ∈ FiniteAdeleRing.integralUnits (𝓞 E) E := by
  -- The image of the compact group of integral units is a compact subgroup, and every compact
  -- subgroup of the finite ideles of `E` consists of integral units.
  refine le_integralUnits_of_isCompact ?_ (Subgroup.mem_map_of_mem _ ha)
  rw [Subgroup.coe_map]
  exact (isCompact_integralUnits (𝓞 k) k).image (Φ.continuous_finiteIdelicReflexNorm hk)

end CMType

end TauCeti
