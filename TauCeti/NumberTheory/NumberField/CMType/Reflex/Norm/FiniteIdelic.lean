/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.Continuous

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
  the principal finite idele `N_{k,Φ}(a) ∈ Eˣ`.
* `TauCeti.CMType.continuous_finiteIdelicReflexNorm`: it is continuous.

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
`𝔸_{ℚ,f}`-points, transported by `k ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{k,f}` and `E ⊗_ℚ 𝔸_{ℚ,f} ≃ 𝔸_{E,f}`. -/
def finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (FiniteAdeleRing (𝓞 k) k)ˣ →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
  (Units.mapEquiv ((finiteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight
      (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ E)).toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk (FiniteAdeleRing (𝓞 ℚ) ℚ)).comp
      (Units.mapEquiv ((finiteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
        (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm.toMulEquiv).toMonoidHom)

/-- The reflex norm on finite ideles is the reflex norm on `𝔸_{ℚ,f}`-points, transported by the
base change of finite adeles. -/
theorem coe_finiteIdelicReflexNorm_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    (Φ.finiteIdelicReflexNorm hk a : FiniteAdeleRing (𝓞 E) E) =
      (finiteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (Φ.reflexNormBaseChange hk (FiniteAdeleRing (𝓞 ℚ) ℚ)
          (((finiteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
            (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm a)) := by
  simp [finiteIdelicReflexNorm, coe_reflexNormUnits_apply]

/-- **The reflex norm on principal finite ideles.** For `a ∈ kˣ`, the reflex norm of the
principal finite idele `a` is the principal finite idele `N_{k,Φ}(a)`. -/
@[simp]
theorem finiteIdelicReflexNorm_algebraMap (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    (Φ.finiteIdelicReflexNorm hk
        (Units.map (algebraMap k (FiniteAdeleRing (𝓞 k) k) : k →* FiniteAdeleRing (𝓞 k) k) a) :
        FiniteAdeleRing (𝓞 E) E) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) (Φ.reflexNorm hk a) := by
  simp [coe_finiteIdelicReflexNorm_apply, Algebra.TensorProduct.algebraMap_apply,
    reflexNormBaseChange_tmul_one]

/-- **Continuity of the reflex norm on finite ideles.** The reflex norm `𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ` is
continuous for the topologies of the finite idele groups. -/
theorem continuous_finiteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    Continuous (Φ.finiteIdelicReflexNorm hk) := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  have := hfin.2 inferInstance
  let A := FiniteAdeleRing (𝓞 ℚ) ℚ
  let : TopologicalSpace (A ⊗[ℚ] k) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] k) := ⟨rfl⟩
  let : TopologicalSpace (A ⊗[ℚ] E) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[ℚ] E) := ⟨rfl⟩
  -- The reflex norm on finite adeles, read through the continuous base changes of finite adeles.
  have hN : Continuous fun a : FiniteAdeleRing (𝓞 k) k ↦
      finiteAdeleBaseChangeEquiv ℚ E (Algebra.TensorProduct.comm ℚ E A
        (smulDetBaseChange ℚ E k V A (Algebra.TensorProduct.comm ℚ A k
          ((finiteAdeleBaseChangeEquiv ℚ k).symm a)))) :=
    (finiteAdeleBaseChangeEquiv ℚ E).continuous.comp
      ((continuous_comm_smulDetBaseChange_comm ℚ E k V A).comp
        (finiteAdeleBaseChangeEquiv ℚ k).symm.continuous)
  have hf (a : (FiniteAdeleRing (𝓞 k) k)ˣ) : (Φ.finiteIdelicReflexNorm hk a :
      FiniteAdeleRing (𝓞 E) E) = finiteAdeleBaseChangeEquiv ℚ E (Algebra.TensorProduct.comm ℚ E A
        (smulDetBaseChange ℚ E k V A (Algebra.TensorProduct.comm ℚ A k
          ((finiteAdeleBaseChangeEquiv ℚ k).symm a)))) := by
    have hs : (finiteAdeleBaseChangeEquiv ℚ k).symm (a : FiniteAdeleRing (𝓞 k) k) =
        (finiteAdeleBaseChangeAlgEquiv ℚ k).symm a := by
      rw [← finiteAdeleBaseChangeEquiv_toAlgEquiv]
      rfl
    rw [coe_finiteIdelicReflexNorm_apply, reflexNormBaseChange_eq_smulDetBaseChange Φ hk _ V hV,
      AlgEquiv.ofCommRight_apply, AlgEquiv.ofCommRight_symm_apply, Algebra.TensorProduct.comm_symm,
      hs, ← finiteAdeleBaseChangeEquiv_toAlgEquiv]
    rfl
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp_rw [Function.comp_def, hf]
    exact hN.comp Units.continuous_val
  · simp_rw [← map_inv, hf]
    exact hN.comp Units.continuous_coe_inv

end CMType

end TauCeti
