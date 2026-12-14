/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange.Continuous
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Continuity of the reflex norm on points over a topological ring

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. For a topological commutative `ℚ`-algebra `R`, the reflex norm on `R`-points
`N_{k,Φ} : k ⊗_ℚ R → E ⊗_ℚ R` (`TauCeti.CMType.reflexNormBaseChange`), read on
`R ⊗_ℚ k → R ⊗_ℚ E` by swapping the tensor factors, is continuous for the module topologies
over `R`. Transported along continuous algebra equivalences `R ⊗_ℚ k ≃ A_k` and
`R ⊗_ℚ E ≃ A_E`, it is therefore continuous on units `A_kˣ → A_Eˣ`; with `R` the adeles or the
finite adeles of `ℚ`, this gives the continuity of the idelic reflex norms.

## Main results

* `TauCeti.CMType.continuous_comm_reflexNormBaseChange_comm`: the swapped reflex norm on
  `R`-points is continuous.
* `TauCeti.CMType.continuous_units_map_reflexNormBaseChange`: the reflex norm on `R`-points,
  transported along continuous algebra equivalences `R ⊗_ℚ k ≃ A_k` and `R ⊗_ℚ E ≃ A_E`, is
  continuous on units `A_kˣ → A_Eˣ`.
-/

public section

open NumberField
open scoped TensorProduct

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **Continuity of the reflex norm on `R`-points.** For a topological commutative `ℚ`-algebra
`R`, the reflex norm `N_{k,Φ}` on `R`-points, read on `R ⊗_ℚ k → R ⊗_ℚ E` by swapping the tensor
factors, is continuous for the module topologies over `R`. -/
theorem continuous_comm_reflexNormBaseChange_comm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace (R ⊗[ℚ] k)] [IsModuleTopology R (R ⊗[ℚ] k)]
    [TopologicalSpace (R ⊗[ℚ] E)] [IsModuleTopology R (R ⊗[ℚ] E)] :
    Continuous fun x : R ⊗[ℚ] k ↦ Algebra.TensorProduct.comm ℚ E R
      (Φ.reflexNormBaseChange hk R (Algebra.TensorProduct.comm ℚ R k x)) := by
  obtain ⟨V, _, _, _, _, _, _, _, hV, hfin, -⟩ := Φ.exists_reflexNorm_eq_smulDet hk
  have := hfin.2 inferInstance
  rw [reflexNormBaseChange_eq_smulDetBaseChange Φ hk R V hV]
  exact continuous_comm_smulDetBaseChange_comm ℚ E k V R

/-- **Continuity of the transported reflex norm on units.** For a topological commutative
`ℚ`-algebra `R` and continuous `R`-algebra equivalences `ek : R ⊗_ℚ k ≃ Ak` and
`eE : R ⊗_ℚ E ≃ AE` sending `1 ⊗ x` to the image of `x`, the reflex norm `N_{k,Φ}` on
`R`-points, transported along `ek` and `eE` (with their tensor factors swapped by
`AlgEquiv.ofCommRight`), is continuous on units `Akˣ → AEˣ`. -/
theorem continuous_units_map_reflexNormBaseChange (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace (R ⊗[ℚ] k)] [IsModuleTopology R (R ⊗[ℚ] k)]
    [TopologicalSpace (R ⊗[ℚ] E)] [IsModuleTopology R (R ⊗[ℚ] E)]
    {Ak AE : Type*} [CommRing Ak] [Algebra R Ak] [Algebra k Ak] [TopologicalSpace Ak]
    [CommRing AE] [Algebra R AE] [Algebra E AE] [TopologicalSpace AE]
    (ek : R ⊗[ℚ] k ≃A[R] Ak) (hek : ∀ x : k, ek (1 ⊗ₜ x) = algebraMap k Ak x)
    (eE : R ⊗[ℚ] E ≃A[R] AE) (heE : ∀ x : E, eE (1 ⊗ₜ x) = algebraMap E AE x) :
    Continuous (Units.map ((eE.toAlgEquiv.ofCommRight heE).toMonoidHom.comp
      ((Φ.reflexNormBaseChange hk R).comp
        (ek.toAlgEquiv.ofCommRight hek).symm.toMonoidHom))) := by
  refine Continuous.units_map _ ?_
  convert eE.continuous.comp ((Φ.continuous_comm_reflexNormBaseChange_comm hk R).comp
    ek.symm.continuous) using 1
  ext a
  simp [Algebra.TensorProduct.comm_symm, ← ContinuousAlgEquiv.coe_toAlgEquiv,
    ContinuousAlgEquiv.symm_toAlgEquiv]

end TauCeti.CMType
