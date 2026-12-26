/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Modular.TomitaTakesaki
public import TauCeti.Analysis.VonNeumannAlgebra.SpatialAction

/-!
# The modular action of a cyclic separating vector

For a cyclic separating vector, `modularAction` restricts conjugation by the modular
unitaries to a group of normal star automorphisms. At time `t` the implementing unitary
is the modular group of the closed self-adjoint orbit, with inverse at `-t`.
The action preserves the vector functional and each orbit is strong-star continuous.
The vector need not have norm one.

The construction uses `VonNeumannAlgebra.spatialAction` and the bounded Tomita–Takesaki
theorem. Normality is expressed by preservation of existing suprema in the Loewner order.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §§3–4.
-/

open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω)

private noncomputable def modularRepresentation : Multiplicative ℝ →* (H ≃ₗᵢ[ℂ] H) :=
  MonoidHom.mk' (fun t : Multiplicative ℝ => (standardSubspace hc hs).modularGroup t.toAdd)
    fun s t => LinearIsometryEquiv.ext
      ((standardSubspace hc hs).modularGroup_add_apply s.toAdd t.toAdd)

/-- The modular automorphisms of the algebra, parametrized by real time. -/
public noncomputable def modularAction (t : ℝ) : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra :=
  M.spatialAction (modularRepresentation hc hs) (mapsTo_conjStarAlgEquiv_modularGroup hc hs)
    (Multiplicative.ofAdd t)

/-- The modular action is implemented by conjugation with the modular unitaries. -/
@[simp, norm_cast] public theorem coe_modularAction_apply (t : ℝ) (a : M.toStarSubalgebra) :
    (modularAction hc hs t a : H →L[ℂ] H) =
      ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv a :=
  M.coe_spatialAction_apply (modularRepresentation hc hs)
    (mapsTo_conjStarAlgEquiv_modularGroup hc hs)
    (Multiplicative.ofAdd t) a

/-- The action on a vector, with the inverse expressed by reversing modular time. -/
public theorem modularAction_apply_apply (t : ℝ) (a : M.toStarSubalgebra) (v : H) :
    (modularAction hc hs t a).val v =
      (standardSubspace hc hs).modularGroup t
        (a.val ((standardSubspace hc hs).modularGroup (-t) v)) :=
  M.spatialAction_apply_apply (modularRepresentation hc hs)
    (mapsTo_conjStarAlgEquiv_modularGroup hc hs)
    (Multiplicative.ofAdd t) a v

/-- Addition of modular times acts by composition. -/
@[simp] public theorem modularAction_add_apply (s t : ℝ) (a : M.toStarSubalgebra) :
    modularAction hc hs (s + t) a = modularAction hc hs s (modularAction hc hs t a) :=
  DFunLike.congr_fun
    (map_mul (M.spatialAction (modularRepresentation hc hs)
        (mapsTo_conjStarAlgEquiv_modularGroup hc hs))
      (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)) a

/-- Every modular orbit in the algebra is strong-star continuous. -/
public theorem continuous_ofCLM_modularAction (a : M.toStarSubalgebra) :
    Continuous fun t => TauCeti.ContinuousLinearMapStrongStar.ofCLM (modularAction hc hs t a).val :=
  M.continuous_ofCLM_spatialAction (modularRepresentation hc hs)
    (mapsTo_conjStarAlgEquiv_modularGroup hc hs)
    (standardSubspace hc hs).continuous_modularGroup_apply a

/-- At time zero the action fixes each algebra element. -/
@[simp] public theorem modularAction_zero_apply (a : M.toStarSubalgebra) :
    modularAction hc hs 0 a = a :=
  DFunLike.congr_fun
    (map_one (M.spatialAction (modularRepresentation hc hs)
        (mapsTo_conjStarAlgEquiv_modularGroup hc hs))) a

/-- The induced automorphism preserves every existing supremum in the Loewner order. -/
public theorem isLUB_image_modularAction (t : ℝ) {S : Set M.toStarSubalgebra}
    {a : M.toStarSubalgebra} :
    IsLUB S a → IsLUB (modularAction hc hs t '' S) (modularAction hc hs t a) :=
  M.isLUB_image_spatialAction (modularRepresentation hc hs)
    (mapsTo_conjStarAlgEquiv_modularGroup hc hs)
    (Multiplicative.ofAdd t)

/-- The spatial action preserves the vector functional, without normalizing the vector. -/
@[simp↓] public theorem inner_modularAction_apply (t : ℝ) (a : M.toStarSubalgebra) :
    ⟪Ω, (modularAction hc hs t a).val Ω⟫_ℂ = ⟪Ω, a.val Ω⟫_ℂ := by
  rw [modularAction_apply_apply hc hs, modularGroup_standardSubspace_apply_self hc hs]
  have h := ((standardSubspace hc hs).modularGroup t).inner_map_map Ω (a.val Ω)
  rwa [modularGroup_standardSubspace_apply_self hc hs] at h

/-- Reversing modular time gives the inverse automorphism. -/
@[simp] public theorem modularAction_symm (t : ℝ) :
    (modularAction hc hs t).symm = modularAction hc hs (-t) :=
  (map_inv (M.spatialAction (modularRepresentation hc hs)
      (mapsTo_conjStarAlgEquiv_modularGroup hc hs))
    (Multiplicative.ofAdd t)).symm

/-- Evolution for time `-t` undoes evolution for time `t`. -/
@[simp] public theorem modularAction_neg_apply_modularAction (t : ℝ) (a : M.toStarSubalgebra) :
    modularAction hc hs (-t) (modularAction hc hs t a) = a := by
  rw [← modularAction_symm, StarAlgEquiv.symm_apply_apply]

/-- Evolution for time `t` undoes evolution for time `-t`. -/
@[simp] public theorem modularAction_apply_modularAction_neg (t : ℝ) (a : M.toStarSubalgebra) :
    modularAction hc hs t (modularAction hc hs (-t) a) = a := by
  rw [← modularAction_symm, StarAlgEquiv.apply_symm_apply]

end VonNeumannAlgebra
