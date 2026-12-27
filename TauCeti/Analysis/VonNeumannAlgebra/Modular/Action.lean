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

/-- The modular automorphisms of the algebra, parametrized by real time. -/
public noncomputable def modularAction (t : ℝ) : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra :=
  M.spatialAction (standardSubspace hc hs).modularGroupHom (fun s => by
    rw [StandardSubspace.modularGroupHom_apply]
    exact mapsTo_conjStarAlgEquiv_modularGroup hc hs s.toAdd) (Multiplicative.ofAdd t)

/-- The modular action is implemented by conjugation with the modular unitaries. -/
@[simp, norm_cast] public theorem coe_modularAction_apply (t : ℝ) (a : M.toStarSubalgebra) :
    (modularAction hc hs t a : H →L[ℂ] H) =
      ((standardSubspace hc hs).modularGroup t).conjStarAlgEquiv a := by
  rw [modularAction, coe_spatialAction_apply, StandardSubspace.modularGroupHom_apply,
    toAdd_ofAdd]

/-- The action on a vector, with the inverse expressed by reversing modular time. -/
public theorem modularAction_apply_apply (t : ℝ) (a : M.toStarSubalgebra) (v : H) :
    (modularAction hc hs t a).val v =
      (standardSubspace hc hs).modularGroup t
        (a.val ((standardSubspace hc hs).modularGroup (-t) v)) := by
  simp only [modularAction, spatialAction_apply_apply, StandardSubspace.modularGroupHom_apply,
    toAdd_ofAdd, toAdd_inv]

/-- Addition of modular times acts by composition. -/
@[simp] public theorem modularAction_add_apply (s t : ℝ) (a : M.toStarSubalgebra) :
    modularAction hc hs (s + t) a = modularAction hc hs s (modularAction hc hs t a) := by
  simp only [modularAction, ofAdd_add, map_mul, StarAlgEquiv.mul_apply]

/-- Every modular orbit in the algebra is strong-star continuous. -/
public theorem continuous_ofCLM_modularAction (a : M.toStarSubalgebra) :
    Continuous fun t =>
      TauCeti.ContinuousLinearMapStrongStar.ofCLM (modularAction hc hs t a).val := by
  unfold modularAction
  refine (M.continuous_ofCLM_spatialAction (standardSubspace hc hs).modularGroupHom _ ?_ a).comp
    continuous_ofAdd
  intro v
  simp only [StandardSubspace.modularGroupHom_apply]
  exact ((standardSubspace hc hs).continuous_modularGroup_apply v).comp continuous_toAdd

/-- At time zero the action fixes each algebra element. -/
@[simp] public theorem modularAction_zero_apply (a : M.toStarSubalgebra) :
    modularAction hc hs 0 a = a := by
  simp only [modularAction, ofAdd_zero, map_one, StarAlgEquiv.one_apply]

/-- The induced automorphism preserves every existing supremum in the Loewner order. -/
public theorem isLUB_image_modularAction (t : ℝ) {S : Set M.toStarSubalgebra}
    {a : M.toStarSubalgebra} :
    IsLUB S a → IsLUB (modularAction hc hs t '' S) (modularAction hc hs t a) := by
  unfold modularAction
  exact M.isLUB_image_spatialAction _ _ _

/-- The spatial action preserves the vector functional, without normalizing the vector. -/
@[simp↓] public theorem inner_modularAction_apply (t : ℝ) (a : M.toStarSubalgebra) :
    ⟪Ω, (modularAction hc hs t a).val Ω⟫_ℂ = ⟪Ω, a.val Ω⟫_ℂ := by
  rw [modularAction_apply_apply hc hs, modularGroup_standardSubspace_apply_self hc hs]
  have h := ((standardSubspace hc hs).modularGroup t).inner_map_map Ω (a.val Ω)
  rwa [modularGroup_standardSubspace_apply_self hc hs] at h

/-- Reversing modular time gives the inverse automorphism. -/
@[simp] public theorem modularAction_symm (t : ℝ) :
    (modularAction hc hs t).symm = modularAction hc hs (-t) := by
  rw [modularAction, modularAction, ofAdd_neg, map_inv, StarAlgEquiv.aut_inv]

/-- Evolution for time `-t` undoes evolution for time `t`. -/
@[simp] public theorem modularAction_neg_apply_modularAction (t : ℝ) (a : M.toStarSubalgebra) :
    modularAction hc hs (-t) (modularAction hc hs t a) = a := by
  rw [← modularAction_symm, StarAlgEquiv.symm_apply_apply]

/-- Evolution for time `t` undoes evolution for time `-t`. -/
@[simp] public theorem modularAction_apply_modularAction_neg (t : ℝ) (a : M.toStarSubalgebra) :
    modularAction hc hs t (modularAction hc hs (-t) a) = a := by
  rw [← modularAction_symm, StarAlgEquiv.apply_symm_apply]

end VonNeumannAlgebra
