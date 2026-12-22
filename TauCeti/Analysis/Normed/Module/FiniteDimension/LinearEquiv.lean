/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Linear automorphisms of a finite-dimensional normed space as continuous linear maps

Let `E` be a finite-dimensional normed space over a complete nontrivially normed field `𝕜`. Every
linear automorphism of `E` is continuous, so the group `E ≃ₗ[𝕜] E` maps to the normed algebra
`E →L[𝕜] E` by a monoid homomorphism, `LinearEquiv.toContinuousLinearMapMonoidHom`.

The linear automorphisms carry the forward-and-inverse topology of
`TauCeti/Topology/Algebra/Module/GeneralLinearGroup.lean`, in which they form a topological group.
In finite dimension over a complete field, inversion is continuous on the invertible operators, so
this topology is already induced by the forward operator: the map above is a topological embedding
(`LinearEquiv.isEmbedding_toContinuousLinearMapMonoidHom`). Thus a subgroup of `E ≃ₗ[𝕜] E` is
compact exactly when its operators form a compact subset of `E →L[𝕜] E`.

## Main definitions

* `LinearEquiv.toContinuousLinearMapMonoidHom`: a linear automorphism of a finite-dimensional
  normed space, as a continuous linear map.

## Main results

* `LinearEquiv.isEmbedding_toContinuousLinearMapMonoidHom`: this map is a topological embedding
  of the linear automorphisms, with their forward-and-inverse topology, into `E →L[𝕜] E`.
* The `ContinuousSMul` instance: the linear automorphisms act continuously on `E`, and hence so
  does every subgroup of them.
-/

public section

open Topology

namespace LinearEquiv

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Linear automorphisms as continuous linear maps**: a linear automorphism of a
finite-dimensional normed space over a complete field is continuous, and this gives a monoid
homomorphism `(E ≃ₗ[𝕜] E) →* (E →L[𝕜] E)`. -/
noncomputable def toContinuousLinearMapMonoidHom : (E ≃ₗ[𝕜] E) →* (E →L[𝕜] E) :=
  (Module.End.toContinuousLinearMap E).toMonoidHom.comp automorphismGroup.toLinearMapMonoidHom

/-- `LinearEquiv.toContinuousLinearMapMonoidHom` applies the linear automorphism. -/
@[simp]
theorem toContinuousLinearMapMonoidHom_apply (e : E ≃ₗ[𝕜] E) (x : E) :
    toContinuousLinearMapMonoidHom e x = e x :=
  (rfl)

/-- `LinearEquiv.toContinuousLinearMapMonoidHom` is injective. -/
theorem toContinuousLinearMapMonoidHom_injective :
    Function.Injective (toContinuousLinearMapMonoidHom : (E ≃ₗ[𝕜] E) →* (E →L[𝕜] E)) :=
  fun _ _ h => LinearEquiv.ext fun x => by simpa using DFunLike.congr_fun h x

/-- **The forward operator determines the topology of the linear automorphisms**: in finite
dimension over a complete field, `LinearEquiv.toContinuousLinearMapMonoidHom` is a topological
embedding of `E ≃ₗ[𝕜] E`, with its forward-and-inverse topology, into `E →L[𝕜] E`. Inversion is
continuous on the invertible operators of the complete normed algebra `E →L[𝕜] E`, so the inverse
operator is a continuous function of the forward one. -/
theorem isEmbedding_toContinuousLinearMapMonoidHom :
    IsEmbedding (toContinuousLinearMapMonoidHom : (E ≃ₗ[𝕜] E) →* (E →L[𝕜] E)) := by
  -- The module topology on `Module.End 𝕜 E` agrees with the norm topology on `E →L[𝕜] E`.
  have : IsModuleTopology 𝕜 (E →L[𝕜] E) := isModuleTopologyOfFiniteDimensional
  have : CompleteSpace (E →L[𝕜] E) := FiniteDimensional.completeSpace 𝕜 _
  have := IsModuleTopology.toContinuousAdd 𝕜 (Module.End 𝕜 E)
  have := IsModuleTopology.toContinuousSMul 𝕜 (Module.End 𝕜 E)
  let ψ := Module.End.toContinuousLinearMap (𝕜 := 𝕜) E
  let ψh : Module.End 𝕜 E ≃ₜ (E →L[𝕜] E) :=
    { toEquiv := ψ.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap ψ.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap ψ.symm.toLinearMap }
  -- The invertible endomorphisms embed into `Module.End 𝕜 E`: their inverse is
  -- `ψ⁻¹ ∘ Ring.inverse ∘ ψ`, continuous on the invertible elements.
  have hval : IsEmbedding (Units.val : (Module.End 𝕜 E)ˣ → Module.End 𝕜 E) := by
    refine Units.isEmbedding_val_mk' (f := fun T => ψ.symm (Ring.inverse (ψ T)))
      (fun T hT => ?_) fun u => ?_
    · obtain ⟨u, rfl⟩ := hT
      have hinv : ContinuousAt (fun T => Ring.inverse (ψ T)) (u : Module.End 𝕜 E) :=
        ContinuousAt.comp (g := Ring.inverse)
          (NormedRing.inverse_continuousAt (Units.map (ψ : Module.End 𝕜 E →* E →L[𝕜] E) u))
          ψh.continuous.continuousAt
      exact (ψh.symm.continuous.continuousAt.comp hinv).continuousWithinAt
    · change ψ.symm (Ring.inverse ((Units.map (ψ : Module.End 𝕜 E →* E →L[𝕜] E) u :
        (E →L[𝕜] E)ˣ) : E →L[𝕜] E)) = _
      rw [Ring.inverse_unit, Units.coe_map_inv]
      exact ψ.symm_apply_apply _
  -- The forward-and-inverse topology is transported from the invertible endomorphisms.
  have hfwd : IsEmbedding (fun e : E ≃ₗ[𝕜] E => (e : Module.End 𝕜 E)) := by
    convert hval.comp TauCeti.generalLinearContinuousMulEquiv.symm.toHomeomorph.isEmbedding
      using 1
    funext e
    exact (TauCeti.coe_generalLinearContinuousMulEquiv_symm_apply e).symm
  exact ψh.isEmbedding.comp hfwd

/-- `LinearEquiv.toContinuousLinearMapMonoidHom` is continuous. -/
@[fun_prop]
theorem continuous_toContinuousLinearMapMonoidHom :
    Continuous (toContinuousLinearMapMonoidHom : (E ≃ₗ[𝕜] E) →* (E →L[𝕜] E)) :=
  isEmbedding_toContinuousLinearMapMonoidHom.continuous

/-- **Linear automorphisms act continuously** on a finite-dimensional normed space: evaluation
`(e, x) ↦ e x` is jointly continuous. -/
instance : ContinuousSMul (E ≃ₗ[𝕜] E) E :=
  ⟨((continuous_toContinuousLinearMapMonoidHom.comp continuous_fst).clm_apply
    continuous_snd).congr fun _ => rfl⟩

end LinearEquiv
