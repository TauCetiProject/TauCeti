/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.ReducedSuspension
public import TauCeti.Topology.Homotopy.HomotopyGroup.Suspension

/-!
# The suspension homomorphism of spheres

Let `Sⁿ` be the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))`, pointed at its north pole, and
`n ≥ 1`. The suspension map `σ : Sⁿ × I → Sⁿ⁺¹` (`TauCeti.sphereSuspensionMap`) collapses
`Sⁿ × ∂I ∪ {north pole} × I` to the north pole, so it descends to the reduced suspension, where
it is the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹` (`TauCeti.cubeSphereReducedSuspensionHomeomorph`).
Composing the suspension homomorphism `πₘ₊₁(Sⁿ) →* πₘ₊₂(ΣSⁿ)` (`HomotopyGroup.suspension`) with
it gives the **suspension homomorphism of spheres**

`E : πₘ₊₁(Sⁿ) →* πₘ₊₂(Sⁿ⁺¹)`, `[p] ↦ [(y, s) ↦ σ (p y, s)]`

(`TauCeti.sphereSuspensionHom`, `TauCeti.sphereSuspensionHom_eq_mapHom_comp_suspension`), the
suspension coordinate `s` last. It sends the class `ιₙ` of the collapse `Iⁿ → Sⁿ` of the boundary
of the cube to `ιₙ₊₁` (`TauCeti.sphereSuspensionHom_sphereGenLoopClass`), since `σ` reads the cube
maps with the interval coordinate last.

## Main declarations

* `TauCeti.sphereSuspensionHom`: the suspension homomorphism `πₘ₊₁(Sⁿ) →* πₘ₊₂(Sⁿ⁺¹)`.
* `TauCeti.sphereSuspensionHom_mk`: its value on the class of a generalized loop.
* `TauCeti.sphereSuspensionHom_sphereGenLoopClass`: it sends `ιₙ` to `ιₙ₊₁`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.2 (the
  suspension homomorphism and the Freudenthal suspension theorem).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.
-/

public section

noncomputable section

open Metric
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

variable (n : ℕ) [NeZero n]

/-- The **suspension homomorphism of spheres** `E : πₘ₊₁(Sⁿ) →* πₘ₊₂(Sⁿ⁺¹)`, sending the class of
a generalized loop `p` to the class of `(y, s) ↦ σ (p y, s)`, where `σ : Sⁿ × I → Sⁿ⁺¹` is the
suspension map and `s` is the last cube coordinate (`TauCeti.sphereSuspensionHom_mk`). It is the
suspension homomorphism `πₘ₊₁(Sⁿ) →* πₘ₊₂(ΣSⁿ)` followed by the map induced by the homeomorphism
`ΣSⁿ ≃ₜ Sⁿ⁺¹` (`TauCeti.sphereSuspensionHom_eq_mapHom_comp_suspension`). -/
def sphereSuspensionHom (m : ℕ) :
    π_ (m + 1) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n) →*
      π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (sphereNorthPole (n + 1)) :=
  (HomotopyGroup.mapHom (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap
    (by rw [Homeomorph.coe_toContinuousMap, cubeSphereReducedSuspensionHomeomorph_basepoint])).comp
    (HomotopyGroup.suspension _ _ m)

/-- The suspension homomorphism of spheres is the suspension homomorphism `πₘ₊₁(Sⁿ) →* πₘ₊₂(ΣSⁿ)`
followed by the map induced by the homeomorphism `ΣSⁿ ≃ₜ Sⁿ⁺¹`. -/
theorem sphereSuspensionHom_eq_mapHom_comp_suspension (m : ℕ) :
    sphereSuspensionHom n m =
      (HomotopyGroup.mapHom (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap
        (by rw [Homeomorph.coe_toContinuousMap,
          cubeSphereReducedSuspensionHomeomorph_basepoint])).comp
        (HomotopyGroup.suspension _ _ m) :=
  (rfl)

variable {n} in
/-- The suspension homomorphism of spheres sends the class of `p` to the class of any generalized
loop `q` with `q (y, s) = σ (p y, s)`, where `s` is the last cube coordinate. -/
theorem sphereSuspensionHom_mk {m : ℕ}
    (p : Ω^ (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphereNorthPole n))
    (q : Ω^ (Fin (m + 2)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)
      (sphereNorthPole (n + 1)))
    (hq : ∀ t, q t = sphereSuspensionMap n (p (Fin.init t), t (Fin.last (m + 1)))) :
    sphereSuspensionHom n m (⟦p⟧ : π_ (m + 1) _ _) = (⟦q⟧ : π_ (m + 2) _ _) := by
  -- `sphereSuspensionHom` is the map induced by the homeomorphism after the suspension
  refine (congrArg (HomotopyGroup.map (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap _)
    (HomotopyGroup.suspension_mk m p)).trans ?_
  rw [HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ by
    rw [GenLoop.map_apply, GenLoop.suspension_apply, Homeomorph.coe_toContinuousMap,
      cubeSphereReducedSuspensionHomeomorph_mk, hq])

/-- **The suspension of `ιₙ` is `ιₙ₊₁`**: the suspension homomorphism sends the class of the
collapse `Iⁿ → Sⁿ` of the boundary of the cube to the class of the collapse `Iⁿ⁺¹ → Sⁿ⁺¹`. -/
@[simp]
theorem sphereSuspensionHom_sphereGenLoopClass (m : ℕ) :
    sphereSuspensionHom (m + 1) m (sphereGenLoopClass (m + 1)) = sphereGenLoopClass (m + 2) := by
  rw [sphereGenLoopClass_def, sphereGenLoopClass_def]
  exact sphereSuspensionHom_mk _ _ fun t ↦ by
    rw [sphereGenLoop_apply, sphereGenLoop_apply, sphereSuspensionMap_cubeToSphere,
      Fin.snoc_init_self]

end TauCeti
