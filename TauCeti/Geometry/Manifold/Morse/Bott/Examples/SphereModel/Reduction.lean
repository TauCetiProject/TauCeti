/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.SphereModel.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Reduction

/-!
# Reducing the four-component sphere to its finite model

For `f = 5z/4 - z³` on the round sphere the critical components are, in increasing order of
value, the circle `C₀`, the south pole `S`, the north pole `N` and the circle `C₃`, of
negative-normal ranks `0, 2, 0, 1`. Its finite Bott model
(`TauCeti.BottChainData.fourComponentSphere`) has the homology of each component as chains, with
the correspondences `C₃ → C₀`, `C₃ → N` and `S → C₀`.

This file reduces Bott data `B` of geometric chains for this function to the finite model. The
trajectories run only out of `S` and `C₃` and only into `C₀` and `N`: `S` is a local maximum and
`C₃` is the top level, so nothing flows into them, while `C₀` is the bottom level and `N` is a local
minimum, so nothing flows out of them. Hence no component both receives and emits trajectories,
and the homological perturbation of `TauCeti.Geometry.Manifold.Morse.Bott.Reduction` introduces no
higher transfer corrections: given contractions of the chains on the components onto their
homology under which the pushforwards of `B` compress to those of the model, the transferred Bott
data are exactly the finite model (`TauCeti.BottChainData.transfer_eq_fourComponentSphere`), and
the Bott complex of `B` contracts onto that of the finite model
(`TauCeti.BottChainData.fourComponentSphereReduction`).

## Main definitions

* `TauCeti.BottChainData.fourComponentSphereReduction`: the special contraction of the Bott
  complex of `B` onto the finite model.

## Main results

* `TauCeti.BottChainData.transfer_eq_fourComponentSphere`: the transferred Bott data are the
  finite model.
-/

public section

namespace TauCeti.BottChainData

open FourComponentSphereComponent

variable {R : Type*} [Ring R] {M : FourComponentSphereComponent → Type*}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)]
  (B : BottChainData R FourComponentSphereComponent M)
  (c : ∀ C, LinearSpecialContraction (B.boundary C)
    (0 : Module.End R (Fin (FourComponentSphereComponent.dim C + 1) → R)))
  (hrank : B.rank = FourComponentSphereComponent.rank)
  (hdim : B.dim = FourComponentSphereComponent.dim)
  (hreceive : ∀ C, B.pushforward C southPole = 0 ∧ B.pushforward C highCircle = 0)
  (hemit : ∀ D, B.pushforward lowCircle D = 0 ∧ B.pushforward northPole D = 0)
  (hcomp : ∀ C D, (c D).proj ∘ₗ B.pushforward C D ∘ₗ (c C).incl =
    (fourComponentSphere R).pushforward C D)

/-- The emitting components `S` and `C₃` get the value `1`, the receiving components `C₀` and `N`
the value `0`. -/
private def emitValue : FourComponentSphereComponent → ℕ
  | southPole | highCircle => 1
  | lowCircle | northPole => 0

include hreceive hemit

/-- The pushforwards lower the value `TauCeti.BottChainData.emitValue`. -/
private theorem pushforward_eq_zero_of_emitValue_le (C D : FourComponentSphereComponent)
    (h : emitValue C ≤ emitValue D) : B.pushforward C D = 0 := by
  cases C <;> cases D <;> simp_all [emitValue]

/-- No component both receives and emits trajectories. -/
private theorem receive_or_emit_eq_zero (E : FourComponentSphereComponent) :
    (∀ C, B.pushforward C E = 0) ∨ ∀ D, B.pushforward E D = 0 := by
  cases E <;> simp_all

include hrank hdim hcomp

/-- **The transferred Bott data of the four-component sphere are its finite model.** Since no
component both receives and emits trajectories, the reduction introduces no higher transfer
corrections, and the transferred pushforwards are the compressions of those of `B`. -/
theorem transfer_eq_fourComponentSphere : B.transfer c = fourComponentSphere R := by
  ext : 1
  · rw [transfer_rank, hrank, fourComponentSphere_rank]
  · rw [transfer_dim, hdim, fourComponentSphere_dim]
  · funext C
    rw [transfer_boundary, fourComponentSphere_boundary]
  · funext C D
    rw [B.transfer_pushforward_eq_comp c emitValue
      (B.pushforward_eq_zero_of_emitValue_le hreceive hemit)
      (B.receive_or_emit_eq_zero hreceive hemit), hcomp]

/-- **The reduction of the four-component sphere to its finite model**: a special contraction of
the Bott complex of geometric chains onto the finite Bott model. -/
noncomputable def fourComponentSphereReduction :
    LinearSpecialContraction B.differential (fourComponentSphere R).differential :=
  (B.reduction c emitValue (B.pushforward_eq_zero_of_emitValue_le hreceive hemit)).copy _ _ _ rfl
    (by rw [B.transfer_eq_fourComponentSphere c hrank hdim hreceive hemit hcomp]) rfl rfl rfl

end TauCeti.BottChainData
