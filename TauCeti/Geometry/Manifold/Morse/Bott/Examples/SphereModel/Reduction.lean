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

This file takes Bott data `B` with the ranks and dimensions of the sphere's components
(`hrank`, `hdim`) whose pushforwards are assumed to vanish outside the expected trajectory
pattern: nothing flows into `S` or `C₃` (`hreceive`) and nothing flows out of `C₀` or `N`
(`hemit`). Geometrically this is the pattern of the trajectories of `f`, which motivates these
hypotheses: `S` is a local maximum and `C₃` is the top level, while `C₀` is the bottom level and
`N` is a local minimum. The file does not prove that Bott data of geometric chains satisfy them.

Under these hypotheses no component both receives and emits trajectories, so the homological
perturbation of `TauCeti.Geometry.Manifold.Morse.Bott.Reduction` introduces no higher transfer
corrections. Given contractions of the chains on the components onto their homology under which
the pushforwards of `B` compress to those of the model (`hcomp`), the transferred Bott data are
exactly the finite model (`TauCeti.BottChainData.transfer_eq_fourComponentSphere`), and the total
Bott differential of `B` on `∏_C M C` has a special contraction onto the Bott differential of the
finite model (`TauCeti.BottChainData.fourComponentSphereReduction`). This is a contraction of
ungraded endomorphisms: its compatibility with the total-degree grading of the Bott complexes is
not established here.

## Main definitions

* `TauCeti.BottChainData.fourComponentSphereReduction`: the special contraction of the Bott
  differential of `B` onto that of the finite model.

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

include hreceive hemit

/-- Under `hreceive` and `hemit`, no component both receives and emits trajectories. -/
private theorem receive_or_emit_eq_zero (E : FourComponentSphereComponent) :
    (∀ C, B.pushforward C E = 0) ∨ ∀ D, B.pushforward E D = 0 := by
  cases E <;> simp_all

include hrank hdim hcomp

/-- **The transferred Bott data of the four-component sphere are its finite model.** If `B` has the
sphere's ranks and dimensions, its pushforwards vanish outside the sphere's trajectory pattern
(`hreceive`, `hemit`) and compress to those of the model under `c` (`hcomp`), then the transferred
Bott data are the finite model: no component both receives and emits trajectories, so the
reduction introduces no higher transfer corrections. -/
theorem transfer_eq_fourComponentSphere : B.transfer c = fourComponentSphere R := by
  ext : 1
  · rw [transfer_rank, hrank, fourComponentSphere_rank]
  · rw [transfer_dim, hdim, fourComponentSphere_dim]
  · funext C
    rw [transfer_boundary, fourComponentSphere_boundary]
  · funext C D
    rw [B.transfer_pushforward_eq_comp c (B.receive_or_emit_eq_zero hreceive hemit), hcomp]

/-- **The reduction of the four-component sphere to its finite model**: under the hypotheses of
`TauCeti.BottChainData.transfer_eq_fourComponentSphere`, a special contraction of the total Bott
differential of `B` on `∏_C M C` onto the Bott differential of the finite model. It is a
contraction of ungraded endomorphisms; compatibility with the total-degree grading is not
established here. -/
noncomputable def fourComponentSphereReduction :
    LinearSpecialContraction B.differential (fourComponentSphere R).differential :=
  (B.reduction c B.emitValue
    (B.pushforward_eq_zero_of_emitValue_le (B.receive_or_emit_eq_zero hreceive hemit))).copy
    _ _ _ rfl (by rw [B.transfer_eq_fourComponentSphere c hrank hdim hreceive hemit hcomp])
    rfl rfl rfl

/-- The inclusion of the reduction of the four-component sphere is `i - h X i`. -/
@[simp]
theorem fourComponentSphereReduction_incl :
    (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).incl =
      (B.diagonalContraction c).incl - (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).incl :=
  by rw [fourComponentSphereReduction, LinearSpecialContraction.copy_incl, reduction_incl]

/-- The projection of the reduction of the four-component sphere is `p - p X h`. -/
@[simp]
theorem fourComponentSphereReduction_proj :
    (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).proj =
      (B.diagonalContraction c).proj - (B.diagonalContraction c).proj ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy :=
  by rw [fourComponentSphereReduction, LinearSpecialContraction.copy_proj, reduction_proj]

/-- The homotopy of the reduction of the four-component sphere is `h - h X h`. -/
@[simp]
theorem fourComponentSphereReduction_homotopy :
    (B.fourComponentSphereReduction c hrank hdim hreceive hemit hcomp).homotopy =
      (B.diagonalContraction c).homotopy - (B.diagonalContraction c).homotopy ∘ₗ
        (B.diagonalContraction c).perturbationSeries B.trajectoryDifferential ∘ₗ
          (B.diagonalContraction c).homotopy :=
  by rw [fourComponentSphereReduction, LinearSpecialContraction.copy_homotopy, reduction_homotopy]

end TauCeti.BottChainData
