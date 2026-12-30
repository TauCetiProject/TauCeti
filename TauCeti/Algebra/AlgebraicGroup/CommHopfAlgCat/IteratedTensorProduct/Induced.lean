/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.WreathProduct
public import TauCeti.GroupTheory.Perm.WreathProduct.ChangeTransversal
public import TauCeti.GroupTheory.Perm.WreathProduct.Naturality
public import TauCeti.Topology.Algebra.Group.WreathProduct.Monomial

/-!
# Induced actions on powers of an affine group

Let `U` be a subgroup of finite index of a group `W`, and let `U` act on an affine group
`G = Spec H` over `R` through `ρ : U →* Aut H`. The **induced action** is an action of `W` on the
power of `G` with the index set `W ⧸ U`. It depends on a choice of a representative `r t` of each
coset `t`, and on points it is

`(w • p) t = ρ (r t⁻¹ * w * r (w⁻¹ • t)) • p (w⁻¹ • t)`.

## Main definitions

* `CommHopfAlgCat.inducedAction ρ s`: the induced action on the coordinate ring, for a left
  transversal `s` of `U`.

## Main results

* `CommHopfAlgCat.includeFactor_inducedAction`: the action on the factors of the coordinate ring.
* `TauCeti.CommHopfAlgCat.pointsAction_inducedAction`: the action on points.
* `CommHopfAlgCat.ker_inducedAction`: for a nontrivial group `G` the kernel is the normal core of
  the kernel of `ρ`.
* `CommHopfAlgCat.isOpen_ker_inducedAction`: the kernel is open if `U` and the kernel of `ρ` are
  open.
* `CommHopfAlgCat.changeTransversal_mul_inducedAction`: the induced actions for two transversals are
  conjugate.
-/

public section

open CategoryTheory TauCeti Subgroup

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{max u w} R} {W : Type*} [Group W]
  {U : Subgroup W} [Finite (W ⧸ U)]

/-- **The induced action** of `W` on the coordinate ring of the power `G ^ (W ⧸ U)`, for an action
`ρ` of the subgroup `U` on `G = Spec H` and a left transversal `s` of `U`. -/
noncomputable def inducedAction (ρ : U →* Aut H) (s : U.LeftTransversal) :
    W →* Aut (tensorPower R H (W ⧸ U)) :=
  (wreathTensorPower R H (W ⧸ U)).comp ((WreathProduct.map ρ).comp (U.monomialHom s))

variable (ρ : U →* Aut H) (s : U.LeftTransversal)

/-- The induced action is the action of the wreath product through the monomial homomorphism. -/
theorem inducedAction_apply (w : W) :
    inducedAction ρ s w =
      wreathTensorPower R H (W ⧸ U) (WreathProduct.map ρ (U.monomialHom s w)) :=
  (rfl)

/-- The induced action sends the factor `t` of the coordinate ring to the factor `w • t`. -/
@[reassoc (attr := simp)]
theorem includeFactor_inducedAction (w : W) (t : W ⧸ U) :
    includeFactor R (fun _ : W ⧸ U ↦ H) t ≫ (inducedAction ρ s w).asIso.hom =
      (ρ ((U.monomialHom s w).left (w • t))).asIso.hom ≫
        includeFactor R (fun _ : W ⧸ U ↦ H) (w • t) := by
  rw [inducedAction_apply, includeFactor_wreathTensorPower.{u, w}, WreathProduct.map_left,
    WreathProduct.map_right, monomialHom_right]

/-- **The kernel of the induced action** on a power of a nontrivial affine group is the normal core
of the kernel of `ρ`. -/
theorem ker_inducedAction (h : ¬ Function.Surjective (algebraMap R H)) :
    (inducedAction ρ s).ker = (ρ.ker.map U.subtype).normalCore := by
  rw [inducedAction, MonoidHom.ker_comp_of_injective _ _ (wreathTensorPower_injective.{u, w} h),
    ker_map_comp_monomialHom]

variable {ρ} in
/-- The kernel of the induced action is open if `U` is open and an open subgroup of `U` acts
trivially on `G`. -/
theorem isOpen_ker_inducedAction [TopologicalSpace W] [SeparatelyContinuousMul W]
    (hU : IsOpen (U : Set W)) (hρ : IsOpen (ρ.ker : Set U)) :
    IsOpen ((inducedAction ρ s).ker : Set W) :=
  isOpen_mono ((Subgroup.ker_le_comap _ _).trans (MonoidHom.comap_ker _ _).le)
    (U.isOpen_ker_map_comp_monomialHom hU hρ s)

variable (s' : U.LeftTransversal)

/-- **Independence of the transversal.** The induced actions for two transversals are conjugate by
the automorphism of the coordinate ring of `G ^ (W ⧸ U)` that acts on the factor `t` through the
quotient of the two representatives of `t`. -/
theorem changeTransversal_mul_inducedAction (w : W) :
    wreathTensorPower R H _ (WreathProduct.map ρ (U.monomialChangeTransversal s s')) *
        inducedAction ρ s' w =
      inducedAction ρ s w *
        wreathTensorPower R H _ (WreathProduct.map ρ (U.monomialChangeTransversal s s')) := by
  simp only [inducedAction_apply, ← map_mul, monomialChangeTransversal_mul_monomialHom]

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

open _root_.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{max u w} R} {W : Type*} [Group W]
  {U : Subgroup W} [Finite (W ⧸ U)] (ρ : U →* Aut H) (s : U.LeftTransversal)

/-- **The induced action on points**: the component of `w • p` at the coset `t` is
`ρ (r t⁻¹ * w * r (w⁻¹ • t)) • p (w⁻¹ • t)`, where `r` gives the representatives in `s`. -/
@[simp↓]
theorem pointsAction_inducedAction {A : Type v} [CommRing A] [Algebra R A] (w : W)
    (p : WithConv (tensorPower R H (W ⧸ U) →ₐ[R] A)) (t : W ⧸ U) :
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H)
        (pointsAction (inducedAction ρ s) A w p) t =
      pointsAction ρ A ((U.monomialHom s w).left t)
        (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R A) (fun _ : W ⧸ U ↦ H) p
          (w⁻¹ • t)) := by
  rw [inducedAction, pointsAction_comp, MonoidHom.comp_apply, pointsAction_wreathTensorPower,
    MonoidHom.comp_apply, WreathProduct.map_left, WreathProduct.map_right, monomialHom_right_inv]
  exact DFunLike.congr_fun (pointsAction_congr (by simp) A) _

end TauCeti.CommHopfAlgCat
