/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Tangent

/-!
# Lie algebras of affine group-scheme kernels

`TauCeti.GroupScheme.lie_kernel_inclusion_eq_ker_differential` identifies the differential of
`kernel.ι` with the inclusion of the kernel of the differential, using the affine group-scheme
anti-equivalence and `TauCeti.CommHopfAlgCat.kernelLieEquiv`.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe u v
variable {R : Type u} [CommRing R]

local notation "S" => CommRingCat.of R
local notation "E" => commHopfAlgCatOpEquivAffineGroupSchemeCat S
local notation "Coord" => CategoryTheory.Equivalence.inverse E


namespace GroupScheme

open TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat
open AffineGroupSchemeCat

/-- The Lie algebra of the scheme-theoretic kernel of `f` is the kernel of its differential,
without a smoothness hypothesis (Milne, *Algebraic Groups*, 10.14). -/
noncomputable def kernelLieEquiv {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    (B : Type v) [CommRing B] [Algebra R B] :
    (kernelObject f).LieAt B ≃ₗ⁅B⁆ LieHom.ker (differential f B) :=
  let φ := kernelQuotientLift f
  let d := derivationCompLieHom (B := B) φ.hom
  let dInv := derivationCompLieHom (B := B) (inv φ).hom
  let e : _ ≃ₗ⁅B⁆ _ :=
    { toFun := d
      invFun := dInv
      left_inv := fun x ↦ by
        -- Combine the two pullbacks into pullback along the identity.
        rw [← LieHom.comp_apply, ← derivationCompLieHom_comp, ← CommHopfAlgCat.hom_comp,
          IsIso.inv_hom_id, hom_id_eq_bialgHom_id, derivationCompLieHom_id, LieHom.id_apply]
      right_inv := fun x ↦ by
        -- The opposite composite also pulls back along the identity.
        rw [← LieHom.comp_apply, ← derivationCompLieHom_comp, ← CommHopfAlgCat.hom_comp,
          IsIso.hom_inv_id, hom_id_eq_bialgHom_id, derivationCompLieHom_id, LieHom.id_apply]
      __ := d }
  let k := CommHopfAlgCat.kernelLieEquiv (B := B) ((Coord).map f).unop
  have hd : differential f B = derivationCompLieHom ((Coord).map f).unop.hom := by
    ext x : 1
    exact differential_apply f x
  let c := LieEquiv.ofEq _ (LieHom.ker (differential f B)).toLieSubalgebra (by rw [hd])
  (e.trans k).trans c

/-- The forward map of `kernelLieEquiv` is the Hopf-side comparison after
precomposition with the quotient comparison. -/
@[simp] theorem kernelLieEquiv_apply_coe {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    {B : Type v} [CommRing B] [Algebra R B] (x : (kernelObject f).LieAt B) :
    (↑(kernelLieEquiv f B x) : G.LieAt B) =
      ↑(CommHopfAlgCat.kernelLieEquiv (B := B) ((Coord).map f).unop
        (derivationCompLieHom (kernelQuotientLift f).hom x)) := by
  dsimp only [kernelLieEquiv]
  refine (congrArg Subtype.val (LieEquiv.trans_apply _ _ x)).trans ?_
  refine (LieEquiv.ofEq_apply _ _ _ _).trans ?_
  exact congrArg (fun y : (derivationCompLieHom (B := B) ((Coord).map f).unop.hom).ker ↦
    (y : G.LieAt B)) (LieEquiv.trans_apply _ _ x)

/-- The comparison `kernelLieEquiv` commutes with the inclusion into the source Lie algebra. -/
@[simp] theorem lie_kernel_inclusion_eq_ker_differential {G H : AffineGroupSchemeCat S}
    (f : G ⟶ H) (B : Type v) [CommRing B] [Algebra R B] :
    (LieHom.ker (differential f B)).incl.comp (kernelLieEquiv f B).toLieHom =
      differential (kernelι f) B := by
  have hφ := congrArg _root_.CommHopfAlgCat.Hom.hom (kernelQuotientLift_fac f)
  rw [CommHopfAlgCat.hom_comp, hom_mkQuotient] at hφ
  ext x : 1
  -- In the ambient Lie algebra the comparison pulls back along the quotient map.
  rw [LieHom.comp_apply, LieEquiv.coe_coe, LieIdeal.incl_apply, kernelLieEquiv_apply_coe,
    CommHopfAlgCat.kernelLieEquiv_apply_coe, HopfIdeal.quotientLieHom_apply]
  -- Compose the pullbacks and use the factorization of the coordinate map.
  rw [← derivationCompLieHom_apply, ← LieHom.comp_apply, ← derivationCompLieHom_comp,
    hφ, differential_apply]

/-- Pulling a Lie ideal element back to the affine kernel and applying the differential of
the inclusion recovers the element in the ambient Lie algebra. -/
@[simp↓] theorem kernelLieEquiv_symm_apply {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    {B : Type v} [CommRing B] [Algebra R B] (x : LieHom.ker (differential f B)) :
    differential (kernelι f) B ((kernelLieEquiv f B).symm x) = (x : G.LieAt B) := by
  rw [← lie_kernel_inclusion_eq_ker_differential, LieHom.comp_apply, LieEquiv.coe_coe,
    LieEquiv.apply_symm_apply, LieIdeal.incl_apply]

end GroupScheme
end TauCeti
