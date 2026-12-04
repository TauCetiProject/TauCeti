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

`TauCeti.AffineGroupSchemeCat.ker_incl_comp_kernelLieEquiv_eq_differential_kernelι` identifies
the differential of the kernel inclusion with the Lie ideal inclusion composed with
`TauCeti.AffineGroupSchemeCat.kernelLieEquiv`, using the affine group-scheme anti-equivalence
and `TauCeti.CommHopfAlgCat.kernelLieEquiv`.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe u v
variable {R : Type u} [CommRing R]

local notation "S" => CommRingCat.of R
local notation "E" => commHopfAlgCatOpEquivAffineGroupSchemeCat S
local notation "Coord" => CategoryTheory.Equivalence.inverse E


namespace AffineGroupSchemeCat

open TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat

/-- The Lie algebra of the scheme-theoretic kernel of `f` is the kernel of its differential,
without a smoothness hypothesis (Milne, *Algebraic Groups*, 10.14). -/
noncomputable def kernelLieEquiv {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    (B : Type v) [CommRing B] [Algebra R B] :
    (kernelObject f).LieAt B ≃ₗ⁅B⁆ LieHom.ker (differential f B) :=
  let e := (CommHopfAlgCat.ofIso (asIso (kernelQuotientLift f))).derivationCompLieEquiv (B := B)
  let φ := ((Coord).map f).unop
  let k := CommHopfAlgCat.kernelLieEquiv (B := B) φ
  let c := LieEquiv.ofEq _ (LieHom.ker (differential f B)).toLieSubalgebra
    (by rw [differential_eq])
  (e.trans k).trans c

/-- Before composing the coordinate pullbacks, the ambient value of `kernelLieEquiv` is the
Hopf-side comparison applied to the pullback along `kernelQuotientLift`. -/
theorem kernelLieEquiv_coe_eq_hopf {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    {B : Type v} [CommRing B] [Algebra R B] (x : (kernelObject f).LieAt B) :
    (↑(kernelLieEquiv f B x) : G.LieAt B) =
      ↑(CommHopfAlgCat.kernelLieEquiv (B := B) ((Coord).map f).unop
        (derivationCompLieHom (kernelQuotientLift f).hom x)) := by
  rw [← asIso_hom (kernelQuotientLift f), ← TauCeti.CommHopfAlgCat.coe_ofIso,
    ← BialgEquiv.derivationCompLieEquiv_apply]
  -- Composition applies the two equivalences in order; the final `LieEquiv.ofEq`
  -- changes only the kernel membership proof, leaving the coerced value unchanged.
  rfl

/-- On elements, `kernelLieEquiv` is the differential of the kernel inclusion. -/
@[simp] theorem kernelLieEquiv_apply_coe {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    {B : Type v} [CommRing B] [Algebra R B] (x : (kernelObject f).LieAt B) :
    (↑(kernelLieEquiv f B x) : G.LieAt B) = differential (kernelι f) B x := by
  have hφ := congrArg _root_.CommHopfAlgCat.Hom.hom (kernelQuotientLift_fac f)
  rw [CommHopfAlgCat.hom_comp, hom_mkQuotient] at hφ
  rw [kernelLieEquiv_coe_eq_hopf, CommHopfAlgCat.kernelLieEquiv_apply_coe,
    HopfIdeal.quotientLieHom_apply]
  rw [← derivationCompLieHom_apply, ← LieHom.comp_apply, ← derivationCompLieHom_comp,
    hφ, differential_eq]

/-- The comparison `kernelLieEquiv` commutes with the inclusion into the source Lie algebra. -/
@[simp] theorem ker_incl_comp_kernelLieEquiv_eq_differential_kernelι {G H : AffineGroupSchemeCat S}
    (f : G ⟶ H) (B : Type v) [CommRing B] [Algebra R B] :
    (LieHom.ker (differential f B)).incl.comp (kernelLieEquiv f B).toLieHom =
      differential (kernelι f) B := by
  ext x : 1
  exact kernelLieEquiv_apply_coe f x

/-- Pulling a Lie ideal element back to the affine kernel and applying the differential of
the inclusion recovers the element in the ambient Lie algebra. -/
@[simp] theorem differential_kernelι_kernelLieEquiv_symm {G H : AffineGroupSchemeCat S}
    (f : G ⟶ H)
    {B : Type v} [CommRing B] [Algebra R B] (x : LieHom.ker (differential f B)) :
    differential (kernelι f) B ((kernelLieEquiv f B).symm x) = (x : G.LieAt B) := by
  rw [← kernelLieEquiv_apply_coe, LieEquiv.apply_symm_apply]

end AffineGroupSchemeCat
end TauCeti
