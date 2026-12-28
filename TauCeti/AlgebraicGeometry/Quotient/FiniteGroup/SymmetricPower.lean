/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FiberPower
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Symmetric powers of schemes

The symmetric power of a scheme over a base is the quotient of its ordered fibre
power by coordinate permutations. If invariant affine opens cover the fibre power,
maps over the base factor through the projection exactly when they are invariant.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)

/-- The quotient of the ordered power by coordinate permutations, with its map to the base. -/
def symmetricPower : Over S :=
  Over.mk (InvariantQuotient.desc (tensorPowPermAction f n) (tensorPow (Over.mk f) n).hom
    (tensorPowPermAction_comp_hom f n))

/-- The underlying scheme of the symmetric power is the invariant quotient. -/
theorem symmetricPower_left :
    (symmetricPower f n).left = InvariantQuotient.quotient (tensorPowPermAction f n) :=
  (rfl)

/-- The structure morphism of the symmetric power is the descent of the ordered power's
structure morphism. -/
-- The transport identifies the opaque symmetric power's underlying scheme with the quotient.
theorem symmetricPower_hom :
    (symmetricPower f n).hom =
      eqToHom (symmetricPower_left f n) ≫
        InvariantQuotient.desc (tensorPowPermAction f n) (tensorPow (Over.mk f) n).hom
          (tensorPowPermAction_comp_hom f n) := by
  -- Inside this module the transport is an identity; specify its endpoints before rewriting.
  rw [show eqToHom (symmetricPower_left f n) = 𝟙 _ from eqToHom_refl _ _]
  exact (Category.id_comp _).symm

variable (cover : InvariantQuotient.HasInvariantAffineCover (tensorPowPermAction f n))

/-- The quotient projection from ordered tuples to the symmetric power. -/
def symmetricPowerProjection : tensorPow (Over.mk f) n ⟶ symmetricPower f n :=
  Over.homMk (InvariantQuotient.projection _ cover)
    (InvariantQuotient.projection_desc cover _ _)

/-- The underlying map of the symmetric-power projection is the invariant quotient projection,
transported to the symmetric power's underlying scheme. -/
theorem symmetricPowerProjection_left :
    (symmetricPowerProjection f n cover).left =
      InvariantQuotient.projection (tensorPowPermAction f n) cover ≫
        eqToHom (symmetricPower_left f n).symm := by
  -- Inside this module the transport is an identity; specify its endpoints before rewriting.
  rw [show eqToHom (symmetricPower_left f n).symm = 𝟙 _ from eqToHom_refl _ _]
  exact (Category.comp_id _).symm

instance : Surjective (symmetricPowerProjection f n cover).left :=
  inferInstanceAs (Surjective (InvariantQuotient.projection (tensorPowPermAction f n) cover))

instance : IsIntegralHom (symmetricPowerProjection f n cover).left :=
  inferInstanceAs (IsIntegralHom (InvariantQuotient.projection (tensorPowPermAction f n) cover))

instance : Epi (symmetricPowerProjection f n cover).left :=
  inferInstanceAs (Epi (InvariantQuotient.projection (tensorPowPermAction f n) cover))

/-- Permuting a tuple leaves its image in the symmetric power unchanged. -/
@[reassoc (attr := simp)]
theorem tensorPow_perm_comp_symmetricPowerProjection (σ : Equiv.Perm (Fin n)) :
    tensorPow.perm (Over.mk f) σ ≫ symmetricPowerProjection f n cover =
      symmetricPowerProjection f n cover := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, symmetricPowerProjection_left]
  have h := InvariantQuotient.asIso_hom_projection cover σ⁻¹
  simp only [tensorPowPermAction_asIso_hom, inv_inv] at h
  rw [← Category.assoc, h]

/-- Maps over the base out of a symmetric power are determined on ordered tuples. -/
theorem symmetricPower.hom_ext {Y : Over S} {a b : symmetricPower f n ⟶ Y}
    (h : symmetricPowerProjection f n cover ≫ a = symmetricPowerProjection f n cover ≫ b) :
    a = b := by
  apply Over.OverMorphism.ext
  apply InvariantQuotient.hom_ext cover
  have hleft := congrArg (fun g ↦ g.left) h
  rw [Over.comp_left, Over.comp_left] at hleft
  exact hleft

/-- Descend a permutation-invariant map over the base through the symmetric power. -/
def symmetricPower.desc {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    symmetricPower f n ⟶ Y :=
  let g := InvariantQuotient.desc (tensorPowPermAction f n) s.left
    (tensorPowPermAction_comp_left f n s hs)
  Over.homMk g (InvariantQuotient.hom_ext cover (calc
    _ = s.left ≫ Y.hom := InvariantQuotient.projection_desc_assoc cover _ _ _
    _ = (tensorPow (Over.mk f) n).hom := Over.w s
    _ = _ := (Over.w (symmetricPowerProjection f n cover)).symm))

/-- On underlying schemes, symmetric-power descent is invariant-quotient descent after
identifying the symmetric power's underlying scheme with the quotient. -/
theorem symmetricPower.desc_left {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    (symmetricPower.desc f n cover s hs).left =
      eqToHom (symmetricPower_left f n) ≫
        InvariantQuotient.desc (tensorPowPermAction f n) s.left
          (tensorPowPermAction_comp_left f n s hs) := by
  -- Inside this module the transport is an identity; specify its endpoints before rewriting.
  rw [show eqToHom (symmetricPower_left f n) = 𝟙 _ from eqToHom_refl _ _]
  exact (Category.id_comp _).symm

/-- The descended map agrees with the original invariant map on ordered tuples. -/
@[reassoc (attr := simp)]
theorem symmetricPowerProjection_comp_desc {Y : Over S}
    (s : tensorPow (Over.mk f) n ⟶ Y) (hs : ∀ σ, tensorPow.perm (Over.mk f) σ ≫ s = s) :
    symmetricPowerProjection f n cover ≫ symmetricPower.desc f n cover s hs = s := by
  apply Over.OverMorphism.ext
  exact InvariantQuotient.projection_desc cover _ _

include cover in
/-- A symmetric power of a separated scheme with an invariant affine cover is separated. -/
theorem isSeparated_symmetricPower_hom [IsSeparated f] :
    IsSeparated (symmetricPower f n).hom := by
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  have : IsSeparated ((symmetricPowerProjection f n cover).left ≫ (symmetricPower f n).hom) := by
    rw [Over.w (symmetricPowerProjection f n cover)]
    exact inferInstanceAs (IsSeparated (tensorPow (Over.mk f) n).hom)
  exact IsSeparated.of_comp_surjective (symmetricPowerProjection f n cover).left _

end

end TauCeti.AlgebraicGeometry
