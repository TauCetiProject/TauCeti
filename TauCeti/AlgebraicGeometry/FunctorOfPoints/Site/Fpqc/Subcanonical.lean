/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Sheaf
public import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.Algebra.Category.Ring.EqualizerPushout
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits

/-!
# Subcanonicity of the algebraic affine fpqc and fppf sites

Representables preserve products. For the remaining equalizer condition in
`TauCeti.CommAlgCat.isSheaf_fpqcTopology_iff`, Mathlib's
`CommRingCat.Opposite.effectiveEpi_of_faithfullyFlat` gives descent of the underlying ring
map. Its compatibility with the base ring can be checked after the faithfully flat map.
This gives subcanonicity without passing to schemes.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- Every representable on the affine test category is an fpqc sheaf. -/
instance fpqcTopology_subcanonical : (fpqcTopology R).Subcanonical := by
  refine .of_isSheaf_yoneda_obj _ fun X ↦ (isSheaf_fpqcTopology_iff _).mpr ⟨inferInstance, ?_⟩
  intro A B f hf x hx
  let U := forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  have := CommRingCat.Opposite.effectiveEpi_of_faithfullyFlat (U.map f).op hf
  have h := ((IsPushout.of_hasPushout f f).map U).op.flip
  have hw : (pushout.inl f f).op ≫ x = (pushout.inr f f).op ≫ x := hx
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair (U.map f).op h
    (U.map x.unop).op (by
      rw [← op_comp, ← op_comp, ← U.map_comp, ← U.map_comp]
      exact congrArg (fun a ↦ (U.map a.unop).op) hw)
  have hcomp (z : X.unop) : f (g.unop.hom z) = x.unop z :=
    congrArg (fun a ↦ a.unop.hom z) hg
  let y : X.unop ⟶ A := CommAlgCat.ofHom {
    toRingHom := g.unop.hom
    commutes' := fun r ↦ hf.injective ((hcomp (algebraMap R X.unop r)).trans
      ((x.unop.hom.commutes r).trans (f.hom.commutes r).symm)) }
  have hy : y ≫ f = x.unop := by
    ext z
    exact hcomp z
  refine ⟨y.op, Quiver.Hom.unop_inj hy, fun z hz ↦ ?_⟩
  have := ConcreteCategory.mono_of_injective f hf.injective
  exact Quiver.Hom.unop_inj ((cancel_mono f).mp ((congrArg Quiver.Hom.unop hz).trans hy.symm))

/-- Every representable on the affine test category is an algebraic fppf sheaf. -/
instance fppfTopologyAlgebraic_subcanonical : (fppfTopologyAlgebraic R).Subcanonical :=
  .of_le (fppfTopologyAlgebraic_le_fpqcTopology R)

end TauCeti.CommAlgCat
