/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Sheaf
public import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.Algebra.Category.Ring.EqualizerPushout
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits

/-!
# Subcanonicity of the algebraic affine fpqc site

Every representable functor on the affine site satisfies fpqc descent. For a fixed
`R`-algebra `A`, compatible maps from `A` to the algebras of an fpqc cover glue uniquely
to a map from `A` to the covered algebra. In particular, the affine line represents the
structure presheaf, so `TauCeti.CommAlgCat.fpqcTopology_subcanonical` makes it a sheaf.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- Every representable on the affine test category is an fpqc sheaf. -/
instance fpqcTopology_subcanonical : (fpqcTopology R).Subcanonical := by
  -- Representables preserve products. For the equalizer, descend the underlying ring
  -- map by Mathlib's effectiveEpi_of_faithfullyFlat and check R-linearity by injectivity.
  refine .of_isSheaf_yoneda_obj _ fun X ↦ (isSheaf_fpqcTopology_iff _).mpr ⟨inferInstance, ?_⟩
  intro A B f hf x hx
  let U := forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  have := CommRingCat.Opposite.effectiveEpi_of_faithfullyFlat (U.map f).op hf
  have h := ((IsPushout.of_hasPushout f f).map U).op.flip
  simp only [yoneda_obj_map, Quiver.Hom.unop_op] at hx ⊢
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair (U.map f).op h
    (U.map x.unop).op (by
      rw [← op_comp, ← op_comp, ← U.map_comp, ← U.map_comp]
      exact congrArg (fun a ↦ (U.map a.unop).op) hx)
  have hcomp (z : X.unop) : f (g.unop.hom z) = x.unop z := by
    simpa only [unop_comp, Quiver.Hom.unop_op, CommRingCat.hom_comp, RingHom.comp_apply,
      U, _root_.CommAlgCat.forget₂_commRingCat_map, CommRingCat.hom_ofHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using congrArg (fun a ↦ a.unop.hom z) hg
  let y : X.unop ⟶ A := CommAlgCat.ofHom {
    toRingHom := g.unop.hom
    commutes' := fun r ↦ hf.injective ((hcomp (algebraMap R X.unop r)).trans
      ((x.unop.hom.commutes r).trans (f.hom.commutes r).symm)) }
  have hy : y ≫ f = x.unop := by
    ext z
    exact hcomp z
  have hy' : f.op ≫ y.op = x := by rw [← op_comp, hy, Quiver.Hom.op_unop]
  refine ⟨y.op, hy', fun z hz ↦ ?_⟩
  have := ConcreteCategory.mono_of_injective f hf.injective
  exact (cancel_epi f.op).mp (hz.trans hy'.symm)

end TauCeti.CommAlgCat
