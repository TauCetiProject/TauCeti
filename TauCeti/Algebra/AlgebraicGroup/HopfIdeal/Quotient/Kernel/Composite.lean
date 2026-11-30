/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.BaseChange

/-!
# Kernels of composite affine group morphisms

For affine group morphisms `G → H → Q`, restriction gives `ker(G → Q) → ker(H → Q)`.
Its scheme-theoretic kernel is `ker(G → H)`. If `G → H` is faithfully flat and finitely
presented, so is this restriction, giving the short exact sequence of kernels in the fppf
topology. We construct the restriction in Hopf coordinates and identify its kernel ideal.

All statements hold over an arbitrary commutative base ring, including for nonreduced groups.
The coordinates of the restriction are obtained by base change along the quotient defining
`ker(H → Q)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, exact sequences of affine groups.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H K L : _root_.CommHopfAlgCat.{v} R}

/-- The coordinate morphism of the restriction `ker(Spec L → Spec H) → ker(Spec K → Spec H)`
of the group morphism represented by `g`. -/
@[expose] noncomputable def kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    quotient K (kernelHopfIdeal f) ⟶ quotient L (kernelHopfIdeal (f ≫ g)) :=
  quotientMap (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g (by rw [← kernelHopfIdeal_comp])

/-- `kernelCompositeMap` is the quotient map induced by `g` between kernel quotients. -/
theorem kernelCompositeMap_eq_quotientMap (f : H ⟶ K) (g : K ⟶ L) :
    kernelCompositeMap f g =
      quotientMap (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g
        (by rw [← kernelHopfIdeal_comp]) :=
  rfl

/-- The restriction on kernels sends a quotient representative to the class of its image. -/
@[simp]
theorem kernelCompositeMap_mk (f : H ⟶ K) (g : K ⟶ L) (x : K) :
    (kernelCompositeMap f g).hom (Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal x) =
      Ideal.Quotient.mk (kernelHopfIdeal (f ≫ g)).toIdeal (g.hom x) :=
  quotientMap_mk (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g _ x

/-- Restriction to kernels commutes with their inclusions into the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    mkQuotient K (kernelHopfIdeal f) ≫ kernelCompositeMap f g =
      g ≫ mkQuotient L (kernelHopfIdeal (f ≫ g)) :=
  mkQuotient_comp_quotientMap (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g _

/-- Restriction along the identity is the identity after identifying its target quotient. -/
@[simp]
theorem kernelCompositeMap_id (f : H ⟶ K) :
    kernelCompositeMap f (𝟙 K) =
      eqToHom (congrArg (quotient K)
        (congrArg kernelHopfIdeal (Category.comp_id f)).symm) := by
  apply mkQuotient_hom_ext
  rw [mkQuotient_comp_kernelCompositeMap, Category.id_comp]
  exact (mkQuotient_comp_eqToHom (congrArg kernelHopfIdeal (Category.comp_id f))).symm

/-- Successive restrictions agree with restriction along the composite, after identifying
the target quotients by associativity. -/
@[simp]
theorem kernelCompositeMap_comp {M : _root_.CommHopfAlgCat.{v} R}
    (f : H ⟶ K) (g : K ⟶ L) (h : L ⟶ M) :
    kernelCompositeMap f g ≫ kernelCompositeMap (f ≫ g) h =
      kernelCompositeMap f (g ≫ h) ≫ eqToHom (congrArg (quotient M)
        (congrArg kernelHopfIdeal (Category.assoc f g h)).symm) := by
  apply mkQuotient_hom_ext
  simp only [← Category.assoc, mkQuotient_comp_kernelCompositeMap]
  simp only [Category.assoc, mkQuotient_comp_kernelCompositeMap, mkQuotient_comp_eqToHom]

/-- The kernel of the restriction on composite kernels is the original kernel, viewed as a
closed subgroup of the composite kernel. -/
@[simp]
theorem kernelHopfIdeal_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    kernelHopfIdeal (kernelCompositeMap f g) =
      (kernelHopfIdeal g).map (mkQuotient L (kernelHopfIdeal (f ≫ g))).hom :=
  kernelHopfIdeal_quotientMap (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g
    (by rw [← kernelHopfIdeal_comp])

/-- The scheme-theoretic kernel of the restriction on composite kernels is isomorphic to
the original kernel, including its possibly nonreduced scheme structure. -/
noncomputable def kernelCompositeKernelIso (f : H ⟶ K) (g : K ⟶ L) :
    quotient (quotient L (kernelHopfIdeal (f ≫ g)))
        (kernelHopfIdeal (kernelCompositeMap f g)) ≅ quotient L (kernelHopfIdeal g) :=
  (kernelQuotientMapIsoOfLe (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g
    (by rw [← kernelHopfIdeal_comp]) (kernelHopfIdeal_comp_le f g)).symm

/-- The kernel identification respects the inclusion into the composite kernel. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelCompositeKernelIso_hom (f : H ⟶ K) (g : K ⟶ L) :
    mkQuotient (quotient L (kernelHopfIdeal (f ≫ g)))
        (kernelHopfIdeal (kernelCompositeMap f g)) ≫ (kernelCompositeKernelIso f g).hom =
      quotientMapOfLe L (kernelHopfIdeal_comp_le f g) := by
  dsimp only [kernelCompositeKernelIso]
  rw [Iso.symm_hom]
  exact (Iso.comp_inv_eq _).mpr
    (quotientMapOfLe_comp_kernelQuotientMapIsoOfLe_hom
      (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g (by rw [← kernelHopfIdeal_comp])
      (kernelHopfIdeal_comp_le f g)).symm

/-- A faithfully flat affine group morphism remains faithfully flat on composite kernels. -/
theorem faithfullyFlat_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L)
    (hg : g.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    (kernelCompositeMap f g).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  RingHom.FaithfullyFlat.isStableUnderBaseChange.hopfIdealQuotientMap
    RingHom.FaithfullyFlat.respectsIso (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g
    (kernelHopfIdeal_comp f g).symm hg

/-- A finitely presented affine group morphism remains finitely presented on composite kernels. -/
theorem finitePresentation_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L)
    (hg : g.hom.toAlgHom.toRingHom.FinitePresentation) :
    (kernelCompositeMap f g).hom.toAlgHom.toRingHom.FinitePresentation :=
  RingHom.finitePresentation_isStableUnderBaseChange.hopfIdealQuotientMap
    RingHom.finitePresentation_respectsIso (kernelHopfIdeal f) (kernelHopfIdeal (f ≫ g)) g
    (kernelHopfIdeal_comp f g).symm hg

end TauCeti.CommHopfAlgCat
