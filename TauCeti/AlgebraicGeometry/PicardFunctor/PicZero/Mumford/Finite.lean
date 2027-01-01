/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford.Represented
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Finite
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Ample
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Finiteness of the represented Mumford morphism for relatively ample bundles

If the rigidified Picard-zero functor is represented by a separated scheme, the scheme-theoretic
kernel of the represented Mumford morphism of a relatively ample line bundle with trivial cube class
on a proper group scheme is finite over the base. Its tautological point lies in the pairing
kernel, so the finiteness criterion for a relatively ample class applies. The Mumford morphism
itself is therefore finite.

## References

* D. Mumford, *Abelian Varieties*, §6, Application 1.
* J. S. Milne, *Abelian Varieties* (2008), I, Proposition 8.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {S : Scheme.{u}} {G P : Over S} [GrpObj G]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1)

/-- The scheme-theoretic kernel of the Mumford homomorphism of a relatively ample line bundle with
trivial cube class on a proper group scheme is finite over the base when the Picard-zero
representative is separated. -/
theorem isFinite_kernel_mumfordPicardZeroGroupHom [IsProper G.hom] [IsSeparated P.hom]
    (ha : (LineBundleClass.mk L).IsRelativelyAmple G.hom) :
    IsFinite (Limits.kernel (hP.mumfordPicardZeroGroupHom hc)).X.hom := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let f := hP.mumfordPicardZeroGroupHom hc
  let i := (Limits.kernel.ι f).hom.hom
  have : IsClosedImmersion i.left := isClosedImmersion_kernel_ι_hom_hom_left f
  have : IsProper (Limits.kernel f).X.hom := by
    rw [← i.w]
    infer_instance
  apply isFinite_hom_of_isRelativelyAmple_of_mem_pairingKernel i ha
  apply (hP.comp_mumfordPicardZeroMorphism_eq_one_iff hc i).mp
  simpa only [f, mumfordPicardZeroGroupHom_hom_hom] using kernel_ι_comp_hom f

/-- The represented Mumford morphism of a relatively ample line bundle with trivial cube class on
a proper group scheme is finite whenever the Picard-zero representative is separated over the
base. -/
theorem isFinite_mumfordPicardZeroMorphism [IsProper G.hom] [IsSeparated P.hom]
    (ha : (LineBundleClass.mk L).IsRelativelyAmple G.hom) :
    IsFinite (hP.mumfordPicardZeroMorphism hc).left := by
  let := CommGrpObj.ofRepresentableBy P _ hP
  let f := hP.mumfordPicardZeroGroupHom hc
  have : IsProper f.hom.hom.left := f.hom.hom.isProper_left
  simpa only [f, mumfordPicardZeroGroupHom_hom_hom] using
    (Grp.isFinite_iff_isFinite_kernel f).mpr (hP.isFinite_kernel_mumfordPicardZeroGroupHom hc ha)

end

end CategoryTheory.Functor.RepresentableBy
