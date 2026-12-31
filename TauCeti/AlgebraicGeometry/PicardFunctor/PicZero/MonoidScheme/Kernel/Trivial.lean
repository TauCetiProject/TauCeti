/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.UniversalCharacter
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Kernel.Injective
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Affine
import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup.HopfSpec

/-!
# Detecting an isogeny kernel by its universal character

For an isogeny of abelian varieties over a field, injectivity of Picard-zero pullback
kills every character. Testing at the spectrum of the finite convolution dual makes the
universal character trivial and proves that the full kernel is trivial. Compare the
classical dual exact sequence in Milne, *Abelian Varieties*, I, Theorem 9.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
  TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
  [IsProper G.hom] [GeometricallyIntegral G.hom]
  [IsProper H.hom] [GeometricallyIntegral H.hom] {f : G ⟶ H} [IsMonHom f]

/-- If pullback on rigidified Picard-zero classes is injective on every test scheme, the
scheme-theoretic kernel of an isogeny is trivial. This detects the full kernel, including
nonreduced kernels of inseparable isogenies. -/
theorem isIso_kernel_structure_of_picardZeroPullback_injective
    (hf : IsIsogeny (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f))
    (hinj : ∀ T : Over (Spec (.of k)),
      Function.Injective ((f.rigidifiedPicardZeroFunctorPullback).app (op T))) :
    IsIso (kernel (Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f)).X.hom := by
  have : IsCommMonObj G := isCommMonObj_of_isProper_of_geometricallyIntegral G
  let g := Grp.homMk (A := Grp.mk G) (B := Grp.mk H) f
  have : IsFinite g.hom.hom.left := hf.isFinite
  have : Flat g.hom.hom.left := hf.flat
  have : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have : LocallyOfFinitePresentation g.hom.hom.left := inferInstance
  let K := FiniteFlatCommGroupScheme.ofKernel g
  let K' := (FiniteFlatCommGroupScheme.toAffine (.of k)).obj K
  let A := FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebra k K'
  let e : (hopfSpec (.of k)).obj (op A.obj) ≅ kernel g :=
    FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraGrpIso k K' ≪≫
      eqToIso ((FiniteFlatCommGroupScheme.toAffine_obj_obj_obj (.of k) K).trans
        (FiniteFlatCommGroupScheme.grpMk_ofKernel g))
  let D := ConvolutionDual k A
  let s : Spec (.of D) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k D))
  let A' := CommHopfAlgCat.baseChange (K := D) A.obj
  let e' : (hopfSpec (.of D)).obj (op A') ≅ kernel ((Over.pullback s).mapGrp.map g) :=
    (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := D) A.obj).symm ≪≫
      (Over.pullback s).mapGrp.mapIso e ≪≫ kernelBaseChangeIso s g
  let x : GroupLike D A' := ConvolutionDual.universalGroupLike k A
  have hχ : e'.inv ≫ x.hopfSpecCharacter = 0 :=
    kernelCharacter_eq_zero_of_picardZeroPullback_injective hf (Over.mk s) (hinj (Over.mk s)) _
  have hx : x.hopfSpecCharacter = 0 := by
    simpa only [Iso.hom_inv_id_assoc, comp_zero] using congrArg (e'.hom ≫ ·) hχ
  have hx' : x = 1 := (GroupLike.hopfSpecCharacter_injective A')
    (hx.trans (GroupLike.hopfSpecCharacter_one A').symm)
  have hA : Function.Bijective (algebraMap k A) :=
    ConvolutionDual.bijective_algebraMap_of_universalGroupLike_eq_one k A
      (congrArg GroupLike.val hx')
  have := isIso_hopfSpec_structure_of_bijective A.obj hA
  have : IsIso e.inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map e.inv))
  rw [← e.inv.hom.hom.w]
  infer_instance

end

end TauCeti.GroupScheme
