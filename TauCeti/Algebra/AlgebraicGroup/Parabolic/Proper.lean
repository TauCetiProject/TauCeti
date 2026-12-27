/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Descent.Proper

/-!
# Proper homogeneous quotients over a field

For a smooth affine group of finite type over a field, a smooth closed subgroup is parabolic
exactly when its represented fppf homogeneous quotient is proper. Base change identifies the
geometric fibre of the representing scheme with the geometric homogeneous quotient. The criterion
over an algebraically closed field then descends by faithful flatness.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
-/

public section

open CategoryTheory AlgebraicGeometry MorphismProperty

namespace TauCeti.HopfIdeal

universe u

/-- Over any field, a smooth closed subgroup of a smooth affine group of finite type is parabolic
if and only if the scheme representing its fppf homogeneous quotient is proper. -/
theorem isProper_overHom_iff_isParabolic {k : Type u} [Field k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k G]
    (I : HopfIdeal k G)
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj)
    {X : Over (Spec (CommRingCat.of k))}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X) :
    IsProper X.hom ↔ IsParabolic k G.obj I := by
  let K := AlgebraicClosure k
  let G' := FiniteTypeCommHopfAlgCat.baseChange (K := K) G
  let I' := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
  let f := CommRingCat.ofHom (algebraMap k K)
  have hflat := (flat_and_surjective_SpecMap_iff f).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hfpqc : ((@Surjective ⊓ @Flat ⊓ @QuasiCompact) : MorphismProperty Scheme) (Spec.map f) :=
    ⟨⟨hflat.2, hflat.1⟩, inferInstance⟩
  have hsmooth : Algebra.Smooth K G' :=
    (FiniteTypeCommHopfAlgCat.smooth_baseChange_iff (H := G)).mpr inferInstance
  let : IsReduced G' :=
    isReduced_of_smoothCommHopfAlgProperty ((smoothCommHopfAlgProperty_iff G'.obj).mpr hsmooth)
  have hI' : smoothCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.quotient G' I').obj :=
    (smoothCommHopfAlgProperty_quotient_baseChange_iff I).mpr hI
  let e' := _root_.CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheafBaseChange K G.obj I e
  exact (pullback_snd_iff (P := @IsProper) (f := X.hom) hfpqc).symm.trans
    ((isProper_overHom_iff_isParabolicOverAlgClosed (G := G') I' hI' e').trans
      (isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj I).symm)

end TauCeti.HopfIdeal
