/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.Descent.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Proper homogeneous quotients over a field

For a smooth affine group of finite type over a field, a represented fppf homogeneous quotient
is proper exactly when the closed subgroup geometrically contains a Borel subgroup. For a smooth
closed subgroup this is equivalent to parabolicity. Base change identifies the geometric fibre
of the representing scheme with the geometric homogeneous quotient, and the properness criterion
descends by faithful flatness.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
-/

public section

open CategoryTheory AlgebraicGeometry MorphismProperty
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

/-- Over any field, a scheme representing the fppf quotient of a smooth affine group of finite
type by a closed subgroup is proper if and only if the subgroup contains a Borel subgroup after
base change to an algebraic closure. The inequality `I' ≤ B` is the reverse inclusion of
subgroups, where `I'` is the base change of `I`. -/
theorem isProper_overHom_iff_exists_le_isBorelOverAlgClosed_baseChange {k : Type u} [Field k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k G]
    (I : HopfIdeal k G)
    {X : Over (Spec (CommRingCat.of k))}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X) :
    IsProper X.hom ↔
      ∃ B : HopfIdeal (AlgebraicClosure k)
          (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) G).obj,
        IsBorelOverAlgClosed _ _ B ∧ CommHopfAlgCat.baseChangeHopfIdeal I ≤ B := by
  let K := AlgebraicClosure k
  let G' := FiniteTypeCommHopfAlgCat.baseChange (K := K) G
  let I' := CommHopfAlgCat.baseChangeHopfIdeal (K := K) I
  have hfpqc : ((@Surjective ⊓ @Flat ⊓ @QuasiCompact) : MorphismProperty Scheme)
      (Spec.algebraMap k K) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  let _ : IsReduced G' := isReduced_of_smooth K (K ⊗[k] G)
  let e' := _root_.CommHopfAlgCat.fppfHomogeneousQuotientIsoPointsSheafBaseChange K G.obj I e
  exact (pullback_snd_iff (P := @IsProper) (f := X.hom) hfpqc).symm.trans
    (isProper_overHom_iff_exists_le_isBorelOverAlgClosed (G := G') I' e')

/-- Over any field, a smooth closed subgroup of a smooth affine group of finite type is parabolic
if and only if the scheme representing its fppf homogeneous quotient is proper. -/
theorem isProper_overHom_iff_isParabolic {k : Type u} [Field k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k G]
    (I : HopfIdeal k G)
    (hI : smoothCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G I).obj)
    {X : Over (Spec (CommRingCat.of k))}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X) :
    IsProper X.hom ↔ IsParabolic k G.obj I := by
  exact (isProper_overHom_iff_exists_le_isBorelOverAlgClosed_baseChange I e).trans
    ((and_iff_right hI).symm.trans (isParabolic_iff k G.obj I).symm)

end TauCeti.HopfIdeal
