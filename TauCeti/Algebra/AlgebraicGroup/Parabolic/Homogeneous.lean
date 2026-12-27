/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Orbit
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Projectivity
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Iso

/-!
# Stabilizers of proper homogeneous varieties

Let a reduced affine group of finite type over an algebraically closed field act transitively
on the rational points of a reduced scheme locally of finite type. The scheme is proper
exactly when a point's scheme-theoretic stabilizer contains a Borel subgroup. If that stabilizer
is smooth, this is equivalent to parabolicity. These statements apply to the given scheme and
action, using the orbit comparison with the native fppf quotient by the stabilizer.

In particular, proper homogeneous schemes in this setting are projective. Smoothness of the
stabilizer is needed only to express the criterion as parabolicity: in positive characteristic
a proper homogeneous variety can have a non-smooth stabilizer.

This classifies projective homogeneous varieties by parabolic subgroups
(`TauCeti.SchemeAction.isProper_and_smooth_stabilizerHopfIdeal_iff_exists_isParabolicOverAlgClosed_iso_isModHom`):
a reduced homogeneous scheme is proper with smooth stabilizer exactly when it is equivariantly
isomorphic to a scheme representing `G/P`, with its quotient action, for a parabolic `P`.
Conversely, every such `G/P` is of this kind: it is smooth
(`CommHopfAlgCat.smooth_overHom_of_fppfHomogeneousQuotient_iso`), projective
(`TauCeti.HopfIdeal.isProjectiveOver_iff_isParabolicOverAlgClosed`), homogeneous
(`CommHopfAlgCat.exists_smul_representedQuotientProjection_one_eq`), and the stabilizer of each
of its rational points is parabolic
(`CommHopfAlgCat.isParabolicOverAlgClosed_stabilizerHopfIdeal_iff`).

None of this depends on the chosen point: the stabilizers of two rational points in the same
`G(k)`-orbit are conjugate (`TauCeti.SchemeAction.exists_conjugate_stabilizerHopfIdeal_eq`), so
the stabilizer is smooth, respectively parabolic, at one exactly when it is at the other
(`TauCeti.SchemeAction.smoothCommHopfAlgProperty_quotient_stabilizerHopfIdeal_iff` and
`TauCeti.SchemeAction.isParabolic_stabilizerHopfIdeal_iff`). In the transitive setting above
this covers every rational point. These two comparisons need neither reducedness nor an
algebraically closed field; the smoothness comparison holds for closed sections in the same
`G(R)`-orbit over any commutative ring, without a finite-type hypothesis.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 7.11 and 7.15, Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§21–23.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemeAction

universe u

section Parabolic

variable {k : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)
  {X : Over (Spec (CommRingCat.of k))}
  [ModObj ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k))) X]
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- **Parabolicity of the stabilizer does not depend on the point.** If rational points `x` and `y`
lie in the same `G(k)`-orbit, the scheme-theoretic stabilizer of `y` is
geometrically parabolic exactly when that of `x` is, since the two stabilizers are conjugate.
Parabolicity is tested after base change to an algebraic closure of `k`. -/
theorem isParabolic_stabilizerHopfIdeal_iff
    (hy : ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)), g • x = y) :
    HopfIdeal.IsParabolic k G.obj (stabilizerHopfIdeal G.obj y) ↔
      HopfIdeal.IsParabolic k G.obj (stabilizerHopfIdeal G.obj x) := by
  obtain ⟨g, hg⟩ := exists_conjugate_stabilizerHopfIdeal_eq G.obj y hy
  rw [← hg]
  exact HopfIdeal.isParabolic_conjugate_iff _ g

end Parabolic

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced G]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]
  [ModObj ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)))
    (X.asOver (Spec (CommRingCat.of k)))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))] [IsReduced X]
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X.asOver (Spec (CommRingCat.of k)))
  (htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      X.asOver (Spec (CommRingCat.of k)),
    ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      (Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)), g • x = y)

include htrans

/-- A reduced homogeneous scheme is proper exactly when its scheme-theoretic stabilizer
contains a Borel subgroup. No smoothness assumption on the stabilizer is required. -/
theorem isProper_iff_exists_le_isBorelOverAlgClosed_stabilizerHopfIdeal :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      ∃ B : HopfIdeal k G, HopfIdeal.IsBorelOverAlgClosed k G B ∧
        stabilizerHopfIdeal G.obj x ≤ B := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  exact HopfIdeal.isProper_overHom_iff_exists_le_isBorelOverAlgClosed _
    (fppfHomogeneousQuotientStabilizerIso G.obj x htrans)

/-- Properness and projectivity agree for a reduced homogeneous scheme of a reduced affine
group of finite type over an algebraically closed field. -/
theorem isProjectiveOver_iff_isProper_of_transitive :
    X.IsProjectiveOver k ↔ IsProper (X ↘ Spec (CommRingCat.of k)) := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  exact CommHopfAlgCat.isProjectiveOver_iff_isProper_of_fppfHomogeneousQuotient_iso G.obj
    (stabilizerHopfIdeal G.obj x) (fppfHomogeneousQuotientStabilizerIso G.obj x htrans)

/-- A reduced homogeneous scheme with smooth scheme-theoretic stabilizer is proper exactly
when that stabilizer is parabolic. The ambient affine group need not be reductive. -/
theorem isProper_iff_isParabolicOverAlgClosed_stabilizerHopfIdeal
    (hsmooth : smoothCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (stabilizerHopfIdeal G.obj x)).obj) :
    IsProper (X ↘ Spec (CommRingCat.of k)) ↔
      HopfIdeal.IsParabolicOverAlgClosed k G (stabilizerHopfIdeal G.obj x) := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  exact HopfIdeal.isProper_overHom_iff_isParabolicOverAlgClosed _ hsmooth
    (fppfHomogeneousQuotientStabilizerIso G.obj x htrans)

/-- **Classification of projective homogeneous varieties by parabolic subgroups.** A reduced
homogeneous scheme is proper with smooth scheme-theoretic stabilizer exactly when it is
equivariantly isomorphic to a scheme representing `G/P`, with its quotient action, for a
parabolic subgroup `P`. The ambient affine group need not be reductive. -/
theorem isProper_and_smooth_stabilizerHopfIdeal_iff_exists_isParabolicOverAlgClosed_iso_isModHom :
    IsProper (X ↘ Spec (CommRingCat.of k)) ∧
        smoothCommHopfAlgProperty k
          (FiniteTypeCommHopfAlgCat.quotient G (stabilizerHopfIdeal G.obj x)).obj ↔
      ∃ (I : HopfIdeal k G) (Y : Over (Spec (CommRingCat.of k)))
        (eY : CommHopfAlgCat.fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf Y),
        HopfIdeal.IsParabolicOverAlgClosed k G I ∧
          let := CommHopfAlgCat.representedQuotientModObj G.obj I eY
          ∃ e : X.asOver (Spec (CommRingCat.of k)) ≅ Y,
            IsModHom ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k))) e.hom := by
  let : IsReduced (X.asOver (Spec (CommRingCat.of k))).left := inferInstanceAs (IsReduced X)
  constructor
  · -- `X` itself represents `G/N` for the stabilizer `N`, which is parabolic.
    rintro ⟨hproper, hsmooth⟩
    refine ⟨_, _, fppfHomogeneousQuotientStabilizerIso G.obj x htrans,
      (isProper_iff_isParabolicOverAlgClosed_stabilizerHopfIdeal G x htrans hsmooth).mp hproper,
      ?_⟩
    exact (CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal G.obj
      x htrans _).mpr ⟨1, HopfIdeal.conjugate_one _⟩
  · -- An equivariant isomorphism with `G/P` makes the stabilizer a conjugate of `P`.
    rintro ⟨I, Y, eY, hI, he⟩
    obtain ⟨g, hg⟩ :=
      (CommHopfAlgCat.exists_iso_isModHom_iff_exists_conjugate_eq_stabilizerHopfIdeal G.obj
        x htrans eY).mp he
    have hpar : HopfIdeal.IsParabolicOverAlgClosed k G (stabilizerHopfIdeal G.obj x) :=
      hg ▸ hI.conjugate g
    exact ⟨(isProper_iff_isParabolicOverAlgClosed_stabilizerHopfIdeal G x htrans
      hpar.smooth).mpr hpar, hpar.smooth⟩

end TauCeti.SchemeAction

namespace CommHopfAlgCat

open TauCeti

universe u

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {I : HopfIdeal k G} {X : Over (Spec (CommRingCat.of k))}
  (e : fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X)
  [ModObj ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k))) X]
  [IsModHom ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection G.obj I e)]

include e in
/-- **The stabilizers of `G/P` are parabolic exactly when `P` is.** On a scheme representing
`G/P` with its quotient action, the scheme-theoretic stabilizer of any rational point is
parabolic exactly when `P` is, since it is a conjugate of `P`. -/
theorem isParabolicOverAlgClosed_stabilizerHopfIdeal_iff
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    HopfIdeal.IsParabolicOverAlgClosed k G (SchemeAction.stabilizerHopfIdeal G.obj x) ↔
      HopfIdeal.IsParabolicOverAlgClosed k G I := by
  obtain ⟨g, hg⟩ := exists_conjugate_eq_stabilizerHopfIdeal e x
  rw [← hg]
  exact HopfIdeal.isParabolicOverAlgClosed_conjugate_iff I g

end CommHopfAlgCat
