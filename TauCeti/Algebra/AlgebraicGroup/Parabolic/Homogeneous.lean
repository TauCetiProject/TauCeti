/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Orbit
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Projectivity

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

None of this depends on the chosen point: the stabilizers of two rational points are conjugate
(`TauCeti.SchemeAction.exists_conjugate_stabilizerHopfIdeal_eq`), so the stabilizer is smooth,
respectively parabolic, at one rational point exactly when it is at every rational point
(`TauCeti.SchemeAction.smoothCommHopfAlgProperty_quotient_stabilizerHopfIdeal_iff` and
`TauCeti.SchemeAction.isParabolic_stabilizerHopfIdeal_iff`). These two statements
need neither reducedness nor an algebraically closed field. The smoothness comparison holds
for closed sections over any commutative ring, without a finite-type hypothesis.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 7.11 and 7.15, Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§21–23.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.SchemeAction

universe u

section Conjugate

variable {R : Type u} [CommRing R] (G : _root_.CommHopfAlgCat.{u} R)
  {X : Over (Spec (CommRingCat.of R))}
  [ModObj ((Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of R))) X]
  {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X}
  (y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X)

/-- **Smoothness of the stabilizer does not depend on the point.** If closed sections `x` and `y`
lie in the same `G(R)`-orbit, the scheme-theoretic stabilizer of `y` is smooth
exactly when that of `x` is, since the two stabilizers are conjugate. -/
theorem smoothCommHopfAlgProperty_quotient_stabilizerHopfIdeal_iff
    [IsClosedImmersion x.left] [IsClosedImmersion y.left]
    (hy : ∃ g : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (Spec (CommRingCat.of G)).asOver (Spec (CommRingCat.of R)), g • x = y) :
    smoothCommHopfAlgProperty R
        (_root_.CommHopfAlgCat.quotient G (stabilizerHopfIdeal G y)) ↔
      smoothCommHopfAlgProperty R
        (_root_.CommHopfAlgCat.quotient G (stabilizerHopfIdeal G x)) := by
  obtain ⟨g, hg⟩ := exists_conjugate_stabilizerHopfIdeal_eq G y hy
  exact (smoothCommHopfAlgProperty R).prop_iff_of_iso
    (_root_.CommHopfAlgCat.isoMk (HopfIdeal.quotientConjugationEquiv _ _ g hg.symm))

end Conjugate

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

end TauCeti.SchemeAction
