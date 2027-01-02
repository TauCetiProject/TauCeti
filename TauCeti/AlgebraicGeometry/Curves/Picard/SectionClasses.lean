/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.SectionClasses
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ClosedImmersion

/-!
# Injectivity of the section map of a curve of positive genus

Let `X` be a smooth proper geometrically connected curve of positive genus over a field `k`, with
Jacobian `J`. If zero is the only element of `J(k)` divisible by every integer invertible in `k`,
then the section map `κ_X : X(k) → Sect(X/k)` is injective
(`TauCeti.AlgebraicGeometry.eq_of_sectionClass_eq_of_genus_pos`). If `X` has no rational point there
is nothing to prove; otherwise a rational point embeds `X` in `J` by the Abel–Jacobi morphism, and
the section map of `J` is injective.

The hypothesis on the Jacobian holds if `k` has characteristic zero and `J(k)` is finitely generated
(`TauCeti.AddCommGroup.divisibleSubgroup_eq_bot_of_residuallyFinite`), which is the Mordell–Weil
theorem for `J` if `k` is a number field. In genus zero the statement is false: for the projective
line the set `Sect(X/k)` has at most one element.

## References

* J. Stix, *Rational points and arithmetic of fundamental groups*, Lecture Notes in Math.
  **2054**, Springer, 2013.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {Ω k K : Type u} [Field Ω] [IsSepClosed Ω] [Field k] [Field K] [IsSepClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsProper (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
  {x : Spec (.of Ω) ⟶ Limits.pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K)}
  {x' : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Spec (.of k)}

/-- **The section map of a curve of positive genus is injective** if zero is the only rational point
of its Jacobian which is divisible by every integer `n` invertible in the base field. -/
theorem eq_of_sectionClass_eq_of_genus_pos (hg : 0 < X.genus k)
    (hJ : ∀ P : (jacobian (X ↘ Spec (.of k))).Points k,
      (∀ n : ℕ, (n : k) ≠ 0 → ∃ Q, n • Q = P) → P = 0)
    (hx : x ≫ Limits.pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K) = x')
    (hy : x' ≫ (X ↘ Spec (.of k)) = y) {a b : Spec (.of k) ⟶ X}
    {ha : a ≫ (X ↘ Spec (.of k)) = 𝟙 _} {hb : b ≫ (X ↘ Spec (.of k)) = 𝟙 _}
    (h : FiniteEtaleScheme.sectionClass (X ↘ Spec (.of k)) hx hy a ha =
      FiniteEtaleScheme.sectionClass (X ↘ Spec (.of k)) hx hy b hb) : a = b := by
  let hPic := jacobianRepresentableBy (X ↘ Spec (.of k))
  -- The Abel–Jacobi morphism with base point `a` is a closed immersion.
  have : IsClosedImmersion (abelJacobi (X ↘ Spec (.of k)) ha hPic).left :=
    (isClosedImmersion_abelJacobi_iff ha hPic).2 hg
  exact AbelianVariety.eq_of_sectionClass_eq_of_universallyInjective hx hy
    (abelJacobi (X ↘ Spec (.of k)) ha hPic).left (Over.w _) hJ h

end TauCeti.AlgebraicGeometry
