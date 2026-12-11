/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Addition
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Smoothness of schemes of effective divisors

For a proper smooth relative curve, a chosen degree-`d`
representative is smooth of relative dimension `d` provided that the divisor functors in
degrees below `d` are representable.

The successor step uses `CategoryTheory.Functor.RepresentableBy.effectiveCartierAddition`.
Local finite presentation descends through this finite flat cover.
`SmoothOfRelativeDimension.of_comp_locallyQuasiFinite_flat_surjective` then gives smoothness
of the prescribed relative dimension.

## References

* The Stacks Project, Tag 0B9I.
-/

public section

open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S}
  [IsProper f] [SmoothOfRelativeDimension 1 f]

/-- If the divisor functors of a proper smooth relative curve are represented in degrees below
`d`, then any representative of its degree-`d` functor is
smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_of_representableBy_relativeEffectiveCartierDegreeSubfunctor
    (d : ℕ) {H : Over S}
    (h : ∀ n < d, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.IsRepresentable)
    (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy H) :
    SmoothOfRelativeDimension d H.hom := by
  induction d generalizing H with
  | zero =>
    let hH : IsTerminal H := IsTerminal.ofUniqueHom (fun _ ↦ e.homEquiv.symm default)
      (fun _ t ↦ e.homEquiv.injective (Subsingleton.elim _ _))
    have : IsIso (Over.mkIdTerminal.from H) :=
      isIso_of_isTerminal hH Over.mkIdTerminal (Over.mkIdTerminal.from H)
    have hIso : IsIso (Over.mkIdTerminal.from H).left := inferInstance
    rw [Over.mkIdTerminal_from_left] at hIso
    infer_instance
  | succ d ih =>
    let F := (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor
    let : F.IsRepresentable := h d (Nat.lt_succ_self d)
    let H₀ := F.reprX
    let e₀ : F.RepresentableBy H₀ := F.representableBy
    have : SmoothOfRelativeDimension d H₀.hom :=
      ih (fun n hn ↦ h n (hn.trans (Nat.lt_succ_self d))) e₀
    let a := e₀.effectiveCartierAddition e
    have : SmoothOfRelativeDimension (d + 1) (a.left ≫ H.hom) := by
      rw [Over.w a, Over.tensorObj_hom]
      simp only [Over.mk_hom]
      have hprod : SmoothOfRelativeDimension (1 + d)
          (pullback.fst H₀.hom f ≫ H₀.hom) := inferInstance
      simpa only [Nat.add_comm 1 d] using hprod
    have : Smooth (a.left ≫ H.hom) := SmoothOfRelativeDimension.smooth (d + 1) _
    have := LocallyOfFinitePresentation.of_comp_isFinite_flat_surjective a.left H.hom
    exact SmoothOfRelativeDimension.of_comp_locallyQuasiFinite_flat_surjective a.left H.hom

end TauCeti.AlgebraicGeometry
