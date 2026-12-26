/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyRegular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Genus drop forces a closed nonsmooth point

Let `F / k` have exact constants. If its genus drops after an algebraic extension of constants,
every proper integral curve with function field `F` has a
closed nonsmooth point. The point is supplied as a codimension-one point, so it can be passed
to the point–place dictionary of a regular model. No perfectness or rationality assumption
is imposed.

Indeed, a curve smooth everywhere would be geometrically integral: smoothness gives geometric
reducedness, and exact constants then give geometric integrality. The genus of its function
field would be unchanged under extension of constants. The Jacobson property of a curve over
a field ensures that failure of smoothness occurs at a closed point.

Since smoothness over a field is geometric regularity
(`AlgebraicGeometry.Scheme.Hom.smooth_iff_isRegular_pullback_of_perfectField`), such a curve is not
geometrically regular either: its base change to every perfect extension field is not a regular
scheme. This applies to the regular proper model of `y ^ 2 = x ^ p - t` over `𝔽_p(t)` for an odd
prime `p`, whose genus drops to `0` after adjoining `t ^ (1 / p)`
(`TauCeti.GenusDrop.genus_lt_genus`).

## Main results

* `AlgebraicGeometry.Scheme.not_smooth_of_genus_lt`: a genus drop rules out smoothness.
* `AlgebraicGeometry.Scheme.exists_codimensionOnePoint_notMem_smoothLocus_of_genus_lt`: a genus
  drop forces a codimension-one nonsmooth point.
* `AlgebraicGeometry.Scheme.not_isRegular_pullback_of_genus_lt`: a genus drop rules out geometric
  regularity.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §3, p. 5.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section 3.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]
  {F : Type*} [Field F] [Algebra k F]
  {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  {E : Type*} [Field E] [Algebra K E] [Algebra F E] [Algebra k E]
  [IsScalarTower k K E] [IsScalarTower k F E]

/-- A drop of the function-field genus after algebraic extension of constants rules out
smoothness of every proper integral curve with that function field. A smooth curve with exact
constants would be geometrically integral, and its genus would be unchanged by every extension of
constants. -/
theorem not_smooth_of_genus_lt (e : F ≃ₐ[k] X.functionField) (hk : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) (hlt : TauCeti.genus K E < TauCeti.genus k F) :
    ¬ Smooth (X ↘ Spec (.of k)) := by
  intro hs
  have := X.geometricallyIntegral_of_isIntegrallyClosedIn_functionField
    (hk.of_ringEquiv (RingEquiv.refl k) e.toRingEquiv e.commutes)
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq _
      (IsCurveOver.topologicalKrullDim_eq_one k)
  have := TauCeti.AlgebraicGeometry.isEmpty_algEquiv_functionField_of_genus_lt (X := X) h hlt
  exact isEmptyElim e

/-- A drop of the function-field genus after algebraic extension of constants forces a
codimension-one nonsmooth point on every proper integral curve with that function field.
The constants are exact; neither the curve nor the extension of constants is assumed smooth
or separable. -/
theorem exists_codimensionOnePoint_notMem_smoothLocus_of_genus_lt
    (e : F ≃ₐ[k] X.functionField) (hk : IsIntegrallyClosedIn k F)
    (h : TauCeti.constantCompositum F K E = ⊤) (hlt : TauCeti.genus K E < TauCeti.genus k F) :
    ∃ p : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      (p : X) ∉ (X ↘ Spec (.of k)).smoothLocus := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have hns := X.not_smooth_of_genus_lt e hk h hlt
  have hex : ∃ p ∈ closedPoints X, p ∉ (X ↘ Spec (.of k)).smoothLocus := by
    by_contra! hall
    exact hns ((X ↘ Spec (.of k)).smooth_of_closedPoints_subset_smoothLocus hall)
  obtain ⟨p, hp, hpn⟩ := hex
  have hpη : p ≠ genericPoint X := by
    intro heq
    have hc : IsClosed ({genericPoint X} : Set X) := heq ▸ hp
    have hsingle (q : X) : q = genericPoint X :=
      (genericPoint_specializes q).mem_closed hc rfl
    have : Subsingleton X := ⟨fun a b ↦ (hsingle a).trans (hsingle b).symm⟩
    exact @not_subsingleton X (IsCurveOver.nontrivial k X) this
  exact ⟨⟨p, (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
    (IsCurveOver.topologicalKrullDim_eq_one k).le).mpr hpη⟩, hpn⟩

/-- **A genus drop rules out geometric regularity.** If the genus of the function field drops
after an algebraic extension of constants, then no proper integral curve `X` with that function
field is geometrically regular: its base change `X ×_k Spec L` to any perfect extension field
`L / k` is not a regular scheme, although `X` itself may be regular. -/
theorem not_isRegular_pullback_of_genus_lt (e : F ≃ₐ[k] X.functionField)
    (hk : IsIntegrallyClosedIn k F) (h : TauCeti.constantCompositum F K E = ⊤)
    (hlt : TauCeti.genus K E < TauCeti.genus k F) (L : Type u) [Field L] [Algebra k L]
    [PerfectField L] :
    ¬ TauCeti.AlgebraicGeometry.IsRegular
      (pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
  ((X ↘ Spec (.of k)).smooth_iff_isRegular_pullback_of_perfectField L).not.mp
    (X.not_smooth_of_genus_lt e hk h hlt)

end AlgebraicGeometry.Scheme
