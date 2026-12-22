/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.SmoothRationalCurve
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical

/-!
# Enriques surfaces over an arbitrary field

A scheme `X` over a field `k` is an **Enriques surface** (`TauCeti.AlgebraicGeometry.IsEnriques`)
when it is smooth of relative dimension two, proper and geometrically integral over `k`, its
canonical class `K_X = [Ω²_{X/k}]` is numerically trivial, and `χ(𝒪_X) = 1`. This is the
numerical convention of Schröer, which imposes no condition on the canonical class beyond
numerical triviality: over an algebraically closed field of characteristic two it contains the
classical Enriques surfaces, whose canonical class has order two, as well as the ordinary and
supersingular ones, whose canonical class is trivial. It excludes K3 surfaces (`χ(𝒪_X) = 2`) and
abelian surfaces (`χ(𝒪_X) = 0`), whose canonical class is trivial as well.

Numerical triviality is taken for the surface intersection pairing
`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber`, defined by Euler characteristics of line
bundles, and `χ(𝒪_X)` is the truncated Euler characteristic `Σ_{i<3} (-1)ⁱ dim_k Hⁱ(X, 𝒪_X)`.
On a proper surface over `k` the cohomology of a coherent sheaf is finite-dimensional and vanishes
in degrees at least three, so both agree with their usual meaning. Projectivity is not part of
the definition.

Since `K_X · C = 0` for every curve `C`, the adjunction formula reads `C · C = 2g(C) - 2` on an
Enriques surface. Consequently a smooth rational curve has square `-2`, and over an algebraically
closed field the smooth connected curves of negative square are exactly the smooth rational
curves, the nodal curves of the surface.

## Main declarations

All in the namespace `TauCeti.AlgebraicGeometry`:

* `IsEnriques k X`: `X` is an Enriques surface over `k`;
* `isEnriques_iff`: `X` is an Enriques surface exactly when it satisfies the five defining
  conditions;
* `isEnriques_of_isOfFinOrder`: a smooth projective geometrically integral surface with torsion
  canonical class and `χ(𝒪_X) = 1` is an Enriques surface;
* `IsEnriques.isIntegral`: an Enriques surface is integral;
* `IsEnriques.classIntersectionNumber_canonicalBundle_left_eq_zero`: the canonical class meets
  every class trivially, `K_X · a = 0`;
* `IsEnriques.classIntersectionNumber_self_eq_two_mul_genus_sub_two`: a smooth geometrically
  connected curve on a projective Enriques surface has `C · C = 2g(C) - 2`;
* `IsEnriques.classIntersectionNumber_self_eq_neg_two`: a smooth rational curve `C ≅ ℙ¹_k` has
  `C · C = -2`;
* `IsEnriques.classIntersectionNumber_self_neg_iff_exists_iso_projectiveLine`: over an
  algebraically closed field, a smooth connected curve has negative square exactly when it is
  isomorphic to `ℙ¹_k`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §4,
  pp. 12–13; [arXiv:2004.07025v3](https://arxiv.org/abs/2004.07025v3).
* E. Bombieri, D. Mumford, *Enriques' classification of surfaces in char. p, III*, Invent. Math.
  35 (1976), §3.
* F. Cossec, I. Dolgachev, *Enriques surfaces I*, Progress in Mathematics 76, Birkhäuser, 1989,
  Chapter I, §3.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- A scheme `X` over a field `k` is an **Enriques surface** if it is smooth of relative dimension
two, proper and geometrically integral over `k`, its canonical class `K_X = [Ω²_{X/k}]` is
numerically trivial for the surface intersection pairing, and `χ(𝒪_X) = 1`. Here `χ` is the
truncated Euler characteristic `Σ_{i<3} (-1)ⁱ dim_k Hⁱ(X, 𝒪_X)`, which is the Euler
characteristic on a proper surface. The canonical class need not be torsion of order two:
nonclassical Enriques surfaces in characteristic two have trivial canonical class.
Schröer, *There is no Enriques surface over the integers*, §4. -/
structure IsEnriques : Prop where
  /-- An Enriques surface is smooth of relative dimension two over `k`. -/
  smoothOfRelativeDimension : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))
  /-- An Enriques surface is proper over `k`. -/
  isProper : IsProper (X ↘ Spec (.of k))
  /-- An Enriques surface is geometrically integral over `k`. -/
  geometricallyIntegral : GeometricallyIntegral (X ↘ Spec (.of k))
  /-- The canonical class of an Enriques surface is numerically trivial. -/
  numericallyEquivalent_canonicalBundle_one :
    haveI := smoothOfRelativeDimension
    NumericallyEquivalent k X (LineBundleClass.mk (X.canonicalBundle k 2)) 1
  /-- The structure sheaf of an Enriques surface has Euler characteristic one. -/
  eulerCharBelow_one : LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 = 1

variable {k X}

/-- A scheme over a field is an Enriques surface exactly when it satisfies the five defining
conditions. The smoothness witness provides the canonical bundle in the fourth condition. -/
theorem isEnriques_iff :
    IsEnriques k X ↔ ∃ _ : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k)),
      IsProper (X ↘ Spec (.of k)) ∧ GeometricallyIntegral (X ↘ Spec (.of k)) ∧
        NumericallyEquivalent k X (LineBundleClass.mk (X.canonicalBundle k 2)) 1 ∧
        LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 = 1 :=
  ⟨fun h ↦ ⟨h.smoothOfRelativeDimension, h.isProper, h.geometricallyIntegral,
      h.numericallyEquivalent_canonicalBundle_one, h.eulerCharBelow_one⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- **Surfaces with torsion canonical class.** A smooth projective geometrically integral surface
over `k` whose canonical class has finite order in the Picard group and whose structure sheaf has
Euler characteristic one is an Enriques surface. This covers the classical Enriques surfaces,
with `2K_X = 0`. -/
theorem isEnriques_of_isOfFinOrder [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [GeometricallyIntegral (X ↘ Spec (.of k))]
    (hK : IsOfFinOrder (LineBundleClass.mk (X.canonicalBundle k 2)))
    (hχ : LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 = 1) : IsEnriques k X := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have hX := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)
  exact ⟨‹_›, inferInstance, ‹_›, numericallyEquivalent_one_of_isOfFinOrder k hX.le hK, hχ⟩

namespace IsEnriques

variable (h : IsEnriques k X)
include h

/-- An Enriques surface is an integral scheme. -/
theorem isIntegral : IsIntegral X :=
  have := h.geometricallyIntegral
  GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))

/-- **The canonical class of an Enriques surface is numerically trivial**: `K_X · a = 0` for every
line-bundle class `a`. -/
theorem classIntersectionNumber_canonicalBundle_left_eq_zero (a : LineBundleClass X) :
    haveI := h.smoothOfRelativeDimension
    classIntersectionNumber k X (LineBundleClass.mk (X.canonicalBundle k 2)) a = 0 :=
  numericallyEquivalent_one_right.1 h.numericallyEquivalent_canonicalBundle_one a

/-- **The canonical class of an Enriques surface is numerically trivial**: `a · K_X = 0` for every
line-bundle class `a`. -/
theorem classIntersectionNumber_canonicalBundle_right_eq_zero (a : LineBundleClass X) :
    haveI := h.smoothOfRelativeDimension
    classIntersectionNumber k X a (LineBundleClass.mk (X.canonicalBundle k 2)) = 0 := by
  have := h.smoothOfRelativeDimension
  rw [classIntersectionNumber_comm, h.classIntersectionNumber_canonicalBundle_left_eq_zero]

/-- The determinant `det Ω_{X/k}` of the sheaf of relative differentials represents the canonical
class of an Enriques surface, so it meets every class trivially: `a · det Ω_{X/k} = 0`. This is the
form of the canonical class in the adjunction formulas of
`TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.SmoothRationalCurve`. -/
theorem classIntersectionNumber_mk_det_relativeDifferentials_right_eq_zero (a : LineBundleClass X) :
    haveI := h.smoothOfRelativeDimension
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    classIntersectionNumber k X a (LineBundleClass.mk
      (FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X))) = 0 := by
  have := h.smoothOfRelativeDimension
  rw [← LineBundleClass.mk_canonicalBundle_eq_mk_det k 2,
    h.classIntersectionNumber_canonicalBundle_right_eq_zero]

section Curve

variable [X.IsProjectiveOver k] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)

include hI

/-- **Smooth rational curves on an Enriques surface have square `-2`.** If `C ≅ ℙ¹_k` over `k` is
an effective Cartier divisor on a projective Enriques surface, then `C · C = -2`. -/
theorem classIntersectionNumber_self_eq_neg_two (e : I.subscheme ≅ projectiveLine k)
    [e.hom.IsOver (Spec (.of k))] :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -2 := by
  have := h.smoothOfRelativeDimension
  exact hI.classIntersectionNumber_self_eq_neg_two e
    (h.classIntersectionNumber_mk_det_relativeDifferentials_right_eq_zero _)

variable [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
  [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]

/-- **Adjunction on an Enriques surface.** A smooth geometrically connected effective Cartier
curve `C` on a projective Enriques surface over `k` satisfies `C · C = 2g(C) - 2`. In particular
`C · C ≥ -2`, and `C · C` is even. -/
theorem classIntersectionNumber_self_eq_two_mul_genus_sub_two :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = 2 * (I.subscheme.genus k : ℤ) - 2 := by
  have := h.smoothOfRelativeDimension
  exact hI.classIntersectionNumber_self_eq_two_mul_genus_sub_two
    (h.classIntersectionNumber_mk_det_relativeDifferentials_right_eq_zero _)

/-- **Nodal curves on an Enriques surface.** Over an algebraically closed field `k`, a smooth
connected effective Cartier curve `C` on a projective Enriques surface has negative square exactly
when it is isomorphic to `ℙ¹_k`; its square is then `-2`
(`TauCeti.AlgebraicGeometry.IsEnriques.classIntersectionNumber_self_eq_neg_two`). -/
theorem classIntersectionNumber_self_neg_iff_exists_iso_projectiveLine [IsAlgClosed k] :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ < 0 ↔
      ∃ e : I.subscheme ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have := h.smoothOfRelativeDimension
  exact hI.classIntersectionNumber_self_neg_iff_exists_iso_projectiveLine
    (h.classIntersectionNumber_mk_det_relativeDifferentials_right_eq_zero _)

end Curve

end IsEnriques

/-- The empty scheme is not an Enriques surface: geometric integrality includes nonemptiness. -/
theorem not_isEnriques_of_isEmpty [IsEmpty X] : ¬IsEnriques k X := fun h ↦
  have := h.isIntegral
  IsEmpty.false (Classical.arbitrary X)

end TauCeti.AlgebraicGeometry
