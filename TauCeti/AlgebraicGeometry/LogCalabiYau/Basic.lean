/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Relative
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Canonical
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.SmoothRationalCurve
public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Log Calabi–Yau pairs

Let `k` be a field and `X` a scheme smooth of relative dimension `n` over `k`. A pair `(X, D)`,
with `D = V(I)` the closed subscheme of an ideal sheaf `I` on `X`, is a *log Calabi–Yau pair*
if `X` is projective and geometrically integral over `k`, `D` is a normal crossings divisor
relative to `k` (it becomes a strict normal crossings divisor with components smooth over `k`
after a surjective étale cover, `IdealSheafData.IsRelativeNormalCrossings`), and
`ω_X(D) ≅ 𝒪_X`, where `ω_X = Ωⁿ_{X/k}` is the canonical bundle
(Hacking–Keel, Definition 2-1). Since `D` is an effective Cartier divisor with ideal sheaf
`I = 𝒪_X(-D)`, the last condition says that the canonical class is the class of `I`:
`K_X = -D`. The boundary `D` may be empty, and a component of `D` may cross itself, as an
irreducible nodal anticanonical curve on a surface does.

This file defines the predicate and derives the first numerical consequences in dimensions one
and two, which use only the canonical class and the intersection theory of curves and surfaces.

* **Empty boundary.** `(X, ∅)` is a log Calabi–Yau pair exactly when `X` is a smooth projective
  geometrically integral variety with trivial canonical class.
* **Smooth boundary.** A smooth anticanonical divisor gives a log Calabi–Yau pair, as a smooth
  cubic in the plane does.
* **Curves.** For a log Calabi–Yau curve `(X, D)` of genus `g`, the boundary has degree
  `dim_k H⁰(D, 𝒪_D) = 2 - 2g`. So `g ≤ 1`, and for `X ≅ ℙ¹` the boundary has degree two:
  `(ℙ¹, {0})` and `(ℙ¹, {0, 1, ∞})` are not log Calabi–Yau pairs.
* **Surfaces.** For a log Calabi–Yau surface `(X, D)`: `K_X² = D²`; a smooth geometrically
  connected boundary has genus one (the boundary of an elliptic pair); and a smooth rational
  curve `C ≅ ℙ¹_k` satisfies `C · D = C² + 2`, so a `(-1)`-curve meets the boundary with
  multiplicity one and a `(-2)`-curve is orthogonal to it.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.IsLogCalabiYauPair`: the predicate that `(X, D)` is a
  log Calabi–Yau pair of dimension `n` over `k`.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsLogCalabiYauPair.isEffectiveCartier` and
  `IsLogCalabiYauPair.mk_canonicalBundle`: the boundary is an effective Cartier divisor, and the
  canonical class is the class of its ideal sheaf.
* `AlgebraicGeometry.Scheme.IdealSheafData.isLogCalabiYauPair_top_iff`: the empty boundary.
* `AlgebraicGeometry.Scheme.IdealSheafData.isLogCalabiYauPair_of_isSmoothOfRelativeCodimension`:
  a smooth anticanonical boundary.
* `IsLogCalabiYauPair.finrank_cohomology_zero_subscheme_add_two_mul_genus`: the degree of the
  boundary of a log Calabi–Yau curve.
* `IsLogCalabiYauPair.classIntersectionNumber_mk_canonicalBundle_self`,
  `IsLogCalabiYauPair.genus_subscheme_eq_one` and
  `IsLogCalabiYauPair.classIntersectionNumber_boundary_eq_self_add_two`: the surface statements.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2,
  Definition 2-1 and Example 2-5.
* M. Gross, P. Hacking and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), Definition 1.1.
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560, §1 and Lemma 2.2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] (n : ℕ)
  [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]

/-- **Log Calabi–Yau pairs.** For a scheme `X` smooth of relative dimension `n` over a field `k`
and an ideal sheaf `D` on `X`, `(X, V(D))` is a *log Calabi–Yau pair* when `X` is projective and
geometrically integral over `k`, `D` is a normal crossings divisor relative to `k`, and
`ω_X(D) ≅ 𝒪_X`. Here `D` is an effective Cartier divisor, so its ideal sheaf is the invertible
sheaf `𝒪_X(-D)`, and the condition `ω_X(D) ≅ 𝒪_X` is stated as the equality of the class of the
canonical bundle `ω_X = Ωⁿ_{X/k}` with the class of `𝒪_X(-D)` in the Picard group. The empty
boundary is `D = ⊤`. -/
structure IsLogCalabiYauPair (D : X.IdealSheafData) : Prop where
  /-- The variety `X` is projective over `k`. -/
  isProjectiveOver : X.IsProjectiveOver k
  /-- The variety `X` is geometrically integral over `k`. -/
  geometricallyIntegral : GeometricallyIntegral (X ↘ Spec (.of k))
  /-- The boundary is a normal crossings divisor relative to `k`. -/
  isRelativeNormalCrossings : D.IsRelativeNormalCrossings (X ↘ Spec (.of k))
  /-- The canonical class is `-D`: `ω_X ≅ 𝒪_X(-D)`, that is `ω_X(D) ≅ 𝒪_X`. -/
  mk_canonicalBundle_eq :
    LineBundleClass.mk (X.canonicalBundle k n) =
      LineBundleClass.mk isRelativeNormalCrossings.isEffectiveCartier.toInvertibleSheaf

variable {k n} {D : X.IdealSheafData}

/-- Unbundled form of `IsLogCalabiYauPair`. -/
theorem isLogCalabiYauPair_iff :
    D.IsLogCalabiYauPair k n ↔
      X.IsProjectiveOver k ∧ GeometricallyIntegral (X ↘ Spec (.of k)) ∧
        ∃ hD : D.IsRelativeNormalCrossings (X ↘ Spec (.of k)),
          LineBundleClass.mk (X.canonicalBundle k n) =
            LineBundleClass.mk hD.isEffectiveCartier.toInvertibleSheaf :=
  ⟨fun h ↦ ⟨h.isProjectiveOver, h.geometricallyIntegral, h.isRelativeNormalCrossings,
    h.mk_canonicalBundle_eq⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

namespace IsLogCalabiYauPair

/-- The boundary of a log Calabi–Yau pair is an effective Cartier divisor. -/
theorem isEffectiveCartier (hD : D.IsLogCalabiYauPair k n) : D.IsEffectiveCartier :=
  hD.isRelativeNormalCrossings.isEffectiveCartier

/-- The variety of a log Calabi–Yau pair is integral. -/
theorem isIntegral (hD : D.IsLogCalabiYauPair k n) : IsIntegral X :=
  have := hD.geometricallyIntegral
  GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))

/-- **The canonical class of a log Calabi–Yau pair** is the class of the ideal sheaf
`𝒪_X(-D)` of its boundary, for any witness that the boundary is effective Cartier. -/
theorem mk_canonicalBundle (hD : D.IsLogCalabiYauPair k n) (hI : D.IsEffectiveCartier) :
    LineBundleClass.mk (X.canonicalBundle k n) = LineBundleClass.mk hI.toInvertibleSheaf :=
  hD.mk_canonicalBundle_eq

/-- The canonical class of a log Calabi–Yau pair is the class of the determinant of the sheaf of
relative differentials, so `det Ω_{X/k} ≅ 𝒪_X(-D)`. -/
theorem mk_det_relativeDifferentials (hD : D.IsLogCalabiYauPair k n)
    (hI : D.IsEffectiveCartier) :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
    LineBundleClass.mk
        (FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)) =
      LineBundleClass.mk hI.toInvertibleSheaf := by
  rw [← LineBundleClass.mk_canonicalBundle_eq_mk_det k n, hD.mk_canonicalBundle hI]

end IsLogCalabiYauPair

variable (k n) in
/-- **The empty boundary.** `(X, ∅)` is a log Calabi–Yau pair exactly when `X` is projective and
geometrically integral over `k` with trivial canonical class. -/
theorem isLogCalabiYauPair_top_iff :
    (⊤ : X.IdealSheafData).IsLogCalabiYauPair k n ↔
      X.IsProjectiveOver k ∧ GeometricallyIntegral (X ↘ Spec (.of k)) ∧
        LineBundleClass.mk (X.canonicalBundle k n) = 1 := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  -- The unit ideal sheaf, the ideal sheaf of the empty divisor, has trivial class.
  have htop [IsIntegral X] :
      LineBundleClass.mk (isEffectiveCartier_top X).toInvertibleSheaf = 1 := by
    rw [← inv_inv (LineBundleClass.mk _), ← IsEffectiveCartier.toLineBundleClass_toCartierDivisor,
      IsEffectiveCartier.toCartierDivisor_top, Scheme.CartierDivisor.toLineBundleClass_zero,
      inv_one]
  constructor
  · intro hD
    have := hD.isIntegral
    exact ⟨hD.isProjectiveOver, hD.geometricallyIntegral,
      (hD.mk_canonicalBundle (isEffectiveCartier_top X)).trans htop⟩
  · rintro ⟨hP, hG, hK⟩
    have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
    exact ⟨hP, hG, isRelativeNormalCrossings_top _, hK.trans htop.symm⟩

variable (k n) in
/-- **A smooth anticanonical divisor is the boundary of a log Calabi–Yau pair.** If `D` is smooth
of relative codimension one over `k` (for instance a smooth plane cubic, or a smooth
anticanonical curve of genus one on a surface) and the canonical class of the projective
geometrically integral `X` is the class of `𝒪_X(-D)`, then `(X, D)` is a log Calabi–Yau pair. -/
theorem isLogCalabiYauPair_of_isSmoothOfRelativeCodimension [X.IsProjectiveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (hD : D.IsSmoothOfRelativeCodimension (X ↘ Spec (.of k)) 1) (hI : D.IsEffectiveCartier)
    (hK : LineBundleClass.mk (X.canonicalBundle k n) = LineBundleClass.mk hI.toInvertibleSheaf) :
    D.IsLogCalabiYauPair k n :=
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  ⟨‹_›, ‹_›, (isRelativeStrictNormalCrossings_of_smooth _ hD).isRelativeNormalCrossings, hK⟩

/-! ### Log Calabi–Yau curves -/

section Curve

variable [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

/-- **The boundary of a log Calabi–Yau curve has degree `2 - 2g`.** If `(X, D)` is a log
Calabi–Yau pair of dimension one, the degree `dim_k H⁰(D, 𝒪_D)` of the boundary over `k` and the
genus `g` of `X` satisfy `dim_k H⁰(D, 𝒪_D) + 2g = 2`. In particular `g ≤ 1`, the boundary has
degree zero exactly when `g = 1`, and on the projective line the boundary has degree two: neither
one rational point nor three bound a log Calabi–Yau pair on `ℙ¹_k`. -/
theorem IsLogCalabiYauPair.finrank_cohomology_zero_subscheme_add_two_mul_genus
    [X.IsProjectiveOver k] (hD : D.IsLogCalabiYauPair k 1) :
    haveI := Scheme.Modules.finite_cohomology_of_isProjectiveOver
      k (InvertibleSheaf.trivial X).obj 1
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial D.subscheme).obj 0) +
      2 * X.genus k = 2 := by
  have := hD.geometricallyIntegral
  have := hD.isIntegral
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have hI := hD.isEffectiveCartier
  have hdim : topologicalKrullDim X ≤ ((0 : ℕ) + 1 : ℕ) :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 1)).le
  -- The ideal sequence of `D` gives `χ(𝒪_D) = χ(𝒪_X) - χ(𝒪_X(-D))`.
  have hsub := hI.eulerCharBelow_one_subscheme k hdim
  -- The canonical class has degree `2g - 2`, and it is the class of the ideal sheaf of `D`.
  have hdeg : LineBundleClass.eulerDegree k (LineBundleClass.mk hI.toInvertibleSheaf) =
      2 * (X.genus k : ℤ) - 2 := by
    rw [← hD.mk_canonicalBundle hI, LineBundleClass.eulerDegree_mk,
      ← eulerDegree_relativeDifferentials_of_smooth (k := k) (X := X)]
    exact InvertibleSheaf.eulerDegree_congr k
      (eqToIso (Scheme.canonicalBundle_obj k X 1) ≪≫ differentialFormsOneIso k X ≪≫
        eqToIso (InvertibleSheaf.relativeDifferentials_obj k X).symm)
  rw [LineBundleClass.eulerDegree_eq_eulerCharBelow_sub] at hdeg
  simp only [LineBundleClass.eulerCharBelow_one, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_zero] at hsub hdeg
  rw [Scheme.genus_def] at hdeg ⊢
  push_cast at hsub hdeg ⊢
  omega

end Curve

/-! ### Log Calabi–Yau surfaces -/

section Surface

variable [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "B" => classIntersectionNumber k X

namespace IsLogCalabiYauPair

/-- **`K² = D²` on a log Calabi–Yau surface.** The self-intersection of the canonical class of a
log Calabi–Yau surface `(X, D)` equals that of the boundary class `[𝒪_X(D)]`. -/
theorem classIntersectionNumber_mk_canonicalBundle_self (hD : D.IsLogCalabiYauPair k 2)
    (hI : D.IsEffectiveCartier) :
    B (LineBundleClass.mk (X.canonicalBundle k 2)) (LineBundleClass.mk (X.canonicalBundle k 2)) =
      B (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  have := hD.isProjectiveOver
  have := hD.isIntegral
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)).le
  rw [hD.mk_canonicalBundle hI, classIntersectionNumber_inv_inv k hdim]

/-- **The smooth boundary of a log Calabi–Yau surface has genus one.** If `(X, D)` is a log
Calabi–Yau pair of dimension two whose boundary `D` is a smooth geometrically connected curve,
then `D` has genus one: adjunction gives `2g(D) - 2 = D · (D + K_X) = 0`. -/
theorem genus_subscheme_eq_one [X.IsProjectiveOver k] (hD : D.IsLogCalabiYauPair k 2)
    [SmoothOfRelativeDimension 1 (D.subscheme ↘ Spec (.of k))]
    [GeometricallyConnected (D.subscheme ↘ Spec (.of k))] :
    haveI := Scheme.Modules.finite_cohomology_of_isProjectiveOver
      k (InvertibleSheaf.trivial D.subscheme).obj 1
    D.subscheme.genus k = 1 := by
  have := hD.isIntegral
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have hI := hD.isEffectiveCartier
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)).le
  have h := hI.two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  have hinv := classIntersectionNumber_inv_right k hdim (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  rw [inv_inv] at hinv
  dsimp only at h
  rw [hD.mk_det_relativeDifferentials hI, hinv, add_neg_cancel] at h
  omega

/-- **Smooth rational curves on a log Calabi–Yau surface.** If `(X, D)` is a log Calabi–Yau pair
of dimension two and `C ≅ ℙ¹_k` is an effective Cartier curve on `X`, then `C · D = C² + 2`. So a
`(-1)`-curve meets the boundary with multiplicity one, and a `(-2)`-curve is orthogonal to it. -/
theorem classIntersectionNumber_boundary_eq_self_add_two (hD : D.IsLogCalabiYauPair k 2)
    (hI : D.IsEffectiveCartier) {C : X.IdealSheafData} (hC : C.IsEffectiveCartier)
    (e : C.subscheme ≅ projectiveLine k) [e.hom.IsOver (Spec (.of k))] :
    B (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      B (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ +
        2 := by
  have := hD.isProjectiveOver
  have := hD.isIntegral
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have hdim : topologicalKrullDim X ≤ 2 :=
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)).le
  have h := hC.classIntersectionNumber_self_add_classIntersectionNumber_eq_neg_two (k := k) e
  have hinv := classIntersectionNumber_inv_right k hdim (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
    (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  rw [inv_inv] at hinv
  dsimp only at h
  rw [hD.mk_det_relativeDifferentials hI, hinv] at h
  omega

end IsLogCalabiYauPair

end Surface

end AlgebraicGeometry.Scheme.IdealSheafData
