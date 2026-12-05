/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Curves.Degree.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.Curves.Genus.Normalization
import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard

/-!
# Genus-zero curves with a line bundle of degree one

A proper integral curve of arithmetic genus zero carrying a line bundle of degree one is a
projective line over the ground field. A degree-one bundle forces the global functions on the
curve and on its normalization to be constant. The normalization genus comparison then gives
regularity. On the regular curve the bundle is `𝒪_X(D)` for a Weil divisor `D` of degree one,
and the ground field is integrally closed in the function field because the global functions are
constant and integrally closed there.

See [Stacks Project, Proposition 53.10.4](https://stacks.math.columbia.edu/tag/0C6U).
The use of the genus comparison extends the argument for the algebraically closed case in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/Curves/GenusZero.lean`.
-/

public section

open CategoryTheory Order AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A proper integral curve of arithmetic genus zero carrying a line-bundle class of degree one
is isomorphic to the projective line over its ground field. -/
theorem exists_iso_projectiveLine_of_genus_eq_zero_of_eulerDegree_eq_one
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] (hdim : topologicalKrullDim X ≤ 1)
    (hg : finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (a : LineBundleClass X) (ha : a.eulerDegree k = 1) :
    ∃ e : X ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have : X.IsCurveOver k :=
    (isCurveOver_or_isFinite_of_topologicalKrullDim_le_one k hdim).resolve_right fun hfinite ↦ by
      have := isAffine_of_isAffineHom (X ↘ Spec (.of k))
      let := (isField_of_universallyClosed k (X ↘ Spec (.of k))).toField
      rw [Subsingleton.elim a 1, LineBundleClass.eulerDegree_one] at ha
      exact zero_ne_one ha
  have hg₀ : X.genus k = 0 := (Scheme.genus_def k X).trans hg
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have : (X.fromSpecStalk (genericPoint X)).normalization.IsCurveOver k :=
    IsCurveOver.isCurveOver_normalization k
  have hy : (a.pullback ν).eulerDegree k = 1 := by
    rw [LineBundleClass.eulerDegree_pullback_fromNormalization, ha]
  have hconst := (LineBundleClass.bijective_baseRingToGlobalSections_of_eulerDegree_eq_one
    (LineBundleClass.pullback ν a) hy).surjective
  have : IsRegular X := by
    by_contra h
    exact Nat.not_lt_zero _
      (hg₀ ▸ X.normalizationGenus_lt_genus_of_not_isRegular_of_surjective k hconst h)
  have : IsNoetherian X := IsCurveOver.isNoetherian k X
  have (x : CodimensionOnePoint X) : IsDiscreteValuationRing (X.presheaf.stalk (x : X)) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk x
  have hφ := a.bijective_baseRingToGlobalSections_of_eulerDegree_eq_one ha
  -- The constants `k` are integrally closed in `k(X)`: they are the global functions, which are
  -- integrally closed in `k(X)` on the regular, hence normal, curve.
  have hk : IsIntegrallyClosedIn k X.functionField := by
    have hΓ := X.isIntegrallyClosedIn_functionField ⊤ fun x _ ↦ inferInstance
    have hmap : algebraMap k X.functionField =
        (algebraMap Γ(X, ⊤) X.functionField).comp (baseRingToGlobalSections k X) :=
      RingHom.ext (X.baseRingToFunctionField_apply k)
    refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k _).injective, fun {f} hf ↦ ?_⟩
    have hf' : ((algebraMap Γ(X, ⊤) X.functionField).comp
        (baseRingToGlobalSections k X)).IsIntegralElem f := by
      rw [← hmap]
      exact hf
    obtain ⟨g, rfl⟩ := hΓ.algebraMap_eq_of_integral (RingHom.IsIntegralElem.of_comp hf')
    obtain ⟨c, rfl⟩ := hφ.surjective g
    exact ⟨c, RingHom.congr_fun hmap c⟩
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.eulerDegree_mk] at ha
  have hdim := IsCurveOver.coheight_le_one (k := k) (X := X)
  have := finiteDimensional_cohomology_one_trivial_of_isProper k
    (IsCurveOver.topologicalKrullDim_eq_one (X := X) k)
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim L
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k hdim e] at ha
  exact X.exists_iso_projectiveLine_of_genus_eq_zero_of_divisor_degree_eq_one hk hg ha

end AlgebraicGeometry.Scheme
