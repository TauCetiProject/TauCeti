/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Curves.Genus.DegreeOne

/-!
# Numerical recognition of exceptional curves

An exceptional curve of the first kind `E` is, by definition, an effective Cartier divisor
isomorphic to a projective line `ℙ¹_κ` on which the normal bundle `𝒪_X(E)|_E` is `𝒪(-1)`
(`AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind`). Over an algebraically
closed field `k` this can be read off from two numbers: an effective Cartier divisor `E` that is a
curve over `k` is exceptional of the first kind exactly when it has arithmetic genus zero,
`dim_k H¹(E, 𝒪_E) = 0`, and self-intersection `E · E = -1`. Over any base field `k`, the criterion
is `H¹(E, 𝒪_E) = 0` and `E · E = -dim_k H⁰(E, 𝒪_E)`. The conormal bundle then has degree one
over the constant field `Γ(E, 𝒪_E)`, so the genus-zero curve is a projective line over that field.

The self-intersection is the degree `deg_k 𝒪_X(E)|_E` of the normal bundle. On a projective
scheme over `k` it is also the square of the class of `𝒪_X(E)` under the surface intersection
pairing `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber`.

## Main results

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier`:

* `isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_selfIntersection`:
  the criterion over any ground field, with self-intersection weighted by the constant field.
* `isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_intersectionNumber`: over an
  algebraically closed field, an effective Cartier divisor that is a curve is exceptional of the
  first kind if and only if it has genus zero and normal bundle of degree `-1`.
* `isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_classIntersectionNumber`: the
  same, with the self-intersection computed by the surface intersection pairing of a projective
  scheme.

In the namespace `AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind`:

* `exists_iso_projectiveLine`: an exceptional curve proper over an algebraically closed field `k`
  is the projective line over `k` itself.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem V.5.7 (Castelnuovo) and
  Example IV.1.3.5.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Numerical.lean`.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

namespace IsEffectiveCartier

/-- An integral effective Cartier divisor, proper of dimension at most one over a field `k`,
is exceptional of the first kind exactly when its first structure-sheaf cohomology vanishes
and its self-intersection is minus the degree of its constant field over `k`. -/
theorem isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_selfIntersection
    {k : Type u} [Field k] {X : Scheme.{u}} {I : X.IdealSheafData}
    [I.subscheme.Over (Spec (.of k))] [IsIntegral I.subscheme]
    [IsProper (I.subscheme ↘ Spec (.of k))] (hI : I.IsEffectiveCartier)
    (hdim : topologicalKrullDim I.subscheme ≤ 1) :
    I.IsExceptionalCurveOfFirstKind ↔
      finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 ∧
        LineBundleClass.intersectionNumber k I.subschemeι
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
            -(finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) : ℤ) := by
  refine ⟨fun hE ↦ ⟨hE.finrank_cohomology_one_trivial_eq_zero k, hE.intersectionNumber_self k⟩,
    fun ⟨hg, hself⟩ ↦ ?_⟩
  let E := I.subscheme
  let κ : Type u := Γ(E, ⊤)
  have hfield : IsField κ := isField_of_universallyClosed k (E ↘ Spec (.of k))
  let : Field κ := hfield.toField
  let : E.Over (Spec (.of κ)) := ⟨E.toSpecΓ⟩
  have hconst : Function.Bijective (baseRingToGlobalSections κ E) := by
    have h (r : κ) : baseRingToGlobalSections κ E r = r := by
      rw [baseRingToGlobalSections_apply]
      -- The scalar action is defined by the canonical morphism to the spectrum of global sections.
      change E.toSpecΓ.appTop ((Scheme.ΓSpecIso (.of κ)).inv r) = r
      rw [Scheme.toSpecΓ_appTop]
      exact (Scheme.ΓSpecIso Γ(E, ⊤)).inv_hom_id_apply r
    rw [funext h]
    exact Function.bijective_id
  obtain ⟨φ, hφ⟩ := E.exists_over_comp_specMap_eq hconst (E ↘ Spec (.of k))
  have : IsProper ((E ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom φ)) := hφ.symm ▸ inferInstance
  have : IsProper (E ↘ Spec (.of κ)) := IsProper.of_comp _ (Spec.map (CommRingCat.ofHom φ))
  have (q : ℕ) := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hdim q
  have (q : ℕ) := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one κ hdim q
  have : RelativeDimensionLE 1 (E ↘ Spec (.of κ)) := (relativeDimensionLE_iff_of_field _).mpr hdim
  have := (Module.finrank_eq_zero_iff_of_free k _).mp hg
  let a := LineBundleClass.pullback I.subschemeι (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
  have hdeg := LineBundleClass.eulerDegree_mul_finrank_cohomology_zero_trivial k κ hfield a
  rw [finrank_cohomology_zero_trivial_eq_one_of_surjective κ hconst.surjective,
    Nat.cast_one, mul_one, ← LineBundleClass.intersectionNumber_def, hself] at hdeg
  have hw := finrank_cohomology_zero_trivial_pos k (X := E)
  have hdeg' : LineBundleClass.eulerDegree κ a = -1 := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hw.ne')
    simpa only [mul_neg_one] using hdeg.symm
  have ha : LineBundleClass.eulerDegree κ a⁻¹ = 1 := by
    rw [LineBundleClass.eulerDegree_inv_of_isIntegral κ a, hdeg']
    norm_num
  let : Module κ (Cohomology (InvertibleSheaf.trivial E).obj 1) :=
    cohomologyBaseModule κ E (InvertibleSheaf.trivial E).obj 1
  obtain ⟨e, he⟩ := E.exists_iso_projectiveLine_of_genus_eq_zero_of_eulerDegree_eq_one
    (k := κ) hdim Module.finrank_zero_of_subsingleton _ ha
  refine isExceptionalCurveOfFirstKind_iff_intersectionNumber.mpr ⟨hI, κ, inferInstance, e.symm, ?_⟩
  rw [Iso.symm_hom, LineBundleClass.intersectionNumber_comp_of_isIso e.inv (comp_over e.inv _)]
  simpa only [LineBundleClass.intersectionNumber_def] using hdeg'

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {I : X.IdealSheafData}

/-- **Numerical recognition of exceptional curves.** Over an algebraically closed field `k`, an
effective Cartier divisor `E` on `X` that is a curve over `k` is an exceptional curve of the first
kind if and only if it has genus zero, `dim_k H¹(E, 𝒪_E) = 0`, and self-intersection `-1`: the
normal bundle `𝒪_X(E)|_E` has degree `-1` over `k`. -/
theorem isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_intersectionNumber
    [I.subscheme.Over (Spec (.of k))] [I.subscheme.IsCurveOver k] (hI : I.IsEffectiveCartier) :
    I.IsExceptionalCurveOfFirstKind ↔
      finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 ∧
        LineBundleClass.intersectionNumber k I.subschemeι
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  have hconst : Function.Surjective (baseRingToGlobalSections k I.subscheme) := by
    rw [funext (baseRingToGlobalSections_apply k _)]
    exact (appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace _ k).surjective.comp
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective
  rw [hI.isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_selfIntersection
      (k := k) (IsCurveOver.topologicalKrullDim_eq_one k).le,
    finrank_cohomology_zero_trivial_eq_one_of_surjective k hconst, Nat.cast_one]

/-- **Numerical recognition of exceptional curves on a projective scheme.** Over an algebraically
closed field `k`, an effective Cartier divisor `E` on a projective `k`-scheme `X` that is a curve
over `k` is an exceptional curve of the first kind if and only if it has genus zero,
`dim_k H¹(E, 𝒪_E) = 0`, and the class of `𝒪_X(E)` has square `-1` under the surface intersection
pairing. -/
theorem isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_classIntersectionNumber
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [I.subscheme.IsCurveOver k]
    (hI : I.IsEffectiveCartier) :
    I.IsExceptionalCurveOfFirstKind ↔
      finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) = 0 ∧
        Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  have : IsIntegral I.subscheme := IsCurveOver.toIsIntegral (k := k)
  rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI
    (IsCurveOver.topologicalKrullDim_eq_one k).le]
  exact hI.isExceptionalCurveOfFirstKind_iff_finrank_cohomology_one_and_intersectionNumber

end IsEffectiveCartier

namespace IsExceptionalCurveOfFirstKind

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {I : X.IdealSheafData}

/-- **An exceptional curve over an algebraically closed field is the projective line over that
field.** If an exceptional curve of the first kind `E` is proper over an algebraically closed field
`k`, then `E` is isomorphic to `ℙ¹_k` over `k`: the field `κ` with `E ≅ ℙ¹_κ` can be taken to be
`k`. -/
theorem exists_iso_projectiveLine [I.subscheme.Over (Spec (.of k))]
    [IsProper (I.subscheme ↘ Spec (.of k))] (hE : I.IsExceptionalCurveOfFirstKind) :
    ∃ e : I.subscheme ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have := hE.isIntegral_subscheme
  have : I.subscheme.IsCurveOver k := isCurveOver_iff.mpr
    ⟨inferInstance, inferInstance, hE.topologicalKrullDim_subscheme⟩
  exact finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine.mp
    (hE.finrank_cohomology_one_trivial_eq_zero k)

end IsExceptionalCurveOfFirstKind

end AlgebraicGeometry.Scheme.IdealSheafData
