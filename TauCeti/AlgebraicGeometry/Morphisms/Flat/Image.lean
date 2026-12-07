/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Flatness of scheme-theoretic images over a base with valuation ring stalks

Let `S` be an integral scheme whose stalks are valuation rings, for instance a Dedekind scheme
(whose stalks are fields and discrete valuation rings) or the spectrum of a Bezout domain, and let
`X` be a scheme over `S`. If a quasi-compact morphism `g : Z ⟶ X` comes from a scheme `Z` over the
generic point `Spec K(S)`, then the scheme-theoretic image of `g` is flat over `S`.

Over an affine open `Spec R` of `S`, the sections of the image embed into sections of `Z`, on
which the nonzero elements of `R` act invertibly through the function field. So they are
torsion-free over `R`, and torsion-free modules over a domain whose localizations at maximal
ideals are valuation rings are flat
(`Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal`).

Over a discrete valuation ring this is the flatness of the scheme-theoretic closure of the
generic fibre: closing up a subscheme of `X_K` inside `X` yields a flat model of it.

## Main results

* `AlgebraicGeometry.Scheme.Hom.flat_imageι_comp_of_valuationRing`: over an integral scheme `S`
  whose stalks are valuation rings, the scheme-theoretic image of a quasi-compact morphism from a
  scheme over `Spec K(S)` is flat over `S`.
* `AlgebraicGeometry.Scheme.Hom.flat_imageι_comp`: the special case of an affine base `Spec R`
  with `R` a Bezout domain and a scheme over any field `K` containing `R`.

## References

* [The Stacks Project, Tag 0539](https://stacks.math.columbia.edu/tag/0539), flatness over
  valuation rings.
* The Stacks Project, Tag 0AUW (torsion-free modules over a Dedekind domain are flat).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Over an integral scheme `S` whose stalks are valuation rings, for instance a Dedekind scheme,
the scheme-theoretic image of a quasi-compact morphism `g : Z ⟶ X` from a scheme over the generic
point `Spec K(S)` is flat over `S`. -/
theorem flat_imageι_comp_of_valuationRing {X S : Scheme.{u}} {p : X ⟶ S} [IsIntegral S]
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) {Z : Scheme.{u}} (g : Z ⟶ X)
    [QuasiCompact g] (t : Z ⟶ Spec S.functionField)
    (hg : g ≫ p = t ≫ S.fromSpecStalk (genericPoint S)) : Flat (g.imageι ≫ p) := by
  rw [HasRingHomProperty.iff_appLE (P := @Flat)]
  intro U V e
  algebraize [((g.imageι ≫ p).appLE U V e).hom]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  by_cases hU : genericPoint S ∈ (U : S.Opens)
  swap
  · -- Over an empty open the ring of sections is zero and has no maximal ideals.
    have := TauCeti.AlgebraicGeometry.Scheme.subsingleton_of_genericPoint_notMem hU
    refine Module.flat_of_localized_maximal _ fun P hP ↦ (hP.ne_top ?_).elim
    exact Subsingleton.elim _ _
  have : Nonempty (U : S.Opens) := ⟨⟨_, hU⟩⟩
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal
    fun P _ ↦ U.property.valuationRing_localization (fun s _ ↦ hS s) P, eq_bot_iff]
  intro b hb
  obtain ⟨r, hrb⟩ := (Submodule.mem_torsion_iff b).1 hb
  -- The image of `r` in the sections of `Z` is a unit, since it factors through `K(S)`.
  have key : ∀ (f : Z ⟶ S), f = t ≫ S.fromSpecStalk (genericPoint S) →
      ∀ (W : Z.Opens) (hW : W ≤ f ⁻¹ᵁ U), IsUnit (f.appLE U W hW r) := by
    rintro f rfl W hW
    let := ((S.fromSpecStalk (genericPoint S)).app U).hom.toAlgebra
    have :=
      TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint U.property
    rw [comp_appLE, CommRingCat.comp_apply]
    exact (IsLocalization.map_units _ r).map _
  have hunit : IsUnit (g.toImage.app V ((g.imageι ≫ p).appLE U V e r)) := by
    rw [app_eq_appLE, ← CommRingCat.comp_apply, appLE_comp_appLE]
    exact key _ (by simp [hg]) _ _
  rw [Submonoid.smul_def, Algebra.smul_def] at hrb
  apply g.toImage.app_injective V
  rw [map_zero, ← hunit.mul_right_eq_zero, ← map_mul]
  exact (congrArg (g.toImage.app V) hrb).trans (map_zero _)

/-- Let `R` be a Bezout domain with an injective map to a field `K`, let `g : X ⟶ Spec R`, and
let `f : Y ⟶ X` be quasi-compact with `f ≫ g` factoring through `Spec K`. Then the
scheme-theoretic image of `f` is flat over `R`. This is the case of
`AlgebraicGeometry.Scheme.Hom.flat_imageι_comp_of_valuationRing` for the base `Spec R`, whose
stalks are local Bezout domains and hence valuation rings. -/
theorem flat_imageι_comp {R K : Type u} [CommRing R]
    [IsDomain R] [IsBezout R] [Field K] [Algebra R K] [FaithfulSMul R K]
    {X Y : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f] (g : X ⟶ Spec (.of R))
    (toK : Y ⟶ Spec (.of K))
    (h : f ≫ g = toK ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    Flat (f.imageι ≫ g) := by
  -- The stalks of `Spec R` are localizations of `R`, so local Bezout domains.
  have hS (s : Spec (.of R)) : ValuationRing ((Spec (.of R)).presheaf.stalk s) := by
    let P : PrimeSpectrum R := s
    let : Algebra R ((Spec (.of R)).presheaf.stalk s) := StructureSheaf.stalkAlgebra _ P
    have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk s) P.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk _ P
    have := IsLocalization.isBezout P.asIdeal.primeCompl ((Spec (.of R)).presheaf.stalk s)
    infer_instance
  -- The map `R → K` factors through the function field `Frac R` of `Spec R`.
  let φ : (Spec (.of R)).functionField →+* K :=
    IsFractionRing.lift (FaithfulSMul.algebraMap_injective R K)
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫ (Spec (.of R)).fromSpecStalk (genericPoint _) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Spec.fromSpecStalk_eq, ← Spec.map_comp]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R K) r
  exact flat_imageι_comp_of_valuationRing hS f (toK ≫ Spec.map (CommRingCat.ofHom φ))
    (h.trans ((congrArg (toK ≫ ·) hφ).symm.trans (Category.assoc _ _ _).symm))

end AlgebraicGeometry.Scheme.Hom
