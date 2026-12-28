/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.RingTheory.RingHom.FaithfullyFlat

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

Consequently a scheme over `S` whose generic fibre is scheme-theoretically dense is flat, and
flatness passes from a flat scheme over `S` to the target of any scheme-theoretically dominant
morphism out of it; for instance, from the complement of an effective Cartier divisor to the whole
scheme. Over Dedekind schemes, this flatness criterion is Liu, Proposition 4.3.9.

For a morphism `Spec B ⟶ Spec A` over any affine base, the file also has a criterion for `B` to be
faithfully flat over the image of `A`: the morphism factors through a closed subscheme of `Spec A`
by a flat surjective morphism.

## Main results

* `AlgHom.faithfullyFlat_range_of_comp_eq`: the criterion for faithful flatness over the image.
* `AlgebraicGeometry.Scheme.Hom.flat_imageι_comp_of_valuationRing`: over an integral scheme `S`
  whose stalks are valuation rings, the scheme-theoretic image of a quasi-compact morphism from a
  scheme over `Spec K(S)` is flat over `S`.
* `AlgebraicGeometry.Scheme.Hom.flat_imageι_comp`: the special case of an affine base `Spec R`
  with `R` a Bezout domain and a scheme over any field `K` containing `R`.
* `AlgebraicGeometry.Scheme.Hom.flat_of_isSchemeTheoreticallyDominant_fst_fromSpecStalk`: a scheme
  over `S` whose generic fibre is scheme-theoretically dense is flat.
* `AlgebraicGeometry.Scheme.Hom.flat_of_isSchemeTheoreticallyDominant_of_flat_comp`: the target of a
  scheme-theoretically dominant morphism from a flat scheme over `S` is flat.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, §4.3.
* [The Stacks Project, Tag 0539](https://stacks.math.columbia.edu/tag/0539), flatness over
  valuation rings.
* The Stacks Project, Tag 0AUW (torsion-free modules over a Dedekind domain are flat).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

/-- Let the morphism `Spec B ⟶ Spec A` of an algebra homomorphism `f : A →ₐ[R] B` factor as a flat
surjective morphism `g`, followed by a closed immersion `i`. Then `B` is faithfully flat over the
image of `f`. -/
theorem AlgHom.faithfullyFlat_range_of_comp_eq.{u} {R : Type*} {A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] {f : A →ₐ[R] B} {Z : Scheme.{u}}
    (g : Spec (.of B) ⟶ Z) (i : Z ⟶ Spec (.of A)) [Flat g] [Surjective g] [IsClosedImmersion i]
    (h : g ≫ i = Spec.map (CommRingCat.ofHom (f : A →+* B))) : Module.FaithfullyFlat f.range B := by
  -- The closed subscheme `Z` is `Spec (A ⧸ I)`, and `f` factors through a homomorphism `p`.
  obtain ⟨I, e, rfl⟩ := IsClosedImmersion.Spec_iff.1 ‹IsClosedImmersion i›
  obtain ⟨p, hp⟩ := Spec.map_surjective (g ≫ e.hom)
  have hpf : p.hom.comp (Ideal.Quotient.mk I) = f := by
    rw [← Category.assoc, ← hp, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let p' : A ⧸ I →ₐ[R] B :=
    { p.hom with commutes' r := (RingHom.congr_fun hpf (algebraMap R A r)).trans (f.commutes r) }
  have hr : f.range = p'.range := by
    have hp' : p'.comp (Ideal.Quotient.mkₐ R I) = f := AlgHom.ext (RingHom.congr_fun hpf)
    rw [← hp', AlgHom.range_comp, (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective R I),
      Algebra.map_top]
  rw [hr]
  exact RingHom.FaithfullyFlat.range (f := p')
    ((flat_and_surjective_SpecMap_iff p).1 (hp ▸ ⟨inferInstance, inferInstance⟩))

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

/-- Over an integral scheme `S` whose stalks are valuation rings, a scheme whose generic fibre is
scheme-theoretically dense is flat. The converse holds over any integral scheme, since
scheme-theoretic dominance is stable under flat base change. -/
theorem flat_of_isSchemeTheoreticallyDominant_fst_fromSpecStalk {X S : Scheme.{u}} [IsIntegral S]
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) (p : X ⟶ S)
    [IsSchemeTheoreticallyDominant (pullback.fst p (S.fromSpecStalk (genericPoint S)))] :
    Flat p := by
  let q := pullback.fst p (S.fromSpecStalk (genericPoint S))
  have := flat_imageι_comp_of_valuationRing hS q (pullback.snd _ _) pullback.condition
  rw [← IsIso.inv_hom_id_assoc q.imageι p]
  infer_instance

/-- Over an integral scheme `S` whose stalks are valuation rings, for instance the spectrum of a
Bezout domain, the target of a scheme-theoretically dominant morphism from a flat scheme over `S`
is flat over `S`. -/
theorem flat_of_isSchemeTheoreticallyDominant_of_flat_comp {S X Z : Scheme.{u}} [IsIntegral S]
    (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) (h : Z ⟶ X)
    [IsSchemeTheoreticallyDominant h] (toBase : X ⟶ S) [Flat (h ≫ toBase)] : Flat toBase := by
  let j := S.fromSpecStalk (genericPoint S)
  have : IsSchemeTheoreticallyDominant j := .of_isDominant _
  have : IsSchemeTheoreticallyDominant (pullback.fst (h ≫ toBase) j) :=
    .of_isPullback (IsPullback.of_hasPullback _ _).flip
  -- The generic fibre of `Z` maps to `X` through the generic fibre of `X`.
  let m := pullback.map (h ≫ toBase) j toBase j h (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsSchemeTheoreticallyDominant (m ≫ pullback.fst toBase j) := by
    rw [show m ≫ pullback.fst toBase j = pullback.fst (h ≫ toBase) j ≫ h by simp [m]]
    infer_instance
  have := IsSchemeTheoreticallyDominant.of_comp m (pullback.fst toBase j)
  exact flat_of_isSchemeTheoreticallyDominant_fst_fromSpecStalk hS toBase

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
  -- The map `R → K` factors through the function field `Frac R` of `Spec R`.
  let φ : (Spec (.of R)).functionField →+* K :=
    IsFractionRing.lift (FaithfulSMul.algebraMap_injective R K)
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫ (Spec (.of R)).fromSpecStalk (genericPoint _) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Spec.fromSpecStalk_eq, ← Spec.map_comp]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R K) r
  exact flat_imageι_comp_of_valuationRing (fun _ ↦ inferInstance) f
    (toK ≫ Spec.map (CommRingCat.ofHom φ))
    (h.trans ((congrArg (toK ≫ ·) hφ).symm.trans (Category.assoc _ _ _).symm))

end AlgebraicGeometry.Scheme.Hom
