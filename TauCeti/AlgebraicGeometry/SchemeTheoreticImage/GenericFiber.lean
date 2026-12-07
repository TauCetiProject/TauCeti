/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Closures of closed subschemes of the generic fibre

Let `p : X ⟶ S` be a morphism of schemes and `ι : X_η ⟶ X` the base change of a morphism
`j : η ⟶ S`, typically the generic point `Spec K(S) ⟶ S` of an integral scheme, so that `X_η` is
the generic fibre of `X`. The closure in `X` of a closed subscheme `V(J)` of `X_η` is its
scheme-theoretic image `V(J.map ι)`. This file proves the three properties that make the closure
the canonical model of `V(J)` over `S`.

* *Generic fibre.* When `j` is a flat monomorphism, the generic fibre of the closure is `V(J)`
  again, with its full scheme structure:
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_flat_of_mono`, applied to `ι`.
* *Flat closed subschemes are closures.* When `j` is quasi-compact and scheme-theoretically
  dominant, a closed subscheme `V(I)` of `X` flat over `S` is the closure of its own generic fibre
  (`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isPullback_of_flat`), because the generic
  fibre of a flat scheme is scheme-theoretically dense in it. So the closure is the only `S`-flat
  closed subscheme with generic fibre `V(J)`, once it is itself flat
  (`AlgebraicGeometry.Scheme.IdealSheafData.eq_map_iff_comap_eq_of_isPullback`).
* *Flatness.* When `S` is integral with valuation rings as stalks (for instance a Dedekind
  scheme, whose stalks are fields and discrete valuation rings) and `j` is its generic point, the
  closure is flat over `S` (`AlgebraicGeometry.Scheme.Hom.flat_imageι_comp_of_valuationRing`).
  Over an affine open `Spec R` of `S`, the sections of the closure embed into sections of `V(J)`,
  on which the nonzero elements of `R` act invertibly through the function field; so they are
  torsion-free over `R`, and torsion-free modules over a ring whose localizations at maximal
  ideals are valuation rings are flat. This follows the argument of
  `AlgebraicGeometry.Scheme.Hom.flat_imageι_comp` over an affine base `Spec R` with `R` a Bezout
  domain; a Dedekind domain that is not a principal ideal domain is not Bezout, and a Dedekind
  scheme need not be affine.

Together these say that the closure is the unique `S`-flat closed subscheme of `X` with generic
fibre `V(J)` (`AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_flat_comap_eq`). Its formation
commutes with flat base change by
`AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isPullback_of_flat`, and on affine opens it
is the contraction of ideals described by `AlgebraicGeometry.Scheme.IdealSheafData.ideal_map`.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, §4.3
  (flatness over Dedekind schemes).
* The Stacks Project, Tag 0AUW (torsion-free modules over a Dedekind domain are flat).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X S Xη : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X}

/-- On an integral scheme, if the stalks at the points of a nonempty affine open `U` are valuation
rings, then the sections over `U` localize at each prime ideal to a valuation ring: the
localization is the stalk at the corresponding point. -/
theorem IsAffineOpen.valuationRing_localization [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    (hX : ∀ x ∈ U, ValuationRing (X.presheaf.stalk x)) [Nonempty U] (P : Ideal Γ(X, U))
    [P.IsPrime] : ValuationRing (Localization.AtPrime P) := by
  let y : PrimeSpectrum Γ(X, U) := ⟨P, inferInstance⟩
  have hy : hU.fromSpec y ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨y, rfl⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hy⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) P :=
    hU.isLocalization_stalk' y hy
  have := hX (hU.fromSpec y) hy
  exact Function.Surjective.valuationRing (IsLocalization.algEquiv P.primeCompl
    (X.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime P)).toRingHom
    (AlgEquiv.surjective _)

namespace Scheme.Hom

/-- Over an integral scheme `S` whose stalks are valuation rings, for instance a Dedekind scheme,
the scheme-theoretic image of a quasi-compact morphism `g : Z ⟶ X` from a scheme over the generic
point `Spec K(S)` is flat over `S`. For an affine base `Spec R` with `R` a Bezout domain, see
`AlgebraicGeometry.Scheme.Hom.flat_imageι_comp`. -/
theorem flat_imageι_comp_of_valuationRing [IsIntegral S]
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

end Scheme.Hom

namespace Scheme.IdealSheafData

section Base

variable {η : Scheme.{u}} {j : η ⟶ S} {q : Xη ⟶ η}

/-- **A flat closed subscheme is the closure of its generic fibre.** Let `ι : X_η ⟶ X` be the base
change of a quasi-compact, scheme-theoretically dominant `j : η ⟶ S` along `p : X ⟶ S`. If the
closed subscheme `V(I)` of `X` is flat over `S`, then its generic fibre is scheme-theoretically
dense in it, so `V(I)` is the scheme-theoretic image of its generic fibre `V(I.comap ι)`. -/
theorem map_comap_of_isPullback_of_flat (h : IsPullback ι q p j)
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] (I : X.IdealSheafData)
    [Flat (I.subschemeι ≫ p)] : (I.comap ι).map ι = I := by
  have hP : IsPullback (pullback.fst ι I.subschemeι ≫ q) (pullback.snd ι I.subschemeι) j
      (I.subschemeι ≫ p) := (IsPullback.of_hasPullback ι I.subschemeι).paste_horiz h.flip
  have := IsSchemeTheoreticallyDominant.of_isPullback hP
  rw [map, ← comapIso_hom_fst, Category.assoc, pullback.condition, Scheme.Hom.ker_comp_of_isIso,
    Scheme.Hom.ker_comp, IsSchemeTheoreticallyDominant.ker_eq_bot (pullback.snd ι I.subschemeι),
    map_bot, ker_subschemeι]

/-- **Uniqueness of the flat closure.** Let `ι : X_η ⟶ X` be the base change of a flat,
quasi-compact, scheme-theoretically dominant monomorphism `j : η ⟶ S` along `p : X ⟶ S`, such as
the generic point of an integral scheme. A closed subscheme `V(I)` of `X` flat over `S` is the
closure of a closed subscheme `V(J)` of `X_η` exactly when its generic fibre is `V(J)`. -/
theorem eq_map_iff_comap_eq_of_isPullback (h : IsPullback ι q p j) [Flat j] [Mono j]
    [IsSchemeTheoreticallyDominant j] [QuasiCompact j] {I : X.IdealSheafData}
    [Flat (I.subschemeι ≫ p)] {J : Xη.IdealSheafData} : I = J.map ι ↔ I.comap ι = J := by
  have : Flat ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip ‹_›
  have : Mono ι := h.mono_fst_of_mono
  constructor
  · rintro rfl
    exact J.comap_map_of_flat_of_mono ι
  · rintro rfl
    exact (map_comap_of_isPullback_of_flat h I).symm

end Base

variable [IsIntegral S] {q : Xη ⟶ Spec S.functionField}
  (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s))
include hS

/-- Over an integral scheme `S` whose stalks are valuation rings, for instance a Dedekind scheme,
the closure in `X` of a closed subscheme of the generic fibre of `p : X ⟶ S` is flat over `S`. -/
theorem flat_subschemeι_map_comp (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (J : Xη.IdealSheafData) : Flat ((J.map ι).subschemeι ≫ p) :=
  have : QuasiCompact ι := MorphismProperty.of_isPullback h.flip inferInstance
  Scheme.Hom.flat_imageι_comp_of_valuationRing hS (J.subschemeι ≫ ι) (J.subschemeι ≫ q)
    (by simp [h.w])

/-- **The closure of a generic closed subscheme.** Over an integral scheme `S` whose stalks are
valuation rings, for instance a Dedekind scheme, every closed subscheme `V(J)` of the generic fibre
of `p : X ⟶ S` extends to exactly one closed subscheme of `X` that is flat over `S` and has
generic fibre `V(J)`, namely its closure `V(J.map ι)`. -/
theorem existsUnique_flat_comap_eq (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (J : Xη.IdealSheafData) :
    ∃! I : X.IdealSheafData, Flat (I.subschemeι ≫ p) ∧ I.comap ι = J := by
  have : IsSchemeTheoreticallyDominant (S.fromSpecStalk (genericPoint S)) := .of_isDominant _
  have := flat_subschemeι_map_comp hS h J
  refine ⟨J.map ι, ⟨this, (eq_map_iff_comap_eq_of_isPullback h).1 rfl⟩, ?_⟩
  rintro I ⟨hI, rfl⟩
  exact (map_comap_of_isPullback_of_flat h I).symm

end Scheme.IdealSheafData

end AlgebraicGeometry
