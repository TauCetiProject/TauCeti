/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Lifting along proper morphisms with dense preimage of the iso locus

Let `p : Y' ⟶ Y` be a proper morphism and `f : X ⟶ Y` a morphism for which the points mapped to
the iso locus of `p`, the largest open over which `p` is an isomorphism, are dense in `X`. Over
that open `f` lifts uniquely to `Y'`. If the local rings of `X` are valuation rings and its
irreducible components are open, for instance if `X` is a regular scheme of dimension one, then the
lift extends to all of `X`, by the valuative criterion on each component. The components are open if
`X` is locally Noetherian or integral.

Neither `X` nor `Y` has to be irreducible, and `f` does not have to be dominant. When `p` is a
modification, `X` is integral with valuation rings as local rings and `f` is dominant, the lift is
`TauCeti.AlgebraicGeometry.IsModification.lift`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isIntegral`: the lift exists if `X` is integral
  with valuation rings as local rings and its generic point is mapped to the iso locus of `p`.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isOpen_irreducibleComponents`: the lift
  exists and is unique if the irreducible components of `X` are open, its local rings are valuation
  rings and the points mapped to the iso locus of `p` are dense.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.7
  (the valuative criterion).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Y' : Scheme.{u}} (p : Y' ⟶ Y) [IsProper p]

/-- **Lifting from an integral scheme along a proper morphism.** Let `p : Y' ⟶ Y` be a proper
morphism and `f : X ⟶ Y` a morphism from an integral scheme whose local rings are valuation rings.
If `f` maps the generic point of `X` to the iso locus of `p`, then there is an `h : X ⟶ Y'` with
`h ≫ p = f`. -/
theorem exists_comp_eq_of_isIntegral [IsIntegral X]
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (f : X ⟶ Y)
    (hf : f (genericPoint X) ∈ p.isoLocus) : ∃ h : X ⟶ Y', h ≫ p = f := by
  let : X.Over Y := ⟨f⟩
  let : Y'.Over Y := ⟨p⟩
  -- with these instances `X ↘ Y` is `f` and `Y' ↘ Y` is `p` by definition
  have : IsProper (Y' ↘ Y) := inferInstanceAs (IsProper p)
  have hj : Set.range (X.fromSpecStalk (genericPoint X) ≫ f) ⊆ p.isoLocus := by
    rw [← Scheme.Hom.preimage_eq_top_iff_range_subset, Scheme.Hom.comp_preimage]
    exact Scheme.fromSpecStalk_preimage_eq_top (f.mem_preimage.mpr hf)
  exact ⟨Scheme.homOfFunctionField hX (p.liftOfRangeSubsetIsoLocus _ hj)
    (p.liftOfRangeSubsetIsoLocus_comp _ hj), (Scheme.Hom.isOver_iff _).mp
      (Scheme.isOver_homOfFunctionField hX _ (p.liftOfRangeSubsetIsoLocus_comp _ hj))⟩

/-- **Lifting along a proper morphism.** Let `p : Y' ⟶ Y` be a proper morphism and `f : X ⟶ Y` a
morphism from a scheme whose irreducible components are open and whose local rings are valuation
rings. If the points of `X` which are mapped to the iso locus of `p` are dense, then there is
exactly one `h : X ⟶ Y'` with `h ≫ p = f`. -/
theorem existsUnique_comp_eq_of_isOpen_irreducibleComponents
    [∀ x : X, IsDomain (X.presheaf.stalk x)] (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (ho : ∀ c ∈ irreducibleComponents X, IsOpen c) (f : X ⟶ Y)
    (hd : Dense (f ⁻¹' (p.isoLocus : Set Y))) : ∃! h : X ⟶ Y', h ≫ p = f := by
  have : IsReduced X := isReduced_of_isReduced_stalk _
  refine existsUnique_of_exists_of_unique ?_ fun h₁ h₂ e₁ e₂ ↦
    p.ext_of_dense_preimage_isoLocus (e₁.trans e₂.symm)
      (by rwa [e₁, Scheme.Hom.coe_preimage])
  let C := irreducibleComponentAsOpen ho
  -- the lift on each irreducible component, which is an integral open subscheme
  have hex (c) : ∃ h : (C c).toScheme ⟶ Y', h ≫ p = (C c).ι ≫ f := by
    have : IrreducibleSpace (C c) := irreducibleSpace_irreducibleComponentAsOpen ho c
    have : IsIntegral (C c).toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    refine p.exists_comp_eq_of_isIntegral (fun x ↦ ?_) _ ?_
    · have := hX ((C c).ι x)
      let e := (asIso ((C c).ι.stalkMap x)).commRingCatIsoToRingEquiv
      exact e.surjective.valuationRing e.toRingHom
    · have : Nonempty (((C c).ι ≫ f) ⁻¹ᵁ p.isoLocus) := by
        apply Set.nonempty_coe_sort.mpr
        rw [Scheme.Hom.comp_preimage, Scheme.Hom.coe_preimage, Scheme.Hom.coe_preimage]
        exact (hd.preimage (C c).ι.isOpenEmbedding.isOpenMap).nonempty
      exact ((C c).ι ≫ f).mem_preimage.mp (Scheme.genericPoint_mem _)
  choose h hh using hex
  -- `X` is the disjoint union of its irreducible components
  obtain ⟨hc⟩ := nonempty_isColimit_cofanMk_of (fun c ↦ (C c).ι)
    (by simpa only [Scheme.Opens.opensRange_ι] using iSup_irreducibleComponentAsOpen_eq_top ho)
    (by simpa only [Scheme.Opens.opensRange_ι] using
      pairwise_disjoint_irreducibleComponentAsOpen ho)
  refine ⟨Cofan.IsColimit.desc hc h, Cofan.IsColimit.hom_ext hc _ _ fun c ↦ ?_⟩
  have hfac : (C c).ι ≫ Cofan.IsColimit.desc hc h = h c := Cofan.IsColimit.fac hc h c
  rw [cofan_mk_inj, reassoc_of% hfac, hh]

end AlgebraicGeometry.Scheme.Hom
