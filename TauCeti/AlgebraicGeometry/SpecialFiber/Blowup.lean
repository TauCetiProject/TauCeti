/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.CodimensionOne
public import TauCeti.AlgebraicGeometry.SpecialFiber.Divisor
import TauCeti.AlgebraicGeometry.Blowup.Point.Multiplicity
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.DiscreteValuationRing.LocalOrder
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Special-fibre multiplicities of a point blowup

Let `X` be an integral Noetherian scheme over a ring `R`, for instance a regular model of a curve
over a discrete valuation ring with uniformizer `π`, and let `p` be a closed point of `X` whose
local ring is regular of dimension two. The prime divisors of the blowup `Bl_p X` are the strict
transforms of those of `X` and the exceptional curve `E`
(`AlgebraicGeometry.Scheme.pointBlowupCodimensionOnePointEquiv`). Their multiplicities in the
divisor of `π`, which for `p` in the special fibre are the multiplicities of the components of the
special fibre of `Bl_p X`, are as follows.

* A strict transform `C'` of a prime divisor `C` has the multiplicity of `C`, because the blowup
  is an isomorphism near the generic point of `C'`
  (`Scheme.Hom.specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_some`).
  More generally, multiplicities do not change over the iso locus of any dominant morphism
  (`AlgebraicGeometry.Scheme.Hom.specialFiberMultiplicity_comp_of_mem_isoLocus`).
* The exceptional curve has multiplicity the order `μ_p(π)` of `π` at `p`, the largest `n` with
  `π ∈ 𝔪_p^n` (`Scheme.Hom.natCast_specialFiberMultiplicity_comp_blowupToBase_of_apply_eq`).

So if the special fibre of `X` is `Σᵢ mᵢ Cᵢ`, that of `Bl_p X` is `Σᵢ mᵢ C'ᵢ + μ_p(π) E`. For
instance, if `p` is a point where two reduced components of the special fibre cross transversally,
then `π` is a unit times the product of a regular system of parameters at `p`, and the exceptional
component has multiplicity two.

The exceptional multiplicity combines three facts: the total transform of the ideal `(π)` has
order `μ_p(π)` at the generic point of `E`
(`AlgebraicGeometry.Scheme.IdealSheafData.stalkOrder_comap_blowupToBase_subschemeι_genericPoint`),
the local ring there is regular of dimension one, hence a discrete valuation ring, and in a discrete
valuation ring the order of a principal ideal is the order of vanishing of its generator
(`Ideal.localOrder_span_singleton_eq_ord`).

Here `Scheme.Hom` is `AlgebraicGeometry.Scheme.Hom`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2, for multiplicities of the
  special fibre under blowing up a regular fibred surface.
* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y), for the
  multiplicities of the special fibre of a regular model.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))
  [IsIntegral X] [IsNoetherian X]

/-- **Multiplicities over the iso locus.** Along a morphism `g : Y ⟶ X` of integral Noetherian
schemes, a codimension-one point `y` of `Y` lying over the iso locus of `g` has the same
multiplicity in the divisor of `π` as its image. -/
theorem specialFiberMultiplicity_comp_of_mem_isoLocus {Y : Scheme.{u}} [IsIntegral Y]
    [IsNoetherian Y] (g : Y ⟶ X) (π : R) (y : CodimensionOnePoint Y)
    (hy : g y ∈ g.isoLocus) :
    (g ≫ toBase).specialFiberMultiplicity π y = toBase.specialFiberMultiplicity π
      ⟨g y, (g.coheight_apply_of_mem_isoLocus hy).trans y.property⟩ := by
  have := g.isIso_stalkMap_of_mem_isoLocus hy
  have := g.le_isoLocus_iff.mp le_rfl
  -- The iso locus is a nonempty open subset of the irreducible `X` inside the range of `g`.
  have : IsDominant g := ⟨(g.isoLocus.isOpen.dense ⟨_, hy⟩).mono fun x hx ↦
    (g.existsUnique_apply_eq_of_isIso_morphismRestrict _ hx).exists⟩
  apply Nat.cast_injective (R := ℤ)
  rw [specialFiberMultiplicity_coe, specialFiberMultiplicity_coe, comp_appTop,
    CommRingCat.comp_apply, ← g.ord_functionFieldMap_of_isIso_stalkMap]
  exact congrArg (Y.ord · y)
    (ConcreteCategory.congr_hom (g.germToFunctionField_functionFieldMap ⊤) _).symm

variable {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]
  [IsIntegral (X.fromSpecResidueField p).ker.blowup]
  [IsNoetherian (X.fromSpecResidueField p).ker.blowup]

/-- **Strict transforms keep their multiplicity.** In the blowup of a closed point `p` with
regular two-dimensional local ring, the strict transform of a prime divisor `C` of `X` has the
multiplicity of `C` in the divisor of `π`. -/
theorem specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_some
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (π : R)
    (x : CodimensionOnePoint X) :
    ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberMultiplicity π
        ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm (some x)) =
      toBase.specialFiberMultiplicity π x := by
  have hx := blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_some hp hdim x
  have hne : ((X.fromSpecResidueField p).ker.blowupToBase
      ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm (some x))) ≠ p := by
    intro h
    simpa using (X.pointBlowupCodimensionOnePointEquiv_apply_eq_none_iff hp hdim _).mpr h
  rw [specialFiberMultiplicity_comp_of_mem_isoLocus toBase _ π _
    ((X.fromSpecResidueField p).ker.blowupToBase.mem_isoLocus_of_centre_eq_singleton
      (IdealSheafData.centre_blowupToBase_ker_fromSpecResidueField hp hdim) hne)]
  exact congrArg _ (Subtype.ext hx)

omit [IsIntegral X] [IsNoetherian X] in
/-- **The multiplicity of the exceptional curve.** In the blowup of a closed point `p` with
regular two-dimensional local ring, the exceptional curve, the prime divisor lying over `p`, has
multiplicity in the divisor of `π` the order `μ_p(π)` of `π` at `p`: the largest `n` with
`π ∈ 𝔪_p^n`, finite because the germ of `π` at `p` is assumed nonzero. -/
theorem natCast_specialFiberMultiplicity_comp_blowupToBase_of_apply_eq [IsLocallyNoetherian X]
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2) {π : R}
    (hπ : X.presheaf.germ ⊤ p trivial (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)) ≠ 0)
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup)
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y = p) :
    (((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberMultiplicity π y : ℕ∞) =
      (Ideal.span {(X.presheaf.germ ⊤ p trivial
        (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)))}).localOrder := by
  set g := toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)
  have hyE := IdealSheafData.eq_subschemeι_genericPoint_of_blowupToBase_ker_fromSpecResidueField_eq
    hp hdim y hy
  have key := IdealSheafData.stalkOrder_comap_blowupToBase_subschemeι_genericPoint hp hdim
    (IdealSheafData.ofIdealTop (Ideal.span {g}))
  dsimp only at key hyE
  rw [← hyE, IdealSheafData.stalkOrder_def, IdealSheafData.stalkOrder_def,
    IdealSheafData.comap_ofIdealTop, IdealSheafData.stalkIdeal_ofIdealTop,
    IdealSheafData.stalkIdeal_ofIdealTop, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, Ideal.map_span, Set.image_singleton] at key
  have : IsRegularLocalRing ((X.fromSpecResidueField p).ker.blowup.presheaf.stalk y) :=
    IdealSheafData.isRegularLocalRing_stalk_blowup_ker_fromSpecResidueField hdim hy
  have : IsDiscreteValuationRing ((X.fromSpecResidueField p).ker.blowup.presheaf.stalk y) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr (by
      rw [ringKrullDim_stalk_eq_coheight, y.property]; rfl)
  rw [← key, Ideal.localOrder_span_singleton_eq_ord]
  have hcoe := specialFiberMultiplicity_coe ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase)
    π y
  rw [comp_appTop, CommRingCat.comp_apply,
    ← (X.fromSpecResidueField p).ker.blowup.algebraMap_germ_eq_germToFunctionField
      (x := (y : (X.fromSpecResidueField p).ker.blowup)) trivial,
    TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk y.property] at hcoe
  have hfin : Ring.ord _ (((X.fromSpecResidueField p).ker.blowup.presheaf.germ ⊤
      (y : (X.fromSpecResidueField p).ker.blowup) trivial).hom
        ((X.fromSpecResidueField p).ker.blowupToBase.appTop.hom g)) ≠ ⊤ := by
    rw [← Ideal.localOrder_span_singleton_eq_ord, key, Ne, Ideal.localOrder_eq_top_iff_eq_bot,
      Ideal.span_singleton_eq_bot]
    exact hπ
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn, ENat.toNat_natCast] at hcoe
  rw [← hn]
  exact_mod_cast hcoe

omit [IsIntegral X] [IsNoetherian X] in
/-- The exceptional curve of the blowup of a closed point `p` with regular two-dimensional local
ring has multiplicity `μ_p(π)` in the divisor of `π`. -/
theorem natCast_specialFiberMultiplicity_comp_pointBlowupCodimensionOnePointEquiv_symm_none
    [IsLocallyNoetherian X] (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) {π : R}
    (hπ : X.presheaf.germ ⊤ p trivial (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)) ≠ 0) :
    (((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberMultiplicity π
        ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none) : ℕ∞) =
      (Ideal.span {(X.presheaf.germ ⊤ p trivial
        (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)))}).localOrder :=
  natCast_specialFiberMultiplicity_comp_blowupToBase_of_apply_eq toBase hp hdim hπ _
    (blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_none hp hdim)

end AlgebraicGeometry.Scheme.Hom
