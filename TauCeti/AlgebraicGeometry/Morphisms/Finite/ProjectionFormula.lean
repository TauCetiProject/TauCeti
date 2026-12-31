/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.Affine.Degree
public import TauCeti.RingTheory.Intersection.ProjectionFormula
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Fiber
import TauCeti.RingTheory.Localization.LocalizationLocalization

/-!
# The projection formula for finite dominant morphisms

Let `g : X ⟶ Y` be a finite dominant morphism of integral schemes, and `x` a point of `Y` whose
local ring `𝒪_{Y,x}` is noetherian of dimension at most one, such as a closed point of a curve over
a field. For a nonzero function `a` defined near `x`, the orders of vanishing of its pullback
`g^* a` at the finitely many points `y` above `x`, weighted by their residue degrees, add up to
the degree `[K(X) : g^* K(Y)]` times the order of `a` at `x`:

`Σ_{g(y) = x} [κ(y) : κ(x)] · ord_y(g^* a) = [K(X) : g^* K(Y)] · ord_x(a)`

(`AlgebraicGeometry.Scheme.Hom.finsum_residueDegree_mul_toNat_ord_eq_finrank_mul_toNat_ord`).
Neither scheme needs to be normal, and `g` need not be flat: this covers finite birational maps
onto singular curves, where the fibre length of `g` jumps at the singular points.

Over an affine open `U` of `Y` around `x`, the stalks above `x` are the localizations of the
semilocal ring `B = Γ(X, g⁻¹ U)_x` at its maximal ideals, which correspond to the points of the
fibre (`AlgebraicGeometry.Scheme.Hom.exists_equiv_maximalSpectrum`). The ring `B` is finite over
`𝒪_{Y,x}` of rank `[K(X) : g^* K(Y)]`, so the formula is the local projection formula for finite
extensions of local rings of dimension one,
`TauCeti.finsum_toNat_ord_algebraMap_mul_length_quotient_eq_finrank_mul_ord`.

Summed over the points of an effective Cartier divisor `D` on `Y` finite over a field `K`, this
gives the degree of its inverse image,

`dim_K Γ(g⁻¹ D, 𝒪) = [K(X) : g^* K(Y)] · dim_K Γ(D, 𝒪)`

(`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.finrank_comap_subschemeι_comp`),
the identity `g_* g^* D = [K(X) : g^* K(Y)] · D` of divisors measured by degrees. For flat `g`
of constant rank this is `AlgebraicGeometry.Scheme.IdealSheafData.finrank_comap_subschemeι_comp`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finsum_residueDegree_mul_toNat_ord_eq_finrank_mul_toNat_ord`:
  the local projection formula at a point of the target.
* `Scheme.Hom.finsum_residueDegree_mul_ord_functionFieldMap`: the projection formula
  for rational functions at codimension-one points (Fulton, Proposition 1.4(b)).
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.finrank_comap_subschemeι_comp`:
  inverse images of effective Cartier divisors finite over a field multiply degrees by
  `[K(X) : g^* K(Y)]`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.3 (the degree of the pullback of a
  divisor along a finite morphism of curves) and Section 9.2 (the projection formula).
* W. Fulton, *Intersection Theory*, Example 1.7.4 and Appendix A.3.
-/

public section

open CategoryTheory AlgebraicGeometry Order

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

namespace Scheme.Hom

variable (g : X ⟶ Y) [IsFinite g] [IsIntegral X] [IsIntegral Y] [IsDominant g]

/-- Let `S` be a domain finite over a subring `R`, and localize both at a submonoid `M` of nonzero
elements of `R`. The localization of `S` is again a finite domain extension, of the same rank. -/
private lemma isDomain_finite_faithfulSMul_finrank_localization {R S : Type*} [CommRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [FaithfulSMul R S]
    {M : Submonoid R} (hM : M ≤ nonZeroDivisors R) (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization M A] :
    letI := localizationAlgebra (Rₘ := A) (Sₘ := Localization (Algebra.algebraMapSubmonoid S M)) M S
    IsDomain (Localization (Algebra.algebraMapSubmonoid S M)) ∧
      Module.Finite A (Localization (Algebra.algebraMapSubmonoid S M)) ∧
      FaithfulSMul A (Localization (Algebra.algebraMapSubmonoid S M)) ∧
      Module.finrank A (Localization (Algebra.algebraMapSubmonoid S M)) = Module.finrank R S := by
  set B := Localization (Algebra.algebraMapSubmonoid S M)
  let : Algebra A B := localizationAlgebra M S
  have : IsScalarTower R A B := isScalarTower_localizationAlgebra _ _
  have hinj := FaithfulSMul.algebraMap_injective R S
  refine ⟨IsLocalization.isDomain_localization ?_, ?_,
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (localizationAlgebra_injective _ _ hinj), ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    have : IsDomain R := .of_faithfulSMul R S
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero (hM hr)))
  · have : IsLocalization (M.map (algebraMap R S)) B :=
      inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid _ M) B)
    exact .of_isLocalization R S M
  · rw [IsLocalization.finrank_eq A M hM,
      IsLocalizedModule.finrank_eq M (IsScalarTower.toAlgHom R S B).toLinearMap hM]

omit [IsFinite g] [IsIntegral X] [IsIntegral Y] [IsDominant g] in
/-- The residue degree of `g` at `y` can be computed in any localization `T` of the coordinate ring
of an affine `g⁻¹ U` at the prime of `y`, as an algebra over the local ring of `Y` at `g y`. -/
private lemma residueDegree_eq_finrank_of_isLocalization {U : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (g ⁻¹ᵁ U)) (y : X) (hy : g y ∈ U) {T : Type u} [CommRing T] [IsLocalRing T]
    [Algebra (Y.presheaf.stalk (g y)) T] [Algebra Γ(X, g ⁻¹ᵁ U) T]
    [IsLocalization.AtPrime T (hV.primeIdealOf ⟨y, g.mem_preimage.mpr hy⟩).asIdeal]
    (hT : ∀ r, algebraMap (Y.presheaf.stalk (g y)) T (Y.presheaf.germ U (g y) hy r) =
      algebraMap Γ(X, g ⁻¹ᵁ U) T (g.app U r)) :
    ∃ _ : IsLocalHom (algebraMap (Y.presheaf.stalk (g y)) T), g.residueDegree y =
      Module.finrank (IsLocalRing.ResidueField (Y.presheaf.stalk (g y)))
        (IsLocalRing.ResidueField T) := by
  let := Y.presheaf.algebra_section_stalk ⟨g y, hy⟩
  have := hU.isLocalization_stalk ⟨g y, hy⟩
  let := X.presheaf.algebra_section_stalk ⟨y, g.mem_preimage.mpr hy⟩
  have := hV.isLocalization_stalk ⟨y, g.mem_preimage.mpr hy⟩
  let e := IsLocalization.algEquiv (hV.primeIdealOf ⟨y, g.mem_preimage.mpr hy⟩).asIdeal.primeCompl T
    (X.presheaf.stalk y)
  have hcomp : (e : T →+* X.presheaf.stalk y).comp (algebraMap (Y.presheaf.stalk (g y)) T) =
      (g.stalkMap y).hom := by
    refine IsLocalization.ringHom_ext (hU.primeIdealOf ⟨g y, hy⟩).asIdeal.primeCompl
      (RingHom.ext fun r ↦ ?_)
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [show algebraMap Γ(Y, U) (Y.presheaf.stalk (g y)) r = Y.presheaf.germ U (g y) hy r from
      congr($(Y.presheaf.stalk_open_algebraMap ⟨g y, hy⟩) r), hT, AlgEquiv.commutes,
      Scheme.Hom.germ_stalkMap_apply]
    exact congr($(X.presheaf.stalk_open_algebraMap ⟨y, g.mem_preimage.mpr hy⟩) (g.app U r))
  have hloc : IsLocalHom (algebraMap (Y.presheaf.stalk (g y)) T) :=
    ⟨fun a ha ↦ isUnit_of_map_unit (g.stalkMap y).hom a
      (congr($hcomp a) ▸ ha.map (e : T →+* X.presheaf.stalk y))⟩
  exact ⟨hloc, g.residueDegree_eq_finrank_residueField y e.toRingEquiv fun a ↦ congr($hcomp a)⟩

omit [IsFinite g] [IsIntegral X] [IsIntegral Y] [IsDominant g] in
/-- The comparison of one term of the local projection formula. Let `B` be a localization of the
coordinate ring of an affine `g⁻¹ U`, and `m` a maximal ideal of `B` extended from the prime of `y`.
Then the orders at `y` and at `m` agree, and the residue degree at `y` is the length of `B ⧸ m`. -/
private lemma residueDegree_mul_toNat_ord_eq {U : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (g ⁻¹ᵁ U)) (y : X) (hy : g y ∈ U) (N : Submonoid Γ(X, g ⁻¹ᵁ U))
    {B : Type u} [CommRing B] [Algebra Γ(X, g ⁻¹ᵁ U) B] [IsLocalization N B]
    [Algebra (Y.presheaf.stalk (g y)) B]
    (hB : ∀ r, algebraMap (Y.presheaf.stalk (g y)) B (Y.presheaf.germ U (g y) hy r) =
      algebraMap Γ(X, g ⁻¹ᵁ U) B (g.app U r))
    {m : MaximalSpectrum B}
    (hm : m.asIdeal = (hV.primeIdealOf ⟨y, g.mem_preimage.mpr hy⟩).asIdeal.map (algebraMap _ B))
    (f : Γ(Y, U)) :
    g.residueDegree y *
        (Ring.ord (X.presheaf.stalk y) (X.presheaf.germ (g ⁻¹ᵁ U) y (g.mem_preimage.mpr hy)
          (g.app U f))).toNat =
      (Ring.ord (Localization.AtPrime m.asIdeal) (algebraMap B (Localization.AtPrime m.asIdeal)
        (algebraMap (Y.presheaf.stalk (g y)) B (Y.presheaf.germ U (g y) hy f)))).toNat *
        (Module.length (Y.presheaf.stalk (g y)) (B ⧸ m.asIdeal)).toNat := by
  set q := (hV.primeIdealOf ⟨y, g.mem_preimage.mpr hy⟩).asIdeal
  -- The stalk of `X` at `y` and the localization of `B` at `m` both localize `Γ(X, g⁻¹ U)` at `q`.
  have : m.asIdeal.LiesOver q := hm ▸ IsLocalization.liesOver_map_of_isPrime_disjoint N B
    ((IsLocalization.map_algebraMap_ne_top_iff_disjoint N B q).mp (hm ▸ m.isMaximal.ne_top))
  have : IsLocalization.AtPrime (Localization.AtPrime m.asIdeal) q :=
    N.isLocalization_atPrime_of_liesOver _ q m.asIdeal
  let := X.presheaf.algebra_section_stalk ⟨y, g.mem_preimage.mpr hy⟩
  have := hV.isLocalization_stalk ⟨y, g.mem_preimage.mpr hy⟩
  obtain ⟨_, hdeg⟩ := g.residueDegree_eq_finrank_of_isLocalization hU hV y hy
    (T := Localization.AtPrime m.asIdeal) fun r ↦ by
      rw [IsScalarTower.algebraMap_apply (Y.presheaf.stalk (g y)) B, hB,
        ← IsScalarTower.algebraMap_apply]
  rw [hdeg, ← m.toNat_length_quotient_eq_finrank_residueField
    (S := Localization.AtPrime m.asIdeal), hB, ← IsScalarTower.algebraMap_apply, mul_comm,
    ← TauCeti.Ring.ord_algebraMap_isLocalization q.primeCompl (Localization.AtPrime m.asIdeal)
      (X.presheaf.stalk y)]
  congr 3

/-- **The local projection formula.** Let `g : X ⟶ Y` be a finite dominant morphism of integral
schemes and `x` a point of `Y` whose local ring is noetherian of dimension at most one. For a
nonzero section `a` of `𝒪_Y` near `x`, the orders of vanishing of `g^* a` at the points `y` above
`x`, weighted by the residue degrees `[κ(y) : κ(x)]`, add up to `[K(X) : g^* K(Y)] · ord_x(a)`.
The morphism `g` need not be flat and the schemes need not be normal. -/
theorem finsum_residueDegree_mul_toNat_ord_eq_finrank_mul_toNat_ord (x : Y)
    [IsNoetherianRing (Y.presheaf.stalk x)] [Ring.KrullDimLE 1 (Y.presheaf.stalk x)]
    {U : Y.Opens} (hxU : x ∈ U) {a : Γ(Y, U)} (ha : a ≠ 0) :
    ∑ᶠ y : {y : X // g y = x}, g.residueDegree y *
      (Ring.ord (X.presheaf.stalk y) (X.presheaf.germ (g ⁻¹ᵁ U) y
        (g.mem_preimage.mpr (y.property.symm ▸ hxU)) (g.app U a))).toNat =
      Module.finrank g.functionFieldMap.hom.fieldRange X.functionField *
        (Ring.ord (Y.presheaf.stalk x) (Y.presheaf.germ U x hxU a)).toNat := by
  -- Restrict `a` to an affine neighbourhood `W ⊆ U` of `x`; this does not change its germs.
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, (hWU : W ≤ U)⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  simp_rw [← Y.presheaf.germ_res_apply (homOfLE hWU) x hxW a,
    show ∀ y : {y : X // g y = x}, X.presheaf.germ (g ⁻¹ᵁ U) y _ (g.app U a) =
      X.presheaf.germ (g ⁻¹ᵁ W) y (g.mem_preimage.mpr (y.property.symm ▸ hxW)) (g.app W
        (Y.presheaf.map (homOfLE hWU).op a)) from fun y ↦ by
    rw [← ConcreteCategory.comp_apply (Y.presheaf.map _) (g.app W), g.naturality,
      ConcreteCategory.comp_apply, X.presheaf.germ_res_apply']]
  -- Set up `A = 𝒪_{Y,x}`, the localization of `R = Γ(Y, W)` at the prime `p` of `x`, and the
  -- semilocal ring `B`, the localization of `S = Γ(X, g⁻¹ W)` at the complement of `p`.
  have hV : IsAffineOpen (g ⁻¹ᵁ W) := hW.preimage g
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have : Nonempty (g ⁻¹ᵁ W) :=
    have ⟨y, hy⟩ := g.denseRange.exists_mem_open W.isOpen ⟨x, hxW⟩; ⟨⟨y, hy⟩⟩
  have hfin : (g.appLE W (g ⁻¹ᵁ W) le_rfl).hom.Finite := g.app_eq_appLE ▸ g.finite_app W hW
  algebraize [(g.appLE W (g ⁻¹ᵁ W) le_rfl).hom]
  have : FaithfulSMul Γ(Y, W) Γ(X, g ⁻¹ᵁ W) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (g.appLE_injective_of_isDominant W (g ⁻¹ᵁ W) le_rfl)
  let := Y.presheaf.algebra_section_stalk ⟨x, hxW⟩
  have := hW.isLocalization_stalk ⟨x, hxW⟩
  set p := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  set B := Localization (Algebra.algebraMapSubmonoid Γ(X, g ⁻¹ᵁ W) p.primeCompl)
  let : Algebra (Y.presheaf.stalk x) B := localizationAlgebra p.primeCompl Γ(X, g ⁻¹ᵁ W)
  have : IsScalarTower Γ(Y, W) (Y.presheaf.stalk x) B := isScalarTower_localizationAlgebra _ _
  -- `B` has rank `[K(X) : g^* K(Y)]` over `A`: localization does not change the rank of `S`.
  obtain ⟨_, _, _, hrank⟩ := isDomain_finite_faithfulSMul_finrank_localization
    (S := Γ(X, g ⁻¹ᵁ W)) p.primeCompl_le_nonZeroDivisors (Y.presheaf.stalk x)
  -- Apply the local projection formula to `A ⟶ B`, and match its terms with the points of the
  -- fibre through `e`.
  obtain ⟨e, he⟩ := g.exists_equiv_maximalSpectrum hW hxW
  rw [← g.finrank_appLE_eq_finrank_fieldRange_functionFieldMap hW, ← hrank,
    ← TauCeti.finsum_toNat_ord_algebraMap_mul_length_quotient_eq_finrank_mul_ord
      (fun m ↦ Localization.AtPrime m.asIdeal) (fun h ↦ ha (germ_injective_of_isIntegral Y x hxU
        (by rw [← Y.presheaf.germ_res_apply (homOfLE hWU) x hxW a, h, map_zero]))),
    ← finsum_comp_equiv e]
  refine finsum_congr fun y ↦ ?_
  have hyV : (y : X) ∈ g ⁻¹ᵁ W := g.mem_preimage.mpr (y.property.symm ▸ hxW)
  have hm := he y
  generalize e y = m at hm ⊢
  rcases y with ⟨y, rfl⟩
  refine g.residueDegree_mul_toNat_ord_eq hW hV y hyV
    (Algebra.algebraMapSubmonoid Γ(X, g ⁻¹ᵁ W) p.primeCompl) (fun r ↦ ?_) hm _
  rw [← show algebraMap Γ(Y, W) (Y.presheaf.stalk (g y)) r = Y.presheaf.germ W (g y) hxW r from
    congr($(Y.presheaf.stalk_open_algebraMap ⟨g y, hxW⟩) r), ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply Γ(Y, W) Γ(X, g ⁻¹ᵁ W) B, g.app_eq_appLE]
  rfl

variable [IsLocallyNoetherian Y] in
/-- The order of a nonzero rational function, multiplied by the degree of a finite dominant map,
equals the sum of the orders at the codimension-one points of the fiber weighted by residue degrees
(Fulton, Proposition 1.4(b)). -/
lemma finsum_residueDegree_mul_ord_functionFieldMap {x : Y} (hx : coheight x = 1)
    (r : Y.functionFieldˣ) :
    ∑ᶠ y : {y : X // g y = x},
      (g.residueDegree y : ℤ) * @Scheme.ord X _ (LocallyOfFiniteType.isLocallyNoetherian g)
        (g.functionFieldMap (r : Y.functionField)) y =
      (g.toRationalMap.topologicalDegree : ℤ) * Y.ord (r : Y.functionField) x := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective Γ(Y, U) (r : Y.functionField)
  have hab : (r : Y.functionField) =
      Y.germToFunctionField U a / Y.germToFunctionField U b := hab.symm
  have habne := div_ne_zero_iff.mp (hab ▸ r.ne_zero)
  have ha : a ≠ 0 := fun h ↦ habne.1 (by rw [h, map_zero])
  have hb : b ≠ 0 := fun h ↦ habne.2 (by rw [h, map_zero])
  let : Fintype {y : X // g y = x} := (g.finite_preimage_singleton x).fintype
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hy (y : {y : X // g y = x}) : coheight (y : X) = 1 :=
    g.coheight_eq_one_of_coheight_apply_eq_one y ((congrArg coheight y.property).trans hx)
  -- Apply the stalk-order projection formula to the numerator and denominator separately.
  have hgerm {c : Γ(Y, U)} (hc : c ≠ 0) :
      ∑ y : {y : X // g y = x},
        (g.residueDegree y : ℤ) * X.ord (g.functionFieldMap (Y.germToFunctionField U c)) y =
        (g.toRationalMap.topologicalDegree : ℤ) * Y.ord (Y.germToFunctionField U c) x := by
    have h := g.finsum_residueDegree_mul_toNat_ord_eq_finrank_mul_toNat_ord x hxU hc
    have hp (y : {y : X // g y = x}) :
        X.ord (g.functionFieldMap (Y.germToFunctionField U c)) y =
          ((Ring.ord (X.presheaf.stalk y) (X.presheaf.germ (g ⁻¹ᵁ U) y
            (g.mem_preimage.mpr (y.property.symm ▸ hxU)) (g.app U c))).toNat : ℤ) := by
      have hpoint : g.functionFieldMap (Y.germToFunctionField U c) =
          X.germToFunctionField (g ⁻¹ᵁ U) (g.app U c) := by
        rw [← ConcreteCategory.comp_apply, g.germToFunctionField_functionFieldMap,
          ConcreteCategory.comp_apply]
      rw [hpoint,
        ← X.algebraMap_germ_eq_germToFunctionField (g.mem_preimage.mpr (y.property.symm ▸ hxU)),
        TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk (hy y)]
    simp_rw [hp, ← Y.algebraMap_germ_eq_germToFunctionField hxU,
      TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk hx, finsum_eq_sum_of_fintype] at h ⊢
    rw [Scheme.Hom.topologicalDegree_toRationalMap]
    exact_mod_cast h
  have hm : g.functionFieldMap (r : Y.functionField) =
      g.functionFieldMap (Y.germToFunctionField U a) /
        g.functionFieldMap (Y.germToFunctionField U b) :=
    (congrArg g.functionFieldMap hab).trans (map_div₀ g.functionFieldMap.hom _ _)
  have hma := (map_ne_zero g.functionFieldMap.hom).2 habne.1
  have hmb := (map_ne_zero g.functionFieldMap.hom).2 habne.2
  simp_rw [finsum_eq_sum_of_fintype, hm, X.ord_div _ hma hmb, mul_sub, Finset.sum_sub_distrib]
  rw [hab, Y.ord_div _ habne.1 habne.2, mul_sub, ← hgerm ha, ← hgerm hb]

/-- The local projection formula for an effective Cartier divisor `D = V(I)` on `Y`: at a point
`x`, the local multiplicities of `g⁻¹ D` above `x`, weighted by residue degrees, add up to
`[K(X) : g^* K(Y)]` times the local multiplicity of `D` at `x`. -/
private lemma finsum_residueDegree_mul_length_stalkIdeal_comap {I : Y.IdealSheafData}
    (hI : I.IsEffectiveCartier) (x : Y) [IsNoetherianRing (Y.presheaf.stalk x)]
    [Ring.KrullDimLE 1 (Y.presheaf.stalk x)] :
    ∑ᶠ y : {y : X // g y = x}, g.residueDegree y * (Module.length (X.presheaf.stalk y)
      (X.presheaf.stalk y ⧸ (I.comap g).stalkIdeal y)).toNat =
      Module.finrank g.functionFieldMap.hom.fieldRange X.functionField *
        (Module.length (Y.presheaf.stalk x) (Y.presheaf.stalk x ⧸ I.stalkIdeal x)).toNat := by
  obtain ⟨U, hxU, a, ha, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI x
  have : Nonempty U.val := ⟨⟨x, hxU⟩⟩
  have ha₀ : a ≠ 0 := fun h ↦ one_ne_zero (ha (show a • (1 : Γ(Y, U)) = a • 0 by simp [h]))
  rw [I.stalkIdeal_eq_map U x hxU, hUa, Ideal.map_span, Set.image_singleton]
  refine (finsum_congr fun y ↦ ?_).trans
    (finsum_residueDegree_mul_toNat_ord_eq_finrank_mul_toNat_ord g x hxU ha₀)
  rw [Scheme.IdealSheafData.stalkIdeal_comap, I.stalkIdeal_eq_map U _ (y.property.symm ▸ hxU),
    hUa, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    Scheme.Hom.germ_stalkMap_apply]
  rfl

end Scheme.Hom

namespace Scheme.IdealSheafData.IsEffectiveCartier

/-- **Inverse images of divisors along a finite dominant morphism.** Let `g : X ⟶ Y` be a finite
dominant morphism of integral schemes, `Y` locally noetherian, and `D = V(I)` an effective Cartier
divisor on `Y` finite over a field `K`. Then
`dim_K Γ(g⁻¹ D, 𝒪) = [K(X) : g^* K(Y)] · dim_K Γ(D, 𝒪)`, the dimensions being the ranks of the
finite morphisms to `Spec K`. Unlike `Scheme.IdealSheafData.finrank_comap_subschemeι_comp`, no
flatness is needed: `Y` may be a singular curve. No dimension bound on `Y` is needed either: by
Krull's principal ideal theorem, the local rings of `Y` along `D` have dimension at most one. -/
theorem finrank_comap_subschemeι_comp {K : Type u} [Field K] {I : Y.IdealSheafData}
    (hI : I.IsEffectiveCartier) (g : X ⟶ Y) [IsFinite g] [IsIntegral X] [IsIntegral Y]
    [IsDominant g] [IsLocallyNoetherian Y] (f : Y ⟶ Spec (.of K)) [IsFinite (I.subschemeι ≫ f)]
    (s : Spec (.of K)) :
    ((I.comap g).subschemeι ≫ g ≫ f).finrank s =
      Module.finrank g.functionFieldMap.hom.fieldRange X.functionField *
        (I.subschemeι ≫ f).finrank s := by
  have := I.isFinite_comap_subschemeι_comp f g
  have : IsLocallyArtinian (Spec (.of K)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have : IsLocallyArtinian I.subscheme := .of_locallyQuasiFinite (I.subschemeι ≫ f)
  rw [Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion _ (g ≫ f) s,
    Scheme.Hom.finrank_comp_eq_finsum_of_isClosedImmersion _ f s, ker_subschemeι, ker_subschemeι,
    ← TauCeti.finsum_fiberwise g _ (((I.comap g).finite_support_length_stalkIdeal (g ≫ f)).subset
      (Function.support_mul_subset_right _ _)),
    mul_finsum]
  -- Regroup by the fibres of `g`, and apply the local projection formula at each point of `D`.
  refine finsum_congr fun x ↦ ?_
  by_cases hx : x ∈ I.support
  · have := hI.krullDimLE_one_stalk hx
    rw [mul_left_comm, ← g.finsum_residueDegree_mul_length_stalkIdeal_comap hI x, mul_finsum]
    refine finsum_congr fun y ↦ ?_
    rw [Scheme.Hom.residueDegree_comp, y.property, mul_assoc]
  -- Off the support of `D`, both sides vanish.
  have hstalk {Z : Scheme.{u}} (J : Z.IdealSheafData) (z : Z) (hz : z ∉ J.support) :
      (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z ⧸ J.stalkIdeal z)).toNat = 0 := by
    have : J.stalkIdeal z = ⊤ :=
      by_contra fun h ↦ hz ((J.mem_support_iff_stalkIdeal_ne_top z).mpr h)
    simp [this]
  rw [hstalk I x hx, mul_zero, mul_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun y ↦ ?_
  rw [hstalk (I.comap g) y (by rwa [support_comap, ← SetLike.mem_coe,
    TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, y.property]), mul_zero]

end Scheme.IdealSheafData.IsEffectiveCartier

end AlgebraicGeometry
