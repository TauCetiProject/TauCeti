/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.DimensionFiltration
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.CodimensionFiltration
public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.Regular

/-!
# Comparison of the codimension and dimension filtrations

Let `X` be a regular noetherian formal scheme of pure dimension `d` with the resolution property,
and let `Y = V(𝒥)` be a closed formal subscheme. The homology class isomorphism
`K₀^Y(X) ≃+ K₀(Coh_Y(X))`, `[E] ↦ ∑ n, (-1)ⁿ [Hⁿ(E)]`, identifies the step `F^{d-i} K₀^Y(X)` of the
filtration by codimension of supports with the step `Fᵢ K₀(Coh_Y(X))` of the filtration by dimension
of supports, for every integer `i`
(`TauCeti.FormalScheme.IdealSheafData.map_homologyClass_strictK0CodimFiltration`). Hence it also
identifies the graded pieces `Gr^{d-i}` and `Grᵢ`
(`TauCeti.FormalScheme.IdealSheafData.codimGrEquivDimGr`).

One inclusion only requires that `𝒪_X` is coherent and `dim X ≤ d`: the homology modules of a strict complex with support in
`Z` are formally supported on `Z`, and `dim Z ≤ i` if `Z` has codimension at least `d - i`. For the
other inclusion, a coherent module formally supported on `Z` with `dim Z ≤ i` has a resolution by a
strict complex with support in `Z`, and `Z` has codimension at least `d - i`, since `X` is regular.

The exponent `d - i` is an integer, not a truncated difference of natural numbers. For `i < 0` both
steps are zero, and for `i ≥ d` both are the whole group if `𝒥` is of finite type.

## Main definitions

* `codimFiltrationEquivDimFiltration hd i`: the isomorphism `F^{d-i} K₀^Y(X) ≃+ Fᵢ K₀(Coh_Y(X))`.
* `codimGrEquivDimGr hd i`: the isomorphism `Gr^{d-i} K₀^Y(X) ≃+ Grᵢ K₀(Coh_Y(X))`.

## Main results

* `map_homologyClass_strictK0CodimFiltration_le`: the homology class map sends `F^{d-i}` into
  `Fᵢ` if `𝒪_X` is coherent and `dim X ≤ d`, also if `X` is not regular.
* `map_homologyClass_strictK0CodimFiltration`: it maps `F^{d-i}` onto `Fᵢ` if `X` is regular.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory

universe w w' u

namespace TauCeti.FormalScheme.IdealSheafData

variable {X : FormalScheme.{u}} {𝒥 : X.IdealSheafData}
  [EssentiallySmall.{w} 𝒥.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w'} 𝒥.cohSupported.FullSubcategory] {d : ℕ}

/-- On a formal scheme of dimension at most `d` with coherent structure sheaf, the homology class
map sends `F^{d-i} K₀^Y(X)` into `Fᵢ K₀(Coh_Y(X))`, for every integer `i`. -/
theorem map_homologyClass_strictK0CodimFiltration_le [X.sheaf.IsCoherentRing] (hd : X.dim ≤ d)
    (i : ℤ) : (strictK0CodimFiltration 𝒥 (d - i)).map (homologyClass.{w, w'} 𝒥) ≤
      cohSupportedK0DimFiltration 𝒥 i := by
  refine AddSubgroup.map_le_iff_le_comap.mpr
    (strictK0CodimFiltration_le_iff.mpr fun 𝒦 h hft hr E hE ↦ ?_)
  obtain ⟨s, hs⟩ := exists_finset_isZero_homology hE
  rw [AddSubgroup.mem_comap, homologyClass_of _ hs]
  exact sum_mem fun n _ ↦ zsmul_mem (cohSupportedK0DimFiltration_le_iff.mp le_rfl 𝒦 h hft
    (subschemeDim_lt_of_toNat_sub_le_subschemeCodim hd hr) _ (cohSupported_homology hE n)) _

variable [X.IsNoetherian]

/-- **Codimension filtration versus dimension filtration.** Let `X` be a regular noetherian formal
scheme of pure dimension `d` with the resolution property. The homology class isomorphism
`K₀^Y(X) ≃+ K₀(Coh_Y(X))` maps `F^{d-i} K₀^Y(X)` onto `Fᵢ K₀(Coh_Y(X))`, for every integer `i`. -/
theorem map_homologyClass_strictK0CodimFiltration [X.IsRegular] [X.HasResolutionProperty]
    (hd : X.HasPureDim d) (i : ℤ) :
    (strictK0CodimFiltration 𝒥 (d - i)).map (homologyClass.{w, w'} 𝒥) =
      cohSupportedK0DimFiltration 𝒥 i := by
  refine (map_homologyClass_strictK0CodimFiltration_le hd.dim_le i).antisymm
    (cohSupportedK0DimFiltration_le_iff.mpr fun 𝒦 h hft hi F hF ↦ ?_)
  obtain ⟨E, f, hE, hf⟩ := exists_strictComplexes_quasiIso_single hd.dim_lt_top hF
  refine ⟨.of ⟨E, strictComplexes_anti h E hE⟩, of_mem_strictK0CodimFiltration h
    ((toNat_sub_le_subschemeCodim_iff hd i).mpr hi) _ hE, ?_⟩
  simpa using homologyClass_of_quasiIso_single (strictComplexes_anti h E hE)
    (cohSupported_anti h F hF) f

/-- A class in `K₀^Y(X)` lies in `F^{d-i}` if and only if its homology class lies in `Fᵢ`, on a
regular noetherian formal scheme of pure dimension `d` with the resolution property. -/
theorem homologyClass_mem_cohSupportedK0DimFiltration_iff [X.IsRegular] [X.HasResolutionProperty]
    (hd : X.HasPureDim d) (i : ℤ) {x : StrictK0 𝒥} :
    homologyClass.{w, w'} 𝒥 x ∈ cohSupportedK0DimFiltration 𝒥 i ↔
      x ∈ strictK0CodimFiltration 𝒥 (d - i) := by
  rw [← map_homologyClass_strictK0CodimFiltration hd i]
  exact AddSubgroup.mem_map_iff_mem (homologyClass_bijective hd.dim_lt_top).injective

section Equiv

variable [X.IsRegular] [X.HasResolutionProperty] (hd : X.HasPureDim d) (i : ℤ)

/-- **The comparison of the filtration steps**: on a regular noetherian formal scheme of pure
dimension `d` with the resolution property, the homology class isomorphism restricts to an
isomorphism `F^{d-i} K₀^Y(X) ≃+ Fᵢ K₀(Coh_Y(X))`, for every integer `i`. -/
noncomputable def codimFiltrationEquivDimFiltration :
    strictK0CodimFiltration.{w} 𝒥 (d - i) ≃+ cohSupportedK0DimFiltration.{w'} 𝒥 i :=
  ((homologyClassEquiv hd.dim_lt_top).addSubgroupMap _).trans <| .addSubgroupCongr <|
    (congrArg (AddSubgroup.map · (strictK0CodimFiltration 𝒥 (d - i)))
      (AddMonoidHom.ext (homologyClassEquiv_apply hd.dim_lt_top))).trans
        (map_homologyClass_strictK0CodimFiltration hd i)

@[simp]
theorem coe_codimFiltrationEquivDimFiltration (x : strictK0CodimFiltration 𝒥 (d - i)) :
    (codimFiltrationEquivDimFiltration.{w, w'} hd i x :
      AbelianK0.{w'} 𝒥.cohSupported.FullSubcategory) = homologyClass 𝒥 x :=
  homologyClassEquiv_apply hd.dim_lt_top _

/-- **The comparison of the graded pieces**: on a regular noetherian formal scheme of pure dimension
`d` with the resolution property, the homology class isomorphism induces an isomorphism
`Gr^{d-i} K₀^Y(X) ≃+ Grᵢ K₀(Coh_Y(X))`, for every integer `i`. -/
noncomputable def codimGrEquivDimGr :
    StrictK0CodimGr.{w} 𝒥 (d - i) ≃+ CohSupportedK0DimGr.{w'} 𝒥 i :=
  QuotientAddGroup.congr _ _ (codimFiltrationEquivDimFiltration hd i) <| by
    refine (AddSubgroup.map_equiv_eq_comap_symm _ _).trans (AddSubgroup.ext fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := (codimFiltrationEquivDimFiltration hd i).surjective y
    have hi : (d : ℤ) - (i - 1) = d - i + 1 := by omega
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf,
      AddMonoidHom.coe_ofClass, AddEquiv.symm_apply_apply, coe_codimFiltrationEquivDimFiltration,
      homologyClass_mem_cohSupportedK0DimFiltration_iff hd, hi]

@[simp]
theorem codimGrEquivDimGr_mk (x : strictK0CodimFiltration 𝒥 (d - i)) :
    codimGrEquivDimGr.{w, w'} hd i (x : StrictK0CodimGr 𝒥 (d - i)) =
      (codimFiltrationEquivDimFiltration hd i x : CohSupportedK0DimGr 𝒥 i) :=
  (rfl)

end Equiv

end TauCeti.FormalScheme.IdealSheafData
