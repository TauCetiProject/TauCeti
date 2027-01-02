/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.CoordinatePower
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.HomOfEquation

/-!
# A map from the projective line onto a plane cubic whose normalization factor has degree two

This file works out an example of the factorization of a morphism from a regular curve through
the normalization of its scheme-theoretic image
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_fromNormalization_eq_toImage`), showing that the
factor `h : X ⟶ C^ν` need not be birational.

Let `k` be a field and `s = (coordinateFunction k)⁻¹ = S / T` on `ℙ¹_k`. The rational functions
`x = s⁴ - 1` and `y = s² (s⁴ - 1)` satisfy the equation `y² = x³ + x²` of the plane cubic
`E : Y² Z = X² (X + Z)`, so they define a morphism `g : ℙ¹_k ⟶ ℙ²_k`, written in homogeneous
coordinates as `[S : T] ↦ [(S⁴ - T⁴) T² : S² (S⁴ - T⁴) : T⁶]`
(`TauCeti.AlgebraicGeometry.projectiveLine.nodalCubicPlaneHom`). Its scheme-theoretic image is the
cubic, and the rational functions on the cubic pull back to `k(x, y) = k(s²)`, because
`y / x = s²`. Hence the factor `h` of `g` through the normalization of its image has degree
`[k(s) : k(s²)] = 2`, and `h` is not birational. This holds in every characteristic; in
characteristic two the factor `h` is purely inseparable. The cubic is nodal when `char k ≠ 2`
and cuspidal when `char k = 2`. The names below refer to its nodal specialization.

## Main definitions

* `TauCeti.AlgebraicGeometry.projectiveLine.nodalCubicPlaneHom`: the morphism `g : ℙ¹_k ⟶ ℙ²_k`.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.ker_nodalCubicPlaneHom`: the scheme-theoretic image of
  `g` is the cubic `Y² Z = X² (X + Z)`.
* `TauCeti.AlgebraicGeometry.projectiveLine.finrank_fieldRange_functionFieldMap_of_comp_eq_nodal`:
  the factor of `g` through the normalization of its image has degree two.
* `TauCeti.AlgebraicGeometry.projectiveLine.not_isIso_functionFieldMap_of_comp_eq_nodal`: this
  factor is not birational.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example I.5.6.3, Exercise I.5.6
  and Exercise II.6.2.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

universe u

attribute [local instance high] Scheme.functionFieldBaseAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k]

/-- The coordinate `S / T`, inverse to the library's coordinate `T / S`. -/
local notation "s" => (coordinateFunction k)⁻¹

/-- The cubic `Y² Z = X² (X + Z)`, nodal outside characteristic two and cuspidal in it. -/
local notation "E" => (⟨0, 1, 0, 0, 0⟩ : WeierstrassCurve k)

/-- The rational functions `x = s⁴ - 1` and `y = s² (s⁴ - 1)` on `ℙ¹_k` satisfy the equation
`y² = x³ + x²` of the cubic `E`. -/
theorem equation_nodalCubic :
    (WeierstrassCurve.baseChange E (projectiveLine k).functionField).toAffine.Equation
      (s ^ 4 - 1) (s ^ 2 * (s ^ 4 - 1)) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero, map_one]
  ring

/-- The rational function `s⁴ - 1` on `ℙ¹_k` is transcendental over `k`. -/
theorem transcendental_coordinateFunction_inv_pow_four_sub_one :
    Transcendental k (s ^ 4 - 1) := by
  have := (transcendental_coordinateFunction k).inv.aeval (Polynomial.X ^ 4 - Polynomial.C 1)
    (by rw [Polynomial.natDegree_X_pow_sub_C]; norm_num)
    (by rw [Polynomial.leadingCoeff_X_pow_sub_C (by norm_num)]; exact one_mem _)
  simpa using this

/-- **`k(x, y) = k(s²)`**: the rational functions `x = s⁴ - 1` and `y = s² (s⁴ - 1)` generate
the same subfield as `s²`, since `x = (s²)² - 1` and `y / x = s²`. -/
theorem adjoin_nodalCubic : k⟮s ^ 4 - 1, s ^ 2 * (s ^ 4 - 1)⟯ = k⟮s ^ 2⟯ := by
  have ht : s ^ 2 ∈ k⟮s ^ 2⟯ := IntermediateField.mem_adjoin_simple_self k _
  have ha : s ^ 4 - 1 = (s ^ 2) ^ 2 - 1 := by ring
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff, ha]
    exact ⟨sub_mem (pow_mem ht 2) (one_mem _), mul_mem ht (sub_mem (pow_mem ht 2) (one_mem _))⟩
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hne : s ^ 4 - 1 ≠ 0 := (transcendental_coordinateFunction_inv_pow_four_sub_one k).ne_zero
    have h := div_mem (IntermediateField.subset_adjoin k {s ^ 4 - 1, s ^ 2 * (s ^ 4 - 1)}
      (by simp : s ^ 2 * (s ^ 4 - 1) ∈ _)) (IntermediateField.subset_adjoin k _
      (by simp : s ^ 4 - 1 ∈ _))
    rwa [mul_div_cancel_right₀ _ hne] at h

/-- **A map from the projective line onto a plane cubic**: the morphism `ℙ¹_k ⟶ ℙ²_k` given by
the solution `x = s⁴ - 1`, `y = s² (s⁴ - 1)` of the equation of the cubic
`Y² Z = X² (X + Z)`, in homogeneous coordinates `[S : T] ↦ [(S⁴ - T⁴) T² : S² (S⁴ - T⁴) : T⁶]`
with `s = S / T = (coordinateFunction k)⁻¹`. The cubic is nodal outside characteristic two
and cuspidal in it. It is an abbreviation so that the lemmas about
`WeierstrassCurve.planeHomOfEquation` apply to it. -/
noncomputable abbrev nodalCubicPlaneHom :
    projectiveLine k ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) k) :=
  WeierstrassCurve.planeHomOfEquation E (equation_nodalCubic k)
    (transcendental_coordinateFunction_inv_pow_four_sub_one k)

/-- **The image of `nodalCubicPlaneHom` is the plane cubic**: its scheme-theoretic image is cut
out by the ideal sheaf of the projective cubic `Y² Z = X² (X + Z)`. -/
theorem ker_nodalCubicPlaneHom :
    (nodalCubicPlaneHom k).ker =
      (WeierstrassCurve.toProjective E).homogeneousIdeal.projι.ker :=
  WeierstrassCurve.ker_planeHomOfEquation ..

/-- **The normalization factor of the map onto the cubic has degree two**: if
`h : ℙ¹_k ⟶ C^ν` factors `nodalCubicPlaneHom` through the normalization `ν : C^ν ⟶ C` of its
scheme-theoretic image `C`, then `k(ℙ¹)` has degree two over the rational functions pulled back
along `h`, which are those of `k(s²)`. -/
theorem finrank_fieldRange_functionFieldMap_of_comp_eq_nodal
    {h : projectiveLine k ⟶ ((nodalCubicPlaneHom k).image.fromSpecStalk
      (genericPoint (nodalCubicPlaneHom k).image)).normalization} [IsDominant h]
    (hh : h ≫ ((nodalCubicPlaneHom k).image.fromSpecStalk
      (genericPoint (nodalCubicPlaneHom k).image)).fromNormalization =
        (nodalCubicPlaneHom k).toImage) :
    Module.finrank h.functionFieldMap.hom.fieldRange (projectiveLine k).functionField = 2 := by
  rw [WeierstrassCurve.fieldRange_functionFieldMap_of_comp_fromNormalization_eq_toImage _ _ _ hh,
    adjoin_nodalCubic, inv_pow]
  have hinv : k⟮(coordinateFunction k ^ 2)⁻¹⟯ = k⟮coordinateFunction k ^ 2⟯ := by
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.mpr
        (inv_mem (IntermediateField.mem_adjoin_simple_self k _))
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using inv_mem
        (IntermediateField.mem_adjoin_simple_self k ((coordinateFunction k ^ 2)⁻¹))
  rw [hinv]
  exact finrank_adjoin_coordinateFunction_pow k 2

/-- **The normalization factor of the map onto the cubic is not birational**: the factor
`h : ℙ¹_k ⟶ C^ν` of `nodalCubicPlaneHom` through the normalization of its image does not induce
an isomorphism of function fields, as it has degree two. -/
theorem not_isIso_functionFieldMap_of_comp_eq_nodal
    {h : projectiveLine k ⟶ ((nodalCubicPlaneHom k).image.fromSpecStalk
      (genericPoint (nodalCubicPlaneHom k).image)).normalization} [IsDominant h]
    (hh : h ≫ ((nodalCubicPlaneHom k).image.fromSpecStalk
      (genericPoint (nodalCubicPlaneHom k).image)).fromNormalization =
        (nodalCubicPlaneHom k).toImage) :
    ¬ IsIso h.functionFieldMap := by
  intro hiso
  have h2 := finrank_fieldRange_functionFieldMap_of_comp_eq_nodal k hh
  rw [RingHom.fieldRange_eq_top_iff.mpr (ConcreteCategory.bijective_of_isIso _).2] at h2
  -- but the function field has degree one over its top subfield
  have h1 : Module.finrank (⊤ : Subfield (projectiveLine k).functionField)
      (projectiveLine k).functionField = 1 :=
    finrank_eq_one_iff'.mpr ⟨1, one_ne_zero, fun w ↦ ⟨⟨w, Subfield.mem_top w⟩, by
      simp [Subfield.smul_def]⟩⟩
  omega

end TauCeti.AlgebraicGeometry.projectiveLine
