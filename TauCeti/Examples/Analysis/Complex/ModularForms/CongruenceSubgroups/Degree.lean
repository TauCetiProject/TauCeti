/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Compactified
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# Checks for the function field of `X₁(13)`: degree `84` over `ℂ(j)` and the fibre over `1728`

The field of meromorphic functions on `X₁(N)` is an extension of `ℂ(j)` of degree
`d = [PSL(2, ℤ) : ±Γ₁(N)]`, the degree of the map `X₁(N) → X(1)`
(`Subgroup.finrank_upperHalfPlaneModularFunctionField_eq_degree_compactifiedQuotientMap`). At
level one `d = 1` and the field is `ℂ(j)` (`TauCeti.ModularGroup.jRatFuncEquiv`). These checks
evaluate the degree at level one and at `N = 13`, where `d = 84`, and the fibre of
`X₁(13) → X(1)` over the point where `j = 1728`.

## Main results

* `finrank_upperHalfPlaneModularFunctionField_top`: at level one the degree over `ℂ(j)` is `1`.
* `degree_compactifiedQuotientMap_Gamma1_thirteen`: `X₁(13) → X(1)` has degree `84`, half of
  `[SL(2, ℤ) : Γ₁(13)] = 168`, since `-I ∉ Γ₁(13)`.
* `finrank_upperHalfPlaneModularFunctionField_Gamma1_thirteen` and
  `natDegree_minpoly_le_eighty_four`: the meromorphic function field of `X₁(13)` is an extension
  of `ℂ(j)` of degree `84`, so no meromorphic function on `X₁(13)` has a minimal polynomial of
  degree `85` over `ℂ(j)`.
* `localMultiplicity_eq_two_of_mem_fiber_I`, `ncard_fiber_I` and `mem_branchValues_I`: the point
  of `X(1)` where `j = 1728` is the orbit of `i` (`TauCeti.ModularGroup.jBiholomorph_I`), and over
  it `X₁(13) → X(1)` has `42` points, each of multiplicity `2`. The stabilizer of `i` in `PSL(2, ℤ)`
  has order `2`, while `Γ₁(13)` has no elliptic points. So `1728` is a branch value, and an
  argument which needs `84` distinct points in a fibre cannot use this one.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §3.1.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup TauCeti TauCeti.RiemannSurface
  Subgroup.CompactifiedQuotient

open scoped MatrixGroups IntermediateField

namespace TauCeti.Examples.GammaOneThirteen

/-- **At level one the degree is `1`**: the meromorphic functions on `X(1)` are the rational
functions of `j` (`TauCeti.ModularGroup.jRatFuncEquiv`), and `[PSL(2, ℤ) : ±SL(2, ℤ)] = 1`. -/
theorem finrank_upperHalfPlaneModularFunctionField_top :
    Module.finrank ℂ⟮ModularForm.meromorphicJ⟯
      (⊤ : Subgroup SL(2, ℤ)).upperHalfPlaneModularFunctionField = 1 := by
  rw [Subgroup.finrank_upperHalfPlaneModularFunctionField_eq_degree_compactifiedQuotientMap,
    Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R]
  simp [top_le_iff.mp (Subgroup.le_withCenter ⊤)]

/-- **`X₁(13) → X(1)` has degree `84`**: `[SL(2, ℤ) : Γ₁(13)] = 12 · 14 = 168`
(`CongruenceSubgroup.Gamma1_prime_index`), and `-I ∉ Γ₁(13)` halves it
(`CongruenceSubgroup.two_mul_degree_compactifiedQuotientMap_Gamma1`). -/
theorem degree_compactifiedQuotientMap_Gamma1_thirteen :
    degree (Subgroup.compactifiedQuotientMap
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R) = 84 := by
  have hindex : (Gamma1 13).index = 168 := Gamma1_prime_index 13 (by decide)
  have h := two_mul_degree_compactifiedQuotientMap_Gamma1 (N := 13) (by norm_num)
  omega

/-- **The meromorphic function field of `X₁(13)` has degree `84` over `ℂ(j)`**: the degree of
`X₁(13) → X(1)`. -/
theorem finrank_upperHalfPlaneModularFunctionField_Gamma1_thirteen :
    Module.finrank ℂ⟮ModularForm.meromorphicJ⟯
      (Gamma1 13).upperHalfPlaneModularFunctionField = 84 := by
  rw [Subgroup.finrank_upperHalfPlaneModularFunctionField_eq_degree_compactifiedQuotientMap,
    degree_compactifiedQuotientMap_Gamma1_thirteen]

/-- **No meromorphic function on `X₁(13)` has degree `85` over `ℂ(j)`.** Seen on the upper
half-plane, every meromorphic function on `X₁(13)` has a minimal polynomial over `ℂ(j)` of degree
at most `84`, the degree of the field extension. -/
theorem natDegree_minpoly_le_eighty_four
    (G : MeromorphicFunction ((Gamma1 13).map sl2zToPSL2R).CompactifiedQuotient) :
    (minpoly ℂ⟮ModularForm.meromorphicJ⟯
      (Subgroup.compactifiedQuotientUpperHalfPlaneComap _ G)).natDegree ≤ 84 := by
  have h := minpoly.natDegree_le (A := ℂ⟮ModularForm.meromorphicJ⟯)
    (⟨_, (Subgroup.mem_upperHalfPlaneModularFunctionField_iff _ _).2 ⟨G, rfl⟩⟩ :
      (Gamma1 13).upperHalfPlaneModularFunctionField)
  rwa [IntermediateField.minpoly_eq,
    finrank_upperHalfPlaneModularFunctionField_Gamma1_thirteen] at h

/-- **Over `j = 1728`, every point of `X₁(13)` has multiplicity `2`.** The point of `X(1)` where
`j = 1728` is the orbit of `i` (`TauCeti.ModularGroup.jBiholomorph_I`). At a point `w` in that
orbit, the multiplicity of `X₁(13) → X(1)` is the index of the stabilizer of `w` in the image of
`Γ₁(13)`, which is trivial, in its stabilizer in `PSL(2, ℤ)`, which has order `2`. -/
theorem localMultiplicity_eq_two_of_mem_fiber_I
    {x : ((Gamma1 13).map sl2zToPSL2R).CompactifiedQuotient}
    (hx : Subgroup.compactifiedQuotientMap (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R x =
      ofQuotient (Quotient.mk'' UpperHalfPlane.I)) :
    localMultiplicity (Subgroup.compactifiedQuotientMap
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R) x = 2 := by
  cases x with
  | ofCusp C => simp at hx
  | ofQuotient p =>
    induction p using Quotient.inductionOn with | h w => ?_
    rw [Subgroup.compactifiedQuotientMap_ofQuotient] at hx
    have hw : orbitRel psl2zToPSL2R.range ℍ w UpperHalfPlane.I :=
      Quotient.exact (ofQuotient_injective hx)
    have hsource : stabilizer ((Gamma1 13).map sl2zToPSL2R) w = ⊥ :=
      stabilizer_Gamma1_map_eq_bot (by norm_num) w
    have htarget : Nat.card (stabilizer psl2zToPSL2R.range w) = 2 :=
      (card_stabilizer_of_orbitRel hw).trans ModularGroup.card_stabilizer_psl2zToPSL2RRange_I
    have hmul := Subgroup.card_stabilizer_mul_ellipticRamificationIndex
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R w
    rw [localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex]
    simpa only [hsource, htarget, Subgroup.card_bot, one_mul] using hmul

/-- **Over `j = 1728`, `X₁(13)` has `42` points**: their multiplicities `2` add up to the degree
`84` of `X₁(13) → X(1)`. -/
theorem ncard_fiber_I :
    (Subgroup.compactifiedQuotientMap (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R ⁻¹'
      {ofQuotient (Quotient.mk'' UpperHalfPlane.I)}).ncard = 42 := by
  let π := Fuchsian.compactifiedQuotientFiniteHolomorphicMap
    (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hdegree := fiberMultiplicitySum_eq_degree π.holomorphic π.not_eventuallyConst
    (ofQuotient (Quotient.mk'' UpperHalfPlane.I))
  rw [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap, fiberMultiplicitySum_def,
    degree_compactifiedQuotientMap_Gamma1_thirteen] at hdegree
  set f := Subgroup.compactifiedQuotientMap (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  set y := ofQuotient (Quotient.mk'' UpperHalfPlane.I)
  have hsum : ∑ᶠ x ∈ f ⁻¹' {y}, localMultiplicity f x = (f ⁻¹' {y}).ncard • 2 := by
    rw [← Set.finsum_mem_const]
    exact finsum_mem_congr rfl fun x hx ↦
      localMultiplicity_eq_two_of_mem_fiber_I (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx))
  rw [hsum, smul_eq_mul] at hdegree
  omega

/-- **`1728` is a branch value of `X₁(13) → X(1)`**: the points over it have multiplicity `2`. -/
theorem mem_branchValues_I :
    ofQuotient (Quotient.mk'' UpperHalfPlane.I) ∈ (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
      (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R).branchValues := by
  obtain ⟨x, hx⟩ := (Fuchsian.compactifiedQuotientFiniteHolomorphicMap
    (Gamma1 13).map_sl2zToPSL2R_le_range_psl2zToPSL2R).surjective
      (ofQuotient (Quotient.mk'' UpperHalfPlane.I))
  refine (FiniteHolomorphicMap.mem_branchValues_iff _ _).2 ⟨x, hx, ?_⟩
  rw [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] at hx ⊢
  rw [localMultiplicity_eq_two_of_mem_fiber_I hx]
  norm_num

end TauCeti.Examples.GammaOneThirteen
