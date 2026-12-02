/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Isogeny.Ratio
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RealPeriod
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere

/-!
# The local Kummer images of an isogeny

Let `φ : E₁ → E₂` be a separable isogeny over a field `K`. Its Kummer map
`E₂(K) → H¹(G_K, E₁[φ])` has kernel `φ(E₁(K))`, so its image is a copy of the cokernel
`E₂(K) ⧸ φ(E₁(K))`; its order is the **Kummer-cokernel index** `[E₂(K) : φ(E₁(K))]`. Over a
completion `K_v` of a global field, this image is the local condition at `v` of the `φ`-Selmer
group `Sel_φ`. In Cassels' proof that the Birch–Swinnerton-Dyer quotient is invariant under
isogeny, the ratio of the orders of `Sel_φ(E₁)` and `Sel_φ̂(E₂)` is the global factor
`#E₁(K)[φ] / #E₂(K)[φ̂]` times the product over the places `v` of the local factors

`#H¹_φ(K_v) / #E₁(K_v)[φ] = [E₂(K_v) : φ(E₁(K_v))] / #E₁(K_v)[φ]`,

where `H¹_φ(K_v) ⊆ H¹(G_{K_v}, E₁[φ])` is the image of the local Kummer map.

This file identifies the local conditions with these indices, computes them where the residue
characteristic does not divide `deg φ` and at the real places, and computes their product with
the indices of the dual isogeny `φ̂` at every finite place and at the real places:

* over every field, the image of the Kummer map has order `[E₂(K) : φ(E₁(K))]`
  (`TauCeti.Isogeny.natCard_range_kummerMap`), and so does the local condition at `L i` of the
  `φ`-Selmer structure of a family of extensions `L i`;
* at a finite place `u` of a Dedekind domain with finite residue field, the Kummer image is
  finite when `deg φ` is nonzero in the Dedekind domain, even if `u` divides it;
* over the fraction field `K` of a Dedekind domain with finite residue fields, when `n = deg φ`
  is nonzero in `K`, at every finite place `v`
  `#H¹_φ(K_v) · #H¹_φ̂(K_v) = #E₁(K_v)[φ] · #E₂(K_v)[φ̂] · #(O_v ⧸ n O_v)`,
  the last factor being the inverse of the normalised absolute value of `n` at `v`; this follows
  from `φ̂ ∘ φ = [n]` and the index of `n E₁(K_v)`
  (`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`);
* over the fraction field `K` of a Dedekind domain with finite residue fields, when `deg φ` is
  nonzero in `K`, the local factor is `1` at all but finitely many finite places: there both
  curves have good reduction and the place is prime to `deg φ`, so that
  `TauCeti.Isogeny.Hom.index_range_eq_card_ker_of_isElliptic_integralModel_of_localField` applies.
  This is the finite support of the product of the local factors at the finite places;
* over `ℚ`, the product of these local factors over all places, finite and infinite, is the
  product of local Kummer ratios `TauCeti.Isogeny.kummerRatioProduct`, through which periods and
  Tamagawa numbers enter Cassels' formula;
* over `ℝ`, if `φ^*ω₂ = c ω₁`, the local factor is `Ω(E₂) / (|c| Ω(E₁))`, the ratio of the real
  periods (`TauCeti.Isogeny.abs_mul_realPeriod_mul_index_eq_card_ker_mul`), and the local factors
  of `φ` and `φ̂` multiply to `1 / deg φ`, from `n · #(E(ℝ) ⧸ n E(ℝ)) = #E(ℝ)[n]`
  (`WeierstrassCurve.mul_index_range_nsmul_eq_natCard_torsionBy`). Over `ℂ` the Kummer image is
  trivial (`TauCeti.Isogeny.natCard_range_kummerMap_of_isSepClosed`).

The individual local factor at every finite place `v`, including those dividing `deg φ`, is
`|c|_v⁻¹ · c_v(E₂) / c_v(E₁)` for minimal equations over `O_v` with `φ^*ω₂ = c ω₁` and
Tamagawa numbers `c_v`, when `2 ≠ 0` in `K_v` and `deg φ` is nonzero in the Dedekind domain:
combine `TauCeti.Isogeny.natCard_range_kummerMap` with
`TauCeti.Isogeny.kummerRatio_eq_of_isMinimal`, which is proved on the formal groups.

## Main results

* `TauCeti.Isogeny.natCard_localCondition_selmerStructure`: the local condition of the `φ`-Selmer
  structure at `L i` has order `[E₂(L i) : φ(E₁(L i))]`.
* `TauCeti.Isogeny.kummerRatio_baseChange_eq_natCard_localCondition_selmerStructure_div`: the
  Kummer ratio of `φ` over `L i` is `#H¹_φ(L i) / #E₁(L i)[φ]`.
* `TauCeti.Isogeny.kummerRatioProduct_eq_finprod_natCard_localCondition_selmerStructure_div`: over
  `ℚ`, the product of local Kummer ratios is the product over all places `v` of
  `#H¹_φ(ℚ_v) / #E₁(ℚ_v)[φ]`.
* `TauCeti.Isogeny.finite_range_kummerMap_of_degree_ne_zero`: the local Kummer image at a finite
  place is finite.
* `TauCeti.Isogeny.natCard_localCondition_selmerStructure_mul_natCard_localCondition_dual`: at
  every finite place, the local factors of `φ` and `φ̂` multiply to `#(O_v ⧸ deg φ · O_v)`.
* `TauCeti.Isogeny.eventually_natCard_localCondition_selmerStructure_eq`: for almost every finite
  place `v`, `#H¹_φ(K_v) = #E₁(K_v)[φ]`.
* `TauCeti.Isogeny.natCard_range_kummerMap` together with
  `TauCeti.Isogeny.abs_mul_realPeriod_mul_index_eq_card_ker_mul`: over `ℝ`,
  `|c| Ω(E₁) · #H¹_φ(ℝ) = #E₁(ℝ)[φ] · Ω(E₂)`.
* `TauCeti.Isogeny.degree_mul_natCard_range_kummerMap_mul_natCard_range_kummerMap_dual`: over `ℝ`,
  `deg φ · #H¹_φ(ℝ) · #H¹_φ̂(ℝ) = #E₁(ℝ)[φ] · #E₂(ℝ)[φ̂]`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* E. F. Schaefer, *Class groups and Selmer groups*, J. Number Theory 56 (1996), 79–114, §3.
-/

public section

noncomputable section

open IsDedekindDomain ValuativeRel WeierstrassCurve TauCeti.ContCohomology

namespace TauCeti.Isogeny

open Hom (ofIsogeny)

section Field

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-! ### The local conditions of the `φ`-Selmer structure -/

variable {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))

/-- **The local condition of `Sel_φ` at `L i` has order the local Kummer-cokernel index**
`[E₂(L i) : φ(E₁(L i))]`, for a separable isogeny `φ`: it is the image of the local Kummer map
of `φ` over `L i`. -/
theorem natCard_localCondition_selmerStructure
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (i : ι) [DecidableEq (L i)] :
    Nat.card ((φ.selmerStructure τ).localCondition i) =
      (ofIsogeny (φ.baseChange (L i))).pointMapHom.range.index := by
  rw [selmerStructure_localCondition, ← range_kummerMap,
    natCard_range_kummerMap]

/-- **The local Kummer ratio is the order of the local condition of `Sel_φ` over that of the
local kernel**: for a separable isogeny `φ`, the Kummer ratio of `φ` over `L i` is
`#H¹_φ(L i) / #E₁(L i)[φ]`, where `H¹_φ(L i)` is the local condition at `L i` of the
`φ`-Selmer structure. -/
theorem kummerRatio_baseChange_eq_natCard_localCondition_selmerStructure_div
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (i : ι) [DecidableEq (L i)] :
    (φ.baseChange (L i)).kummerRatio =
      Nat.card ((φ.selmerStructure τ).localCondition i) /
        Nat.card (ofIsogeny (φ.baseChange (L i))).pointMapHom.ker := by
  rw [kummerRatio_def, natCard_localCondition_selmerStructure]

end Field

/-! ### Finite places -/

section Local

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  {u : HeightOneSpectrum A} [Finite (A ⧸ u.asIdeal)] [DecidableEq (u.adicCompletion F)]
  {W₁ W₂ : WeierstrassCurve (u.adicCompletion F)} [W₁.IsElliptic] [W₂.IsElliptic]
  {ψ : Isogeny W₁.toAffine W₂.toAffine}

/-- **The local Kummer image at a finite place is finite** when the degree is nonzero in `A`: it
is a copy of the cokernel `E₂(F_u) ⧸ ψ(E₁(F_u))`, whose finiteness is
`TauCeti.Isogeny.Hom.finiteIndex_range_pointMapHom_of_degree_ne_zero`. The place may divide the
degree. An isogeny whose degree is nonzero in the field is automatically separable
(`TauCeti.Isogeny.isSeparable_dual_and_self_iff`). -/
theorem finite_range_kummerMap_of_degree_ne_zero
    [Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (hψ : (ψ.degree : A) ≠ 0) : Finite ψ.kummerMap.range :=
  finite_range_kummerMap_iff.2 <|
    Hom.finiteIndex_range_pointMapHom_of_degree_ne_zero u (by rwa [Hom.degree_ofIsogeny])

end Local

/-! ### Real places -/

section Real

variable {W₁ W₂ : WeierstrassCurve ℝ} [W₁.IsElliptic] [W₂.IsElliptic]
  (ψ : Isogeny W₁.toAffine W₂.toAffine)

/-- **The local Kummer images of `ψ` and `ψ̂` at a real place**: for an isogeny `ψ` over `ℝ`,

`deg ψ · #H¹_ψ(ℝ) · #H¹_ψ̂(ℝ) = #E₁(ℝ)[ψ] · #E₂(ℝ)[ψ̂]`.

So the product of the local factors `#H¹_ψ(ℝ) / #E₁(ℝ)[ψ]` of `ψ` and of its dual is the inverse
of the absolute value of `deg ψ`. -/
theorem degree_mul_natCard_range_kummerMap_mul_natCard_range_kummerMap_dual :
    ψ.degree * (Nat.card ψ.kummerMap.range * Nat.card ψ.dual.kummerMap.range) =
      Nat.card (ofIsogeny ψ).pointMapHom.ker * Nat.card (ofIsogeny ψ.dual).pointMapHom.ker := by
  rw [natCard_range_kummerMap, natCard_range_kummerMap, ← Hom.dual_ofIsogeny,
    ← Hom.degree_ofIsogeny]
  exact (ofIsogeny ψ).degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual
    (Hom.ofIsogeny_ne_zero ψ)

end Real

/-! ### Almost every place -/

section Global

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, DecidableEq (v.adicCompletion K)]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- **The local Kummer factor is trivial at almost every place**: if `deg φ` is nonzero in `K`,
then for all but finitely many finite places `v`, the local condition `H¹_φ(K_v)` at `v` of the
`φ`-Selmer structure of the completions has the order of the kernel `E₁(K_v)[φ]`. Such a `v` is
prime to `deg φ` and both curves have good reduction there, given by their own equations. -/
theorem eventually_natCard_localCondition_selmerStructure_eq
    (τ : ∀ v : HeightOneSpectrum R,
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (hφ : (φ.degree : K) ≠ 0) :
    ∀ᶠ v in Filter.cofinite, Nat.card ((φ.selmerStructure τ).localCondition v) =
      Nat.card (ofIsogeny (φ.baseChange (v.adicCompletion K))).pointMapHom.ker := by
  have := (φ.isSeparable_dual_and_self_iff.2 hφ).2
  -- away from `T`, `W₁` has good reduction and `v` is prime to `deg φ`
  obtain ⟨T, -, hT₁, hTdeg⟩ := exists_finset_isElliptic_integralModel_adicCompletion R W₁ hφ ∅
  filter_upwards [T.finite_toSet.eventually_cofinite_notMem,
    eventually_isElliptic_integralModel_adicCompletion R W₂] with v hv ⟨_, _⟩
  obtain ⟨_, _⟩ := hT₁ v hv
  rw [natCard_localCondition_selmerStructure]
  exact Hom.index_range_eq_card_ker_of_isElliptic_integralModel_of_localField _ <| by
    have hd : (φ.baseChange (v.adicCompletion K)).degree = φ.degree := degree_map φ _
    rw [Hom.degree_ofIsogeny, hd]
    exact v.natCast_residueField_adicCompletion_eq_zero_iff.not.mpr (hTdeg v hv)

/-- **The local conditions of `Sel_φ` and `Sel_φ̂` at a finite place**: if `n = deg φ` is nonzero
in `K`, then at every finite place `v`, including those dividing `n`,

`#H¹_φ(K_v) · #H¹_φ̂(K_v) = #E₁(K_v)[φ] · #E₂(K_v)[φ̂] · #(O_v ⧸ n O_v)`.

So the product of the local factors `#H¹_φ(K_v) / #E₁(K_v)[φ]` of `φ` and of its dual is the
inverse of the normalised absolute value of `n` at `v`. -/
theorem natCard_localCondition_selmerStructure_mul_natCard_localCondition_dual
    (τ : ∀ v : HeightOneSpectrum R,
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (hφ : (φ.degree : K) ≠ 0) (v : HeightOneSpectrum R) :
    Nat.card ((φ.selmerStructure τ).localCondition v) *
        Nat.card ((φ.dual.selmerStructure τ).localCondition v) =
      Nat.card (ofIsogeny (φ.baseChange (v.adicCompletion K))).pointMapHom.ker *
        Nat.card (ofIsogeny (φ.dual.baseChange (v.adicCompletion K))).pointMapHom.ker *
        Nat.card (v.adicCompletionIntegers K ⧸
          Ideal.span {(φ.degree : v.adicCompletionIntegers K)}) := by
  obtain ⟨_, _⟩ := φ.isSeparable_dual_and_self_iff.2 hφ
  have hdual : ofIsogeny (φ.dual.baseChange (v.adicCompletion K)) =
      (ofIsogeny (φ.baseChange (v.adicCompletion K))).dual := by
    rw [Hom.dual_ofIsogeny]
    exact congrArg ofIsogeny (dual_map φ _)
  have hd : (ofIsogeny (φ.baseChange (v.adicCompletion K))).degree = φ.degree := by
    rw [Hom.degree_ofIsogeny]
    exact degree_map φ _
  rw [natCard_localCondition_selmerStructure, natCard_localCondition_selmerStructure, hdual, ← hd]
  refine Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul v ?_
  rw [hd]
  exact fun h ↦ hφ (by rw [← map_natCast (algebraMap R K), h, map_zero])

end Global

/-! ### The product over all places of `ℚ` -/

section Rat

variable [∀ v : GlobalNumberFields.Place ℚ, DecidableEq v.Completion]
  {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- **The product of the local factors of `Sel_φ` over all places of `ℚ`**: for an isogeny `φ`
over `ℚ`, the product of local Kummer ratios `φ.kummerRatioProduct` is the finitary product, over
the finite and infinite places `v` of `ℚ`, of `#H¹_φ(ℚ_v) / #E₁(ℚ_v)[φ]`, where `H¹_φ(ℚ_v)` is the
local condition at `v` of the `φ`-Selmer structure. This is the product of local factors in
Cassels' formula for `#Sel_φ / #Sel_φ̂`. -/
theorem kummerRatioProduct_eq_finprod_natCard_localCondition_selmerStructure_div
    (τ : ∀ v : GlobalNumberFields.Place ℚ,
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    φ.kummerRatioProduct =
      ∏ᶠ v : GlobalNumberFields.Place ℚ, (Nat.card ((φ.selmerStructure τ).localCondition v) /
        Nat.card (ofIsogeny (φ.baseChange v.Completion)).pointMapHom.ker : ℚ) := by
  have := (φ.isSeparable_dual_and_self_iff.2 (Nat.cast_ne_zero.mpr φ.degree_pos.ne')).2
  rw [kummerRatioProduct_eq_finprod_place]
  exact finprod_congr fun v ↦
    kummerRatio_baseChange_eq_natCard_localCondition_selmerStructure_div φ τ v

end Rat

end TauCeti.Isogeny
