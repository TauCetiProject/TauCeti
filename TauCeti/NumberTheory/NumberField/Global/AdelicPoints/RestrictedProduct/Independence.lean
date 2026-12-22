/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Basic

/-!
# Independence of the restricted product from the integral model

Let `R` be a Dedekind domain with fraction field `K`, and let `M` and `N` be integral models of an
affine group `G = Spec H` over `K`, away from sets `S` and `S'` of places. The restricted product
`Πʳ v, [G(K_v), 𝓗(𝒪_v)]` is formed with the integral points of a chosen model, so it is not
literally the same for `M` and for `N`. This file proves that the choice does not matter: when `S`
and `S'` are finite, the restricting subgroups of `M` and `N` agree at almost all places, and the
identity of `G(𝔸_{K,f})` corresponds, under the comparisons of the finite adelic points with the
two restricted products, to the canonical isomorphism of topological groups between them, which is
the identity in every coordinate.

The two models may live over different sets of places, so this includes the enlargement of the
exceptional set, `N = M.enlarge S'`.

The inclusion `M(𝒪_v) ⊆ N(𝒪_v)` at almost all `v` holds because each of the finitely many
generators of the coordinate algebra of `N` is a coordinate function on `G`, and every coordinate
function is integral on `M(𝒪_v)` at almost all `v`. It uses only that `S` is finite.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.eventually_level_le`,
  `TauCeti.IntegralModel.SIntegerModel.eventually_level_eq`: the restricting subgroups of two
  integral models are contained in one another, and agree, at almost all places.
* `TauCeti.IntegralModel.SIntegerModel.restrictedProductContinuousMulEquiv_trans_congr`: the
  comparisons for two integral models differ by `TauCeti.restrictedProductCongrContinuousMulEquiv`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.6, pp. 6–8.
-/

public section

open IsDedekindDomain Filter TensorProduct
open scoped RestrictedProduct

namespace TauCeti.IntegralModel.SIntegerModel

universe u

open AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S S' : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S) (N : SIntegerModel R K H S')

/-- For integral models `M` and `N` of the same affine group, with `M` defined away from a finite
set of places, the restricting subgroup of `M` is contained in that of `N` at almost all places. -/
theorem eventually_level_le (hS : S.Finite) : ∀ᶠ v in cofinite, M.level v ≤ N.level v := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S'.integer K) N.coord).FG)
  filter_upwards [(eventually_all_finset t).2 fun a _ ↦
    M.eventually_mapsTo_level hS (N.genericFiberEquiv (1 ⊗ₜ a))] with v hv g hg
  by_cases hvS : v ∈ S'
  · simp [hvS]
  · rw [N.level_of_notMem hvS, N.mem_localPoints_iff_of_adjoin_eq_top v hvS ht]
    exact fun a ha ↦ hv a ha hg

/-- Two integral models of the same affine group, each defined away from a finite set of places,
have the same restricting subgroups at almost all places. -/
theorem eventually_level_eq (hS : S.Finite) (hS' : S'.Finite) :
    ∀ᶠ v in cofinite, M.level v = N.level v := by
  filter_upwards [M.eventually_level_le N hS, N.eventually_level_le M hS'] with v h₁ h₂
  exact le_antisymm h₁ h₂

/-- **Independence of the integral model.** For integral models `M` and `N` of the same affine
group `G`, away from finite sets of places, the comparison of `G(𝔸_{K,f})` with the restricted
product for `N` is the comparison for `M` followed by the canonical isomorphism of topological
groups between the two restricted products, which is the identity in every coordinate. -/
theorem restrictedProductContinuousMulEquiv_trans_congr (hS : S.Finite) (hS' : S'.Finite) :
    (M.restrictedProductContinuousMulEquiv hS).trans
        (restrictedProductCongrContinuousMulEquiv M.level N.level
          (M.eventually_level_eq N hS hS')) =
      N.restrictedProductContinuousMulEquiv hS' := by
  ext x v : 2
  simp

/-- The canonical isomorphism between the restricted products of two integral models carries the
family of local components of a finite adelic point for one model to that for the other. This is
`SIntegerModel.restrictedProductContinuousMulEquiv_trans_congr` at a point. -/
theorem restrictedProductCongr_restrictedProductContinuousMulEquiv (hS : S.Finite)
    (hS' : S'.Finite) (h : ∀ᶠ v in cofinite, M.level v = N.level v)
    (x : FiniteAdelicPoints R K H) :
    restrictedProductCongrContinuousMulEquiv M.level N.level h
        (M.restrictedProductContinuousMulEquiv hS x) =
      N.restrictedProductContinuousMulEquiv hS' x := by
  ext v : 1
  simp

end TauCeti.IntegralModel.SIntegerModel
