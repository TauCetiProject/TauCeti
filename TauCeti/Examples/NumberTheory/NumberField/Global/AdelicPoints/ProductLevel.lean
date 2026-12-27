/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct.Independence
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Examples for product levels and the choice of an integral model

* Enlarging the finite exceptional set `S` of an integral model does not change the topological
  group `G(𝔸_{K,f})` seen through the restricted product.
* Let `∏_v U_v` be a product level with compact open factors that are, at almost all places, the
  integral points of one integral model away from a finite set of places. The same holds for every
  other integral model away from a finite set of places, so either model shows that `∏_v U_v` is
  compact and open.
* Two compact open subgroups of `G(𝔸_{K,f})` are commensurable.
-/

public section

open Filter IsDedekindDomain TauCeti TauCeti.AdelicPoints TauCeti.IntegralModel
open scoped RestrictedProduct

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S S' : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S) (N : SIntegerModel R K H S')

-- Enlarging the exceptional set of a model from `S` to `S'`.
example [Algebra (S.integer K) (S'.integer K)] [IsScalarTower (S.integer K) (S'.integer K) K]
    (hS : S.Finite) (hS' : S'.Finite) (x : FiniteAdelicPoints R K H) :
    restrictedProductCongrContinuousMulEquiv M.level (M.enlarge S').level
        (M.eventually_level_eq (M.enlarge S') hS hS')
        (M.restrictedProductContinuousMulEquiv hS x) =
      (M.enlarge S').restrictedProductContinuousMulEquiv hS' x :=
  DFunLike.congr_fun
    (M.restrictedProductContinuousMulEquiv_trans_restrictedProductCongrContinuousMulEquiv _ hS
      hS') x

-- A product level defined with the model `M` is compact and open by the criteria for `N`.
example (hS : S.Finite) (hS' : S'.Finite) {U : ∀ v, Subgroup (LocalPoints R K H v)}
    (ho : ∀ v, IsOpen (U v : Set (LocalPoints R K H v)))
    (hc : ∀ v, IsCompact (U v : Set (LocalPoints R K H v)))
    (hU : ∀ᶠ v in cofinite, U v = M.level v) :
    IsOpen (productLevel U : Set (FiniteAdelicPoints R K H)) ∧
      IsCompact (productLevel U : Set (FiniteAdelicPoints R K H)) := by
  have h : ∀ᶠ v in cofinite, U v = N.level v := by
    filter_upwards [hU, M.eventually_level_eq N hS hS'] with v h₁ h₂ using h₁.trans h₂
  exact ⟨N.isOpen_productLevel ho (h.mono fun _ hv ↦ hv.ge),
    N.isCompact_productLevel hS' hc (h.mono fun _ hv ↦ hv.le)⟩

-- Compact open subgroups of `G(𝔸_{K,f})` are commensurable.
example {U V : Subgroup (FiniteAdelicPoints R K H)}
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hVo : IsOpen (V : Set (FiniteAdelicPoints R K H)))
    (hVc : IsCompact (V : Set (FiniteAdelicPoints R K H))) : U.Commensurable V :=
  .of_isCompact_of_isOpen hUc hUo hVc hVo
