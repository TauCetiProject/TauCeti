/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extensionality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extensionality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

/-!
# Extracted F- and R-symbols are determined on generators

Let `ψ` be a fusion basis of a split simple family in a braided linear category, and let `G` be a
set of labels from which every label other than the unit is reachable
(`TauCeti.FusionRules.reach`). Let `P` and `Q` be F- and R-symbols over another commutative
semiring, with a ring homomorphism `σ` to the coefficients of the category. If the F-matrices
`F^{abv}_d` with `v ∈ G` and the R-matrices `R^{vw}_c` with `v, w ∈ G` extracted from `ψ` are the
images under `σ` of those of `P` and `Q`, then all F- and R-matrices extracted from `ψ` are.

## Main results

* `TauCeti.FusionBasis.symbols_eq_map_of_generators`: if the F- and R-matrices of a fusion basis are
  base changes on generators, then they all are.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v v' w z

namespace TauCeti.FusionBasis

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {N : FusionRules ι} {R : Type v} [CommSemiring R]
  {R' : Type v'} [CommSemiring R'] {D : Type w} [Category.{z} D] [Preadditive D] [Linear R' D]
  [HasFiniteBiproducts D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
  [MonoidalLinear R' D] {T : ι → D} (ψ : FusionBasis R' T N) (hT : IsSplitSimpleFamily R' T)
  {P : FSymbols R N} (Q : RSymbols P) (σ : R →+* R') {G : Set ι}

/-- **Symbols that are base changes on generators are base changes.** Let every label other than the
unit be reachable from `G`. If the matrices `F^{abv}_d` and `R^{vw}_c` of the fusion basis `ψ` with
`v, w ∈ G` are the images under `σ` of those of `P` and `Q`, then so are all F- and R-matrices. -/
theorem symbols_eq_map_of_generators (hG : ∀ a, a ≠ N.unit → a ∈ N.reach G)
    (hF : ∀ a b d, ∀ v ∈ G, (ψ.fSymbols hT).F a b v d = (P.F a b v d).map σ)
    (hR : ∀ v ∈ G, ∀ w ∈ G, ∀ c, (ψ.rSymbols hT).R v w c = (Q.R v w c).map σ) :
    ψ.fSymbols hT = P.map σ ∧ (ψ.rSymbols hT).R = (Q.map σ).R := by
  have h : ψ.fSymbols hT = P.map σ := FSymbols.ext_of_generators_third G hG fun a b d v hv ↦
    (hF a b d v hv).trans (PreFSymbols.map_F σ P.toPreFSymbols a b v d).symm
  exact ⟨h, RSymbols.R_eq_of_generators h hG hG fun v hv w hw ↦ funext fun c ↦
    (hR v hv w hw c).trans (Q.map_R σ v w c).symm⟩

end TauCeti.FusionBasis
