/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Generators
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Braided

import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Natural

/-!
# Comparison of braided categories on generators

Let `C` and `D` be braided monoidal categories, linear over the same commutative ring `R`. Let `S`
and `T` be split simple families in `C` and `D`, with fusion bases `φ` and `ψ` for the same fusion
rules. Let `G` be a set of labels from which every label other than the unit is reachable
(`TauCeti.FusionRules.reach`). If the F-matrices `F^{abv}_d` with `v ∈ G` and the R-matrices
`R^{vw}_c` with `v, w ∈ G` are the same for `φ` and `ψ`, then there is an `R`-linear braided
equivalence `C ≌ D` that carries `φ` to `ψ`. In particular it sends `S a` to an object isomorphic to
`T a`.

There is also a version for symbols over another ring. Let `D` be linear over a commutative ring
`R'`, let `σ : R →+* R'` be a ring homomorphism, and let `P` and `Q` be F- and R-symbols over `R`.
If the matrices of `ψ` on generators are the images under `σ` of those of `P` and `Q`, then all
F- and R-matrices of `ψ` are (`TauCeti.FusionBasis.symbols_eq_map_of_generators`), and there is an
`R'`-linear braided equivalence from the model of `P.map σ`, braided by `Q.map σ`, to `D`. Both of
these categories are linear over the target ring `R'`. The comparison of `C` and `D` follows by
taking the identity of `R` for `σ`: both are equivalent to the model of the symbols of `φ`.

Agreement of all F- and R-matrices follows from `TauCeti.FSymbols.ext_of_generators_third` and
`TauCeti.RSymbols.ext_of_generators`. The equivalences are then given by reconstruction
(`TauCeti.FusionBasis.exists_braidedEquivalence_model`). Both categories are given, and both
conditions concern one choice of fusion bases. No rigidity is used.

## Main results

* `TauCeti.FusionBasis.exists_braidedEquivalence_map_of_generators`: the equivalence with the model
  of the base-changed symbols.
* `TauCeti.FusionBasis.exists_braidedEquivalence_of_generators`: the equivalence of two categories
  over the same ring.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.7.5, for the braided category defined by F- and R-symbols.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v v' w w' z z'

namespace TauCeti.FusionBasis

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {N : FusionRules ι} {R : Type v}

section BaseChange

variable [CommSemiring R] {R' : Type v'} [CommRing R'] {D : Type w'} [Category.{z'} D]
  [Preadditive D] [Linear R' D] [HasFiniteBiproducts D] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R' D] {T : ι → D} (ψ : FusionBasis R' T N)
  (hT : IsSplitSimpleFamily R' T) {P : FSymbols R N} (Q : RSymbols P) (σ : R →+* R') {G : Set ι}

/-- **Comparison with base-changed symbols on generators.** Let every label other than the unit be
reachable from `G`. If the matrices `F^{abv}_d` and `R^{vw}_c` of the fusion basis `ψ` with
`v, w ∈ G` are the images under `σ` of those of `P` and `Q`, then there is an `R'`-linear braided
equivalence from the model of `P.map σ`, braided by `Q.map σ`, to `D` that carries the standard
fusion basis to `ψ`. In particular it sends `simple a` to an object isomorphic to `T a`. -/
theorem exists_braidedEquivalence_map_of_generators (hG : ∀ a, a ≠ N.unit → a ∈ N.reach G)
    (hF : ∀ a b d, ∀ v ∈ G, (ψ.fSymbols hT).F a b v d = (P.F a b v d).map σ)
    (hR : ∀ v ∈ G, ∀ w ∈ G, ∀ c, (ψ.rSymbols hT).R v w c = (Q.R v w c).map σ) :
    letI := (Q.map σ).braidedCategory
    ∃ (E : FSymbols.Model (P.map σ).toPreFSymbols ≌ D) (_ : E.functor.Braided)
      (_ : E.functor.Additive) (_ : E.functor.Linear R')
      (e : ∀ a, E.functor.obj (FSymbols.Model.simple (P.map σ).toPreFSymbols a) ≅ T a),
        ((P.map σ).standardFusionBasis.map E.functor).congrIso e = ψ := by
  obtain ⟨h, hR'⟩ := ψ.symbols_eq_map_of_generators hT Q σ hG hF hR
  exact ψ.exists_braidedEquivalence_model hT h (Q.map σ) fun a b c i ↦ by
    rw [← hR']
    exact ψ.basis_eq_rSymbols hT a b c i

end BaseChange

section Comparison

variable [CommRing R]
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  {D : Type w'} [Category.{z'} D] [Preadditive D] [Linear R D] [HasFiniteBiproducts D]
  [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D] [MonoidalLinear R D]
  {S : ι → C} {T : ι → D}

/-- **Comparison of braided categories on generators.** Let `C` and `D` be braided monoidal
categories, linear over the same commutative ring `R`. Let `φ` and `ψ` be fusion bases of split
simple families `S` in `C` and `T` in `D`. Let `P`, `Q` be the F- and R-symbols of `φ` and `P'`,
`Q'` those of `ψ`, given by their defining equations. Let every label other than the unit be
reachable from `G`. If `F^{abv}_d` for `v ∈ G` and `R^{vw}_c` for `v, w ∈ G` agree, then there is
an `R`-linear braided equivalence `C ≌ D` that carries `φ` to `ψ`. In particular it sends `S a` to
an object isomorphic to `T a`. -/
theorem exists_braidedEquivalence_of_generators (φ : FusionBasis R S N)
    (hS : IsSplitSimpleFamily R S) (ψ : FusionBasis R T N) (hT : IsSplitSimpleFamily R T)
    {P P' : FSymbols R N} (Q : RSymbols P) (Q' : RSymbols P')
    (hP : ∀ a b c d x, φ.left a b c d x =
      (α_ (S a) (S b) (S c)).hom ≫ ∑ y, P.F a b c d x y • φ.right a b c d y)
    (hQ : ∀ a b c i, φ.basis a b c i =
      ∑ j, Q.R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j))
    (hP' : ∀ a b c d x, ψ.left a b c d x =
      (α_ (T a) (T b) (T c)).hom ≫ ∑ y, P'.F a b c d x y • ψ.right a b c d y)
    (hQ' : ∀ a b c i, ψ.basis a b c i =
      ∑ j, Q'.R a b c i j • ((β_ (T a) (T b)).hom ≫ ψ.basis b a c j))
    {G : Set ι} (hG : ∀ a, a ≠ N.unit → a ∈ N.reach G)
    (hF : ∀ a b d, ∀ v ∈ G, P'.F a b v d = P.F a b v d)
    (hR : ∀ v ∈ G, ∀ w ∈ G, ∀ c, Q'.R v w c = Q.R v w c) :
    ∃ (E : C ≌ D) (_ : E.functor.Braided) (_ : E.functor.Additive) (_ : E.functor.Linear R)
      (e : ∀ a, E.functor.obj (S a) ≅ T a), (φ.map E.functor).congrIso e = ψ := by
  obtain rfl := φ.eq_fSymbols_of_left_eq hS hP
  obtain rfl := φ.eq_rSymbols_of_basis_eq hS hQ
  obtain rfl := ψ.eq_fSymbols_of_left_eq hT hP'
  obtain rfl := ψ.eq_rSymbols_of_basis_eq hT hQ'
  -- Both categories are equivalent to the model of the symbols of `φ`, mapped by the identity.
  let := ((φ.rSymbols hS).map (RingHom.id R)).braidedCategory
  obtain ⟨E₁, _, _, _, e₁, h₁⟩ := φ.exists_braidedEquivalence_map_of_generators hS (φ.rSymbols hS)
    (RingHom.id R) hG (by simp) (by simp)
  obtain ⟨E₂, _, _, _, e₂, h₂⟩ := ψ.exists_braidedEquivalence_map_of_generators hT (φ.rSymbols hS)
    (RingHom.id R) hG (by simpa using hF) (by simpa using hR)
  let : E₁.inverse.Braided := E₁.inverseBraided
  -- The monoidal structure of `E₁.inverseBraided` is `E₁.inverseMonoidal` by definition.
  have : E₁.IsMonoidal :=
    letI := E₁.inverseMonoidal
    inferInstanceAs E₁.toAdjunction.IsMonoidal
  -- The functor of `E₁.symm.trans E₂` is `E₁.inverse ⋙ E₂.functor` by definition, so the instances
  -- of this composite and `congrIso_map_comp` apply to it.
  exact ⟨E₁.symm.trans E₂, inferInstanceAs (E₁.inverse ⋙ E₂.functor).Braided,
    inferInstanceAs (E₁.inverse ⋙ E₂.functor).Additive,
    inferInstanceAs ((E₁.inverse ⋙ E₂.functor).Linear R), _,
    φ.congrIso_map_comp E₁.inverse E₂.functor (congrIso_map_inverse _ E₁ h₁) h₂⟩

end Comparison

end TauCeti.FusionBasis

end
