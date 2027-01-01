/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extensionality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extensionality
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Braided
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Transport

import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Natural

/-!
# Comparison of braided categories on generators

Let `C` and `D` be braided monoidal linear categories with split simple families `S` and `T`,
indexed by the same labels, and with fusion bases `φ` and `ψ` for the same fusion rules. Let `G` be
a set of labels from which every label other than the unit is reachable
(`TauCeti.FusionRules.reach`). If the F-matrices `F^{abv}_d` with `v ∈ G` and the R-matrices
`R^{vw}_c` with `v, w ∈ G` are the same for `φ` and `ψ`, then there is a linear braided equivalence
`C ≌ D` that carries `φ` to `ψ`. In particular it sends `S a` to an object isomorphic to `T a`.

The categories may be linear over different rings. For a ring homomorphism `σ` and F- and R-symbols
`P` and `Q` over its source, suppose that the matrices of `ψ` on generators are the images under `σ`
of those of `P` and `Q`. Then all F- and R-matrices of `ψ` are, and `D` is equivalent to the model
of `P.map σ`, braided by `Q.map σ`.

Agreement of all F- and R-matrices follows from `TauCeti.FSymbols.ext_of_generators_third` and
`TauCeti.RSymbols.ext_of_generators`. The equivalences are then given by reconstruction. Both
categories are given, and both conditions concern one choice of fusion bases. No rigidity is used.

## Main results

* `TauCeti.FusionBasis.exists_braidedEquivalence_model`: a category with given F- and R-symbols is
  equivalent to their model as a linear braided category.
* `TauCeti.FusionBasis.symbols_eq_map_of_generators`: if the F- and R-matrices of a fusion basis are
  base changes on generators, then they all are.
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

section Model

variable [CommRing R] {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] {S : ι → C}

/-- **Braided reconstruction for given symbols.** Let `S` be a split simple family with a fusion
basis `φ` whose F-symbols are `P`, and let `Q` be R-symbols for `P` that express `φ` in the braided
fusion basis. There is a linear braided equivalence from the model of `P`, braided by `Q`, and
isomorphisms of the images of the simple objects with the members of `S` that carry the standard
fusion basis to `φ`. The proof takes the reconstruction functor. -/
theorem exists_braidedEquivalence_model (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)
    {P : FSymbols R N} (h : φ.fSymbols hS = P) (Q : RSymbols P)
    (hQ : ∀ a b c i, φ.basis a b c i =
      ∑ j, Q.R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j)) :
    letI := Q.braidedCategory
    ∃ (E : FSymbols.Model P.toPreFSymbols ≌ C) (_ : E.functor.Braided) (_ : E.functor.Additive)
      (_ : E.functor.Linear R)
      (e : ∀ a, E.functor.obj (FSymbols.Model.simple P.toPreFSymbols a) ≅ S a),
        (P.standardFusionBasis.map E.functor).congrIso e = φ := by
  let := Q.braidedCategory
  have := FSymbols.Reconstruction.isEquivalence_functor P.toPreFSymbols S hS
  refine ⟨(FSymbols.Reconstruction.functor P.toPreFSymbols S).asEquivalence,
    FSymbols.Reconstruction.braidedOfEq S φ hS h Q hQ,
    inferInstanceAs (FSymbols.Reconstruction.functor P.toPreFSymbols S).Additive,
    inferInstanceAs ((FSymbols.Reconstruction.functor P.toPreFSymbols S).Linear R),
    FSymbols.Reconstruction.simpleIso _ S, ?_⟩
  subst h
  have hm := (FSymbols.Reconstruction.braidedOfEq_toMonoidal S φ hS rfl Q hQ).trans
    (FSymbols.Reconstruction.monoidalOfEq_rfl S φ hS)
  -- The functor of `asEquivalence` is the reconstruction functor. Its monoidal structure is the
  -- extracted one by `hm`.
  suffices ∀ m : (FSymbols.Reconstruction.functor (φ.fSymbols hS).toPreFSymbols S).Monoidal,
      m = FSymbols.Reconstruction.extractedMonoidal S φ hS →
        ((φ.fSymbols hS).standardFusionBasis.map
          (FSymbols.Reconstruction.functor (φ.fSymbols hS).toPreFSymbols S)).congrIso
            (FSymbols.Reconstruction.simpleIso _ S) = φ from this _ hm
  rintro _ rfl
  exact φ.congrIso_map_reconstructionFunctor hS

end Model

section BaseChange

variable [CommSemiring R] {R' : Type v'} [CommRing R'] {D : Type w'} [Category.{z'} D]
  [Preadditive D] [Linear R' D] [HasFiniteBiproducts D] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalPreadditive D] [MonoidalLinear R' D] {T : ι → D} (ψ : FusionBasis R' T N)
  (hT : IsSplitSimpleFamily R' T) {P : FSymbols R N} (Q : RSymbols P) (σ : R →+* R') {G : Set ι}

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

/-- **Comparison with base-changed symbols on generators.** Let every label other than the unit be
reachable from `G`. If the matrices `F^{abv}_d` and `R^{vw}_c` of the fusion basis `ψ` with
`v, w ∈ G` are the images under `σ` of those of `P` and `Q`, then there is a linear braided
equivalence from the model of `P.map σ`, braided by `Q.map σ`, that carries the standard fusion
basis to `ψ`. In particular it sends `simple a` to an object isomorphic to `T a`. -/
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

/-- **Comparison of braided categories on generators.** Let `φ` and `ψ` be fusion bases of split
simple families `S` in `C` and `T` in `D`. Let `P`, `Q` be the F- and R-symbols of `φ` and `P'`,
`Q'` those of `ψ`, given by their defining equations. Let every label other than the unit be
reachable from `G`. If `F^{abv}_d` for `v ∈ G` and `R^{vw}_c` for `v, w ∈ G` agree, then there is a
linear braided equivalence `C ≌ D` that carries `φ` to `ψ`. In particular it sends `S a` to an
object isomorphic to `T a`. -/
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
  obtain rfl : P' = P := FSymbols.ext_of_generators_third G hG hF
  obtain rfl : Q' = Q := RSymbols.ext_of_generators hG hG fun v hv w hw ↦ funext (hR v hv w hw)
  let := Q'.braidedCategory
  obtain ⟨E₁, _, _, _, e₁, h₁⟩ :=
    φ.exists_braidedEquivalence_model hS (φ.eq_fSymbols_of_left_eq hS hP).symm Q' hQ
  obtain ⟨E₂, _, _, _, e₂, h₂⟩ :=
    ψ.exists_braidedEquivalence_model hT (ψ.eq_fSymbols_of_left_eq hT hP').symm Q' hQ'
  let : E₁.inverse.Braided := E₁.inverseBraided
  -- The monoidal structure of `E₁.inverseBraided` is `E₁.inverseMonoidal` by definition.
  have : E₁.IsMonoidal :=
    letI := E₁.inverseMonoidal
    inferInstanceAs E₁.toAdjunction.IsMonoidal
  exact ⟨E₁.symm.trans E₂, inferInstanceAs (E₁.inverse ⋙ E₂.functor).Braided,
    inferInstanceAs (E₁.inverse ⋙ E₂.functor).Additive,
    inferInstanceAs ((E₁.inverse ⋙ E₂.functor).Linear R), _,
    congrIso_map_comp E₁.inverse E₂.functor (congrIso_map_inverse E₁ h₁) h₂⟩

end Comparison

end TauCeti.FusionBasis

end
