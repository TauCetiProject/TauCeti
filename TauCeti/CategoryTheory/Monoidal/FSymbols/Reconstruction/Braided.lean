/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.FusionBasis
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reconstruction.Monoidal

/-!
# Braided reconstruction from extracted F- and R-symbols

Let `S` be a split simple family with a fusion basis `φ` in a braided monoidal `R`-linear category
`C`. The model of the extracted F-symbols is equivalent to `C` as a linear monoidal category, by the
reconstruction functor. This file proves that the functor is braided for the braiding of the model
given by the extracted R-symbols.

The compatibility with the braidings needs only the defining property of the R-matrices: it holds
for pre-R-symbols `Q` of any F-symbols `P`, if the R-matrices of `Q` express the fusion basis
`φ^{ab→c}` in the braided one, `φ^{ab→c}_i = ∑ j, R^{ab}_c[i,j] • (β ≫ φ^{ba→c}_j)`. On a pair of
summands both sides are then the same combination of fusion vectors. Neither the hexagons of `Q` nor
additivity of the tensor product of `C` is used.

## Main definitions

* `TauCeti.FSymbols.Reconstruction.extractedBraided`: the reconstruction functor is braided.

## Main results

* `TauCeti.FSymbols.Reconstruction.incl_comp_functor_map_braiding_inv`: realization sends the
  inverse of the isomorphism given by pre-R-symbols to the R-matrices.
* `TauCeti.FSymbols.Reconstruction.tensorator_comp_functor_map_braiding`: the tensorator carries the
  isomorphism of the model given by pre-R-symbols to the braiding of `C`.
* `TauCeti.FusionBasis.exists_braidedEquivalence_model`: a category with given F- and R-symbols is
  equivalent to their model as a linear braided category, by an equivalence that carries the
  standard fusion basis to the given one.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.7.5, for the braiding of the category defined by F- and R-symbols, and §E.3 for the
  R-matrix in a fusion basis.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace TauCeti.FSymbols.Reconstruction

universe u v w z

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v} [CommRing R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] (S : ι → C)

section PreRSymbols

variable {P : FSymbols R N} (Q : PreRSymbols P)

/-- Realization sends the inverse of the isomorphism `X ⊗ Y ≅ Y ⊗ X` given by pre-R-symbols to the
R-matrices: on the summand of the basis vector `(y, x, j)` it is the combination of the inclusions
of the basis vectors `(x, y, i)` with coefficients the column `j` of `R^{ab}_c`. -/
theorem incl_comp_functor_map_braiding_inv (X Y : Model P.toPreFSymbols) {a b c : ι}
    (x : X.basis a) (y : Y.basis b) (j : Fin (N.N b a c)) :
    incl _ S (Model.tensorObj Y X) c ⟨b, a, y, x, j⟩ ≫ (functor _ S).map (Q.braiding X Y).inv =
      ∑ i : Fin (N.N a b c), Q.R a b c i j •
        incl _ S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩ := by
  classical
  refine (incl_comp_functor_map _ S _ c _).trans ((Model.sum_tensorObj_basis X Y c _).trans ?_)
  rw [Fintype.sum_eq_single a fun a' ha ↦ ?_, Fintype.sum_eq_single b fun b' hb ↦ ?_,
    Fintype.sum_eq_single x fun x' hx ↦ ?_, Fintype.sum_eq_single y fun y' hy ↦ ?_]
  · simp only [PreRSymbols.braiding_inv_entry, and_self, ite_true]
    -- `X ⊗ Y` in the model unfolds to `Model.tensorObj X Y`.
    rfl
  · simp [hy.symm]
  · simp [hx.symm]
  · simp [Q.braiding_inv_entry_of_grade_ne _ _ _ _ _ _ _ _ (Or.inr hb.symm)]
  · simp [Q.braiding_inv_entry_of_grade_ne _ _ _ _ _ _ _ _ (Or.inl ha.symm)]

variable [MonoidalCategory C] [BraidedCategory C] (φ : FusionBasis R S N)

/-- **The tensorator is compatible with the braidings.** If the R-matrices of `Q` express each
fusion basis `φ^{ab→c}` in the braided one `(β_ (S a) (S b)).hom ≫ φ^{ba→c}`, then the tensorator of
the reconstruction functor carries the isomorphism of the model given by `Q` to the braiding of
`C`. No hexagon is assumed for `Q`, and the tensor product of `C` need not be additive. -/
theorem tensorator_comp_functor_map_braiding
    (h : ∀ a b c i, φ.basis a b c i =
      ∑ j, Q.R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j))
    (X Y : Model P.toPreFSymbols) :
    tensorator _ S φ X Y ≫ (functor _ S).map (Q.braiding X Y).hom =
      (β_ ((functor _ S).obj X) ((functor _ S).obj Y)).hom ≫ tensorator _ S φ Y X := by
  -- Compare the inverses, whose entries are the R-matrices.
  refine (Iso.eq_comp_inv ((functor _ S).mapIso (Q.braiding X Y))).mp ?_
  rw [Category.assoc, Functor.mapIso_inv]
  -- On each pair of summands, braid the projections and expand `φ^{ab→c}` in the braided basis.
  have key (a b : ι) (x : X.basis a) (y : Y.basis b) :
      ∑ c, ∑ i : Fin (N.N a b c), (proj _ S X a x ⊗ₘ proj _ S Y b y) ≫ φ.basis a b c i ≫
          incl _ S (Model.tensorObj X Y) c ⟨a, b, x, y, i⟩ =
        ∑ c, ∑ j : Fin (N.N b a c), (β_ ((functor _ S).obj X) ((functor _ S).obj Y)).hom ≫
          (proj _ S Y b y ⊗ₘ proj _ S X a x) ≫ φ.basis b a c j ≫
            incl _ S (Model.tensorObj Y X) c ⟨b, a, y, x, j⟩ ≫
              (functor _ S).map (Q.braiding X Y).inv := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [h a b c, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      incl_comp_functor_map_braiding_inv, Linear.comp_smul, Linear.smul_comp,
      BraidedCategory.braiding_naturality_assoc]
    exact Finset.sum_comm
  simp only [tensorator_eq_sum, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, key]
  -- Exchange the sums over the basis vectors of `X` with those over the basis vectors of `Y`.
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans <| Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      Finset.sum_comm

end PreRSymbols

variable [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- **Braided reconstruction.** The reconstruction functor from the model of the extracted
F-symbols, braided by the extracted R-symbols, is braided. Its monoidal structure is
`TauCeti.FSymbols.Reconstruction.extractedMonoidal`. This is not an instance, because the braiding
of the model depends on the R-symbols.

The functor of `TauCeti.FSymbols.Reconstruction.equivalence` unfolds to the reconstruction functor
(`TauCeti.FSymbols.Reconstruction.equivalence_functor`), so this is also a braided structure on the
functor of the reconstruction equivalence. -/
@[instance_reducible]
def extractedBraided :
    letI := (φ.rSymbols hS).braidedCategory
    (functor (φ.fSymbols hS).toPreFSymbols S).Braided :=
  letI := (φ.rSymbols hS).braidedCategory
  { extractedMonoidal S φ hS with
    braided X Y := by
      have h := tensorator_comp_functor_map_braiding S (φ.rSymbols hS).toPreRSymbols φ
        (φ.basis_eq_rSymbols hS) X Y
      rwa [← extractedMonoidal_μ S φ hS X Y, ← extractedMonoidal_μ S φ hS Y X,
        ← RSymbols.braidedCategory_braiding] at h }

/-- The monoidal structure of `TauCeti.FSymbols.Reconstruction.extractedBraided` is the one of the
monoidal reconstruction. -/
@[simp]
theorem extractedBraided_toMonoidal :
    letI := (φ.rSymbols hS).braidedCategory
    (extractedBraided S φ hS).toMonoidal = extractedMonoidal S φ hS :=
  (rfl)

end TauCeti.FSymbols.Reconstruction

namespace TauCeti.FusionBasis

universe u v w z

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}
  {C : Type w} [Category.{z} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] {S : ι → C}

/-- **Braided reconstruction for given symbols.** Let `S` be a split simple family with a fusion
basis `φ` whose F-symbols are `P`, and let `Q` be R-symbols for `P` that express `φ` in the braided
fusion basis. There is a linear braided equivalence from the model of `P`, braided by `Q`, and
isomorphisms of the images of the simple objects with the members of `S` that carry the standard
fusion basis to `φ`. The proof takes the reconstruction equivalence, since `Q` is the system of
R-symbols extracted from `φ`. -/
theorem exists_braidedEquivalence_model (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)
    {P : FSymbols R N} (h : φ.fSymbols hS = P) (Q : RSymbols P)
    (hQ : ∀ a b c i, φ.basis a b c i =
      ∑ j, Q.R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j)) :
    letI := Q.braidedCategory
    ∃ (E : FSymbols.Model P.toPreFSymbols ≌ C) (_ : E.functor.Braided) (_ : E.functor.Additive)
      (_ : E.functor.Linear R)
      (e : ∀ a, E.functor.obj (FSymbols.Model.simple P.toPreFSymbols a) ≅ S a),
        (P.standardFusionBasis.map E.functor).congrIso e = φ := by
  subst h
  obtain rfl : Q = φ.rSymbols hS := φ.eq_rSymbols_of_basis_eq hS hQ
  -- The functor of the reconstruction equivalence unfolds to the reconstruction functor.
  exact ⟨FSymbols.Reconstruction.equivalence _ S hS,
    FSymbols.Reconstruction.extractedBraided S φ hS,
    inferInstanceAs (FSymbols.Reconstruction.functor _ S).Additive, inferInstance,
    FSymbols.Reconstruction.simpleIso _ S, φ.congrIso_map_reconstructionFunctor hS⟩

end TauCeti.FusionBasis

end
