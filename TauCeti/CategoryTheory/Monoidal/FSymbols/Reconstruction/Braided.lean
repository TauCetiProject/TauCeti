/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction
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
summands both sides are then the same combination of fusion vectors.

## Main definitions

* `TauCeti.FSymbols.Reconstruction.extractedBraided`: the reconstruction functor is braided.
* `TauCeti.FSymbols.Reconstruction.extractedEquivalenceBraided`: the same for the functor of the
  reconstruction equivalence.

## Main results

* `TauCeti.FSymbols.Reconstruction.incl_comp_functor_map_braiding_inv`: realization sends the
  inverse of the isomorphism given by pre-R-symbols to the R-matrices.
* `TauCeti.FSymbols.Reconstruction.tensorator_comp_functor_map_braiding`: the tensorator carries the
  isomorphism of the model given by pre-R-symbols to the braiding of `C`.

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

variable [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] (φ : FusionBasis R S N)

/-- **The tensorator is compatible with the braidings.** If the R-matrices of `Q` express each
fusion basis `φ^{ab→c}` in the braided one `(β_ (S a) (S b)).hom ≫ φ^{ba→c}`, then the tensorator of
the reconstruction functor carries the isomorphism of the model given by `Q` to the braiding of
`C`. No hexagon is assumed for `Q`. -/
theorem tensorator_comp_functor_map_braiding
    (h : ∀ a b c i, φ.basis a b c i =
      ∑ j, Q.R a b c i j • ((β_ (S a) (S b)).hom ≫ φ.basis b a c j))
    (X Y : Model P.toPreFSymbols) :
    tensorator _ S φ X Y ≫ (functor _ S).map (Q.braiding X Y).hom =
      (β_ ((functor _ S).obj X) ((functor _ S).obj Y)).hom ≫ tensorator _ S φ Y X := by
  -- Compare the inverses, whose entries are the R-matrices.
  refine (Iso.eq_comp_inv ((functor _ S).mapIso (Q.braiding X Y))).mp ?_
  rw [Category.assoc, Functor.mapIso_inv]
  apply tensor_hom_ext
  intro a b x y
  rw [BraidedCategory.braiding_naturality_assoc, incl_tensorHom_incl_comp_tensorator,
    incl_tensorHom_incl_comp_tensorator_assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [h a b c, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
    incl_comp_functor_map_braiding_inv, Linear.comp_smul, Linear.smul_comp]
  exact Finset.sum_comm

end PreRSymbols

variable [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
  (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- **Braided reconstruction.** The reconstruction functor from the model of the extracted
F-symbols, braided by the extracted R-symbols, is braided. Its monoidal structure is
`TauCeti.FSymbols.Reconstruction.extractedMonoidal`. This is not an instance, because the braiding
of the model depends on the R-symbols. -/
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

/-- The functor of the reconstruction equivalence between the model of the extracted F-symbols,
braided by the extracted R-symbols, and `C` is braided. The functor of the equivalence unfolds to
the reconstruction functor, as in `TauCeti.FSymbols.Reconstruction.extractedEquivalenceMonoidal`.
-/
@[instance_reducible]
def extractedEquivalenceBraided :
    letI := (φ.rSymbols hS).braidedCategory
    (equivalence (φ.fSymbols hS).toPreFSymbols S hS).functor.Braided :=
  extractedBraided S φ hS

/-- The monoidal structure of `TauCeti.FSymbols.Reconstruction.extractedEquivalenceBraided` is the
one of the monoidal reconstruction equivalence. -/
@[simp]
theorem extractedEquivalenceBraided_toMonoidal :
    letI := (φ.rSymbols hS).braidedCategory
    (extractedEquivalenceBraided S φ hS).toMonoidal = extractedEquivalenceMonoidal S φ hS :=
  (rfl)

end TauCeti.FSymbols.Reconstruction

end
