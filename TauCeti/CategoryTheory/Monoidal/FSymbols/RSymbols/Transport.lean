/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Comap
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction

/-!
# Extracted R-symbols under relabelings and braided functors

The R-symbols extracted from a fusion basis `φ` of a split simple family in a braided category
follow the changes of `φ`:

* for an isomorphism of fusion rules `σ`, the R-matrices of `φ.comap σ` are those of `φ` relabeled
  along `σ⁻¹` (`TauCeti.FusionBasis.comap_rSymbols_R`);
* for a fully faithful linear braided functor `F`, if the image of the family is split simple in the
  target, the R-matrices of `φ.map F` are those of `φ` (`TauCeti.FusionBasis.map_rSymbols_R`).

The statements compare the matrices, because the two sides are R-symbols for F-symbols that are
equal by a theorem and not by definition. The proofs follow those for F-symbols,
`TauCeti.FusionBasis.comap_fSymbols` and `TauCeti.FusionBasis.map_fSymbols`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, for the R-matrix in a fusion basis.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v v' u u' u₁ u₂

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C] [HasFiniteBiproducts C] [BraidedCategory C]
variable {ι : Type u₁} [Fintype ι] [DecidableEq ι] {S : ι → C} {N : FusionRules ι}
  {ι' : Type u₂} {T : ι' → C} {N' : FusionRules ι'}
  (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

variable [Fintype ι'] [DecidableEq ι']

/-- **Extraction of R-symbols commutes with relabeling.** The R-matrices extracted from the fusion
basis relabeled along `σ : N ≃ N'` are those extracted from the original one, relabeled along
`σ⁻¹`. -/
@[simp]
theorem comap_rSymbols_R (ψ : FusionBasis R T N') (hT : IsSplitSimpleFamily R T)
    (σ : N.Equiv N') :
    ((ψ.comap σ).rSymbols (hT.comp_equiv σ.toEquiv)).R =
      ((ψ.rSymbols hT).reindex σ.symm).R := by
  symm
  refine funext₃ fun a b c ↦ (ψ.comap σ).eq_rSymbols_R_of_basis_eq _ fun i ↦ ?_
  rw [comap_basis, ψ.basis_eq_rSymbols hT, ← (σ.finCongr b a c).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [comap_basis, ← RSymbols.reindex_R_finCongr σ, RSymbols.reindex_reindex_symm_R]

/-- **Extraction of R-symbols commutes with braided functors.** Let `F` be a fully faithful linear
braided functor for which the image `a ↦ F.obj (S a)` is again a split simple family. The R-matrices
extracted from the image of a fusion basis of `S` are those extracted from the original one. -/
theorem map_rSymbols_R {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear R D] [HasFiniteBiproducts D]
    [BraidedCategory D] (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Braided]
    (hFS : IsSplitSimpleFamily R fun a ↦ F.obj (S a)) :
    ((φ.map F).rSymbols hFS).R = (φ.rSymbols hS).R := by
  symm
  refine funext₃ fun a b c ↦ (φ.map F).eq_rSymbols_R_of_basis_eq hFS fun i ↦ ?_
  simp only [map_basis, φ.basis_eq_rSymbols hS a b c i, F.map_sum, F.map_smul, F.map_comp,
    Preadditive.comp_sum, Linear.comp_smul, Functor.LaxBraided.braided_assoc]

end TauCeti.FusionBasis
