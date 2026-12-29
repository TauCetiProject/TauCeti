/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.RSymbols
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Extraction
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Extracted R-symbols under gauges, relabelings and braided functors

The R-symbols extracted from a fusion basis `φ` of a split simple family in a braided category
follow the changes of `φ`:

* for a normalized gauge `g`, the R-matrices of `g • φ` are those of `φ` changed by `g`
  (`TauCeti.FusionBasis.smul_rSymbols_R`);
* for an isomorphism of fusion rules `σ`, the R-matrices of `φ.comap σ` are those of `φ` relabeled
  along `σ⁻¹` (`TauCeti.FusionBasis.comap_rSymbols_R`);
* for a fully faithful linear braided functor `F`, the R-matrices of `φ.map F` are those of `φ`
  (`TauCeti.FusionBasis.map_rSymbols_R`).

The statements compare the matrices, because the two sides are R-symbols for F-symbols that are
equal by a theorem and not by definition.

It follows that the F-symbols and R-symbols extracted in fusion bases of any two split simple
families of one braided category differ by one relabeling and one normalized gauge, acting on both
(`TauCeti.FusionBasis.exists_rSymbols_eq_smul_reindex`).

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, equations (239)–(242), pp. 90–91.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v v' u u' u₁ u₂

namespace TauCeti

namespace FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable {ι : Type u₁} {S : ι → C} {N : FusionRules ι} {ι' : Type u₂} {T : ι' → C}
  {N' : FusionRules ι'}

variable [Fintype ι] [DecidableEq ι] [MonoidalPreadditive C] [MonoidalLinear R C]
  [HasFiniteBiproducts C]

section Extraction

variable [BraidedCategory C] (φ : FusionBasis R S N) (hS : IsSplitSimpleFamily R S)

/-- **Extraction of R-symbols is gauge equivariant.** The R-matrices extracted in the fusion basis
`g • φ` are those extracted in `φ`, changed by the gauge `g`. -/
@[simp]
theorem smul_rSymbols_R (g : N.gaugeGroup R) :
    ((g • φ).rSymbols hS).R = ((φ.rSymbols hS).changeGauge g).R := by
  symm
  refine funext₃ fun a b c ↦ (g • φ).eq_rSymbols_R_of_basis_eq hS fun i ↦ ?_
  have h : ((φ.rSymbols hS).changeGauge g).R a b c * (g.val b a c).val =
      (g.val a b c).val * (φ.rSymbols hS).R a b c := by
    rw [RSymbols.changeGauge_toPreRSymbols, PreRSymbols.changeGauge_R, Matrix.mul_assoc,
      (g.val b a c).inv_val, Matrix.mul_one]
  simp only [smul_basis, φ.basis_eq_rSymbols hS a b c, Preadditive.comp_sum, Linear.comp_smul,
    ← Matrix.sum_mul_apply_smul, h]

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

/-- **Extraction of R-symbols commutes with braided functors.** The R-matrices extracted from the
image of a fusion basis under a fully faithful linear braided functor are those extracted from the
original one. -/
theorem map_rSymbols_R {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear R D] [HasFiniteBiproducts D]
    [BraidedCategory D] (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful] [F.Braided]
    (hFS : IsSplitSimpleFamily R fun a ↦ F.obj (S a)) :
    ((φ.map F).rSymbols hFS).R = (φ.rSymbols hS).R := by
  symm
  refine funext₃ fun a b c ↦ (φ.map F).eq_rSymbols_R_of_basis_eq hFS fun i ↦ ?_
  simp only [map_basis, φ.basis_eq_rSymbols hS a b c i, F.map_sum, F.map_smul, F.map_comp,
    Preadditive.comp_sum, Linear.comp_smul, Functor.LaxBraided.braided_assoc]

end Extraction

variable [Fintype ι'] [DecidableEq ι'] [StrongRankCondition R] (φ : FusionBasis R S N)
  (ψ : FusionBasis R T N') (hS : IsSplitSimpleFamily R S) (hT : IsSplitSimpleFamily R T)

omit [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
include hS hT in
/-- **Comparison of fusion bases of two families.** Any two split simple families `S` and `T` with
fusion bases are related by an isomorphism of fusion rules `σ` with `S a ≅ T (σ a)`. Along suitable
such isomorphisms, the fusion basis of `S` is a gauge transform of the relabeled fusion basis of
`T`. -/
theorem exists_congrIso_eq_smul_comap [Finite ι] [Finite ι'] :
    ∃ (σ : N.Equiv N') (g : N.gaugeGroup R) (e : ∀ a, S a ≅ T (σ a)),
      φ.congrIso e = g • ψ.comap σ := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  obtain ⟨σ, -, hσ, -⟩ := φ.exists_fSymbols_eq_smul_reindex hS ψ hT
  obtain ⟨u, g, hg⟩ :=
    (φ.congrIso fun a ↦ (hσ a).some).exists_congrIso_eq_smul (ψ.comap σ)
  exact ⟨σ, g, fun a ↦ (hσ a).some ≪≫ u a, by rw [← congrIso_congrIso, hg]⟩

/-- **Comparison of extracted braided data.** The F-symbols and R-symbols extracted in fusion bases
of any two split simple families of a braided category differ by a relabeling and a normalized
gauge, the same for both. The relabeling `σ` is the bijection of the labels for which `S a` is
isomorphic to `T (σ a)`. -/
theorem exists_rSymbols_eq_smul_reindex [BraidedCategory C] :
    ∃ (σ : N.Equiv N') (g : N'.gaugeGroup R), (∀ a, Nonempty (S a ≅ T (σ a))) ∧
      (⟨ψ.fSymbols hT, ψ.rSymbols hT⟩ : Σ P : FSymbols R N', RSymbols P) =
        g • ⟨(φ.fSymbols hS).reindex σ, (φ.rSymbols hS).reindex σ⟩ := by
  obtain ⟨τ, g, e, h⟩ := ψ.exists_congrIso_eq_smul_comap φ hT hS
  have hSτ := hS.comp_equiv τ.toEquiv
  refine ⟨τ.symm, g, fun a ↦ ⟨eqToIso (congrArg S (τ.apply_symm_apply a).symm) ≪≫
    (e (τ.symm a)).symm⟩, ?_⟩
  rw [FusionRules.gaugeGroup.smul_sigma_mk]
  refine RSymbols.sigma_ext ?_ ?_
  · rw [← ψ.congrIso_fSymbols e hT hSτ, h, smul_fSymbols, comap_fSymbols _ _ hS]
  · rw [← ψ.congrIso_rSymbols_R hT e hSτ, h, smul_rSymbols_R]
    funext a b c
    simp only [RSymbols.changeGauge_toPreRSymbols, PreRSymbols.changeGauge_R,
      φ.comap_rSymbols_R hS]

end FusionBasis

end TauCeti
