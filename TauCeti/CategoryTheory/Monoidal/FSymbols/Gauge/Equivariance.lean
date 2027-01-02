/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.RSymbols
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Transport
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Extracted R-symbols under gauges

Let `φ` be a fusion basis of a split simple family in a braided category. For a normalized gauge
`g`, the R-matrices extracted from `g • φ` are those extracted from `φ`, changed by `g`
(`TauCeti.FusionBasis.smul_rSymbols_R`). The statement compares the matrices, because the two sides
are R-symbols for F-symbols that are equal by a theorem and not by definition. The proof follows the
one for F-symbols, `TauCeti.FusionBasis.smul_fSymbols`.

Take two split simple families of one braided category, indexed by finite types, over a commutative
semiring with the strong rank condition. The F-symbols and R-symbols extracted in fusion bases of
the two families differ by one relabeling and one normalized gauge, acting on both
(`TauCeti.FusionBasis.exists_rSymbols_eq_smul_reindex`).

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, equations (239)–(242), pp. 90–91.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u₁ u₂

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
    rw [RSymbols.changeGauge_toPreRSymbols]
    exact (φ.rSymbols hS).toPreRSymbols.changeGauge_R_mul g a b c
  simp only [smul_basis, φ.basis_eq_rSymbols hS a b c, Preadditive.comp_sum, Linear.comp_smul,
    ← Matrix.sum_mul_apply_smul, h]

end Extraction

variable [Fintype ι'] [DecidableEq ι'] [StrongRankCondition R] (φ : FusionBasis R S N)
  (ψ : FusionBasis R T N') (hS : IsSplitSimpleFamily R S) (hT : IsSplitSimpleFamily R T)

/-- **Comparison of extracted braided data.** Over a commutative semiring with the strong rank
condition, the F-symbols and R-symbols extracted in fusion bases of any two split simple families of
a braided category, indexed by finite types, differ by a relabeling and a normalized gauge, the same
for both. The relabeling `σ` is the bijection of the labels for which `S a` is isomorphic to
`T (σ a)`. -/
theorem exists_rSymbols_eq_smul_reindex [BraidedCategory C] :
    ∃ (σ : N.Equiv N') (g : N'.gaugeGroup R), (∀ a, Nonempty (S a ≅ T (σ a))) ∧
      (⟨ψ.fSymbols hT, ψ.rSymbols hT⟩ : Σ P : FSymbols R N', RSymbols P) =
        g • ⟨(φ.fSymbols hS).reindex σ, (φ.rSymbols hS).reindex σ⟩ := by
  obtain ⟨τ, g, e, h⟩ := ψ.exists_congrIso_eq_smul_comap hT φ hS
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
