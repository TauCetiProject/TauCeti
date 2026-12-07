/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.ExtTransposeTensor
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.InverseTranslateExt

/-!
# The inverse Auslander–Reiten translate over a hereditary algebra as a tensor product

Let `A` be an Artin algebra over `R` all of whose left modules have projective dimension at most
one, for instance the path algebra of a finite quiver without oriented cycles over a field, and let
`D = Hom_R(-, E)` be the duality given by a finite injective `R`-module `E` with
`length_R Hom_R(R/𝔪, E) = 1` for every maximal ideal `𝔪`. The dual `D A` of the regular module then
has a finite projective resolution `0 → P₁ → P₀ → D A → 0`, and its transpose
`Tr (D A) ≃ Ext¹_A(D A, A)` is a right `A`-module. This file proves that for every finitely
generated left module `M`,

`τ⁻ M ≃ Tr (D A) ⊗_A M`

as `R`-modules (`ModuleCat.nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct`). This is
the description `τ⁻ ≅ Ext¹_A(D A, A) ⊗_A -` of the inverse translate of a hereditary algebra, which
underlies the identification of the preprojective algebra of a quiver with the tensor algebra of the
bimodule `Ext¹_{kQ}(D(kQ), kQ)`. It combines `τ⁻ M ≃ Ext¹_A(D A, M)`
(`ModuleCat.nonempty_linearEquiv_arInverseTranslate_ext_of_hereditary`) with the computation of
`Ext¹` by the transpose (`TauCeti.transposeTensorEquivExt`). Such a resolution exists
(`ModuleCat.exists_finiteProjectivePresentation_matlisDual_injective`).

## References

* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze embedding for
  deformations of Kleinian singularities*, Comment. Math. Helv. 74 (1999), Lemma 2.2.
* C. M. Ringel, *The preprojective algebra of a quiver*, in *Algebras and modules II*, CMS Conf.
  Proc. 24 (1998), 467--480.
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.Abelian
open scoped ModuleCat.Algebra

universe u w a

attribute [local instance] moduleOfAlgebra isScalarTower_moduleOfAlgebra

variable (R : Type w) [CommRing R] (E : Type w) [AddCommGroup E] [Module R E]
  {A : Type a} [Ring A] [Algebra R A]

/-- The dual of an endomorphism acting as multiplication by `r : R` is multiplication by `r`. -/
private theorem matlisDualOpMap_eq_smul_id {N : ModuleCat.{max a u w} Aᵐᵒᵖ} (r : R) (g : N ⟶ N)
    (hg : ∀ x, g x = r • x) : matlisDualOpMap R E g = r • 𝟙 _ := by
  have h : g = r • 𝟙 N := by
    ext x
    simp [hg]
  rw [h, matlisDualOpMap_smul, matlisDualOpMap_id]

/-- Over `R`, the dual of left multiplication by `algebraMap R A r` on the right regular module is
multiplication by `r` on its dual. -/
private theorem matlisDualRightRegularEnd_algebraMap (r : R) :
    (matlisDualRightRegularEnd.{u, w, w, a} R E (algebraMap R A r)).unop.asHom = r • 𝟙 _ := by
  rw [matlisDualRightRegularEnd_unop_asHom]
  refine matlisDualOpMap_eq_smul_id.{u, w, a} R E r _ fun x ↦ ULift.ext ?_
  -- `R` acts on the bundled module through the algebra map (`ModuleCat.moduleOfAlgebra`).
  change _ = (algebraMap R Aᵐᵒᵖ r • x).down
  simp [Algebra.commutes, MulOpposite.algebraMap_apply]

variable [IsArtinianRing R] [Module.Finite R E] [Module.Finite R A]

open MatlisDual in
/-- The dual of a finitely generated right module over an Artin algebra is finitely generated. -/
private theorem finite_matlisDualOpObj (N : ModuleCat.{max a u w} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ N] :
    Module.Finite A (matlisDualOpObj R E N) := by
  have : Module.Finite R Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have : Module.Finite R N := Module.Finite.trans Aᵐᵒᵖ N
  have : Module.Finite A (MatlisDual R E N) := Module.Finite.of_restrictScalars_finite R _ _
  exact Module.Finite.equiv (matlisDualOpObjEquiv R E N).symm

/-- Over a hereditary Artin algebra, the dual `D A` of the regular module has a finite projective
resolution `0 → P₁ → P₀ → D A → 0` of length one. -/
theorem exists_finiteProjectivePresentation_matlisDual_injective
    [∀ N : ModuleCat.{max a u w} A, HasProjectiveDimensionLE N 1] :
    ∃ Q : FiniteProjectivePresentation
      (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))), Function.Injective Q.p := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : Module.Finite Aᵐᵒᵖ A := Module.Finite.of_restrictScalars_finite R Aᵐᵒᵖ A
  have : Module.Finite Aᵐᵒᵖ (ULift.{max u w} A) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := Aᵐᵒᵖ) (M := A)).symm
  have := finite_matlisDualOpObj.{u, w, a} R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))
  have : Module.FinitePresentation A
      (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))) :=
    Module.finitePresentation_of_finite A _
  exact FiniteProjectivePresentation.exists_injective_p_of_hasProjectiveDimensionLE_one
    inferInstance

variable [Module.Injective R E]

/-- The left `A`-linear equivalence `τ⁻ M ≃ Ext¹_A(D A, M)` of the hereditary case is linear over
the base ring `R`, for the `R`-linear structure of `ModuleCat A` on `Ext`. -/
private theorem nonempty_baseLinearEquiv_arInverseTranslate_ext
    [∀ N : ModuleCat.{max a u w} A, HasProjectiveDimensionLE N 1]
    (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[R]
      Ext (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))) M 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_arInverseTranslate_ext_of_hereditary.{u, w, a} R E M hE
  let ρ := matlisDualRightRegularEnd.{u, w, w, a} R E (A := A)
  refine ⟨{ e.toAddEquiv.trans (ExtWithSourceAction.toExt ρ) with
    map_smul' := fun r x ↦ ?_ }⟩
  -- Unfold the structure-built equivalence to its underlying map. The action of `r` is that of
  -- `algebraMap R A r`, which acts on `Ext` through the dual of left multiplication on the right
  -- regular module, that is through multiplication by `r`.
  change ExtWithSourceAction.toExt ρ (e (r • x)) = r • ExtWithSourceAction.toExt ρ (e x)
  rw [← algebraMap_smul A r x, e.map_smul, ExtWithSourceAction.toExt_smul,
    matlisDualRightRegularEnd_algebraMap, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]

/-- **The inverse Auslander–Reiten translate of a hereditary Artin algebra is a tensor
product.** Let every left `A`-module have projective dimension at most one, and let
`0 → P₁ → P₀ → D A → 0` be a finite projective resolution of the dual of the regular module, given
by a finite projective presentation `Q` with injective relation map. Then for every finitely
generated left module `M`, the inverse translate `τ⁻ M` is `R`-linearly equivalent to the tensor
product with `M` of the Auslander–Reiten transpose `Tr (D A) = Ext¹_A(D A, A)` of `Q`. -/
theorem nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct
    [∀ N : ModuleCat.{max a u w} A, HasProjectiveDimensionLE N 1]
    (Q : FiniteProjectivePresentation
      (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))))
    (hp : Function.Injective Q.p) (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[R]
      BalancedTensorProduct R A (AuslanderReitenTranspose Q.p) M) := by
  obtain ⟨e⟩ := nonempty_baseLinearEquiv_arInverseTranslate_ext.{u, w, a} R E M hE
  exact ⟨e.trans (transposeTensorEquivExt R (Q.shortExact_shortComplex hp) M).symm⟩

end ModuleCat
