/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Translate
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.DualTransposeExt
public import TauCeti.Algebra.Category.ModuleCat.Projective.Presentation.Dimension
import TauCeti.RingTheory.GlobalDimension.MulOpposite

/-!
# Computing the inverse Auslander–Reiten translate by Ext¹

Let `A` be an Artin algebra over `R` and let `D = Hom_R(-, E)`, where `E` is finite
and injective over `R` with `length_R Hom_R(R/𝔪, E) = 1` for every maximal ideal `𝔪`.
For a finitely generated left module `M`, if the right module `D M` has projective dimension
at most one, there is a left `A`-linear equivalence `τ⁻ M ≃ Ext¹_A(D A, M)`. The action on
Ext is pullback along the dual of left multiplication on the right regular module. Over a
right hereditary algebra the projective dimension bound is automatic. The equivalence is also
`R`-linear for the `R`-linear structure of `ModuleCat A` on Ext
(`ModuleCat.nonempty_baseLinearEquiv_arInverseTranslate_ext`).

The computation starts from `ModuleCat.nonempty_iso_arInverseTranslate` and uses the
dual Ext comparison and `ModuleCat.matlisDualEvalIso`.

Over a hereditary Artin algebra, one whose left modules all have projective dimension at most
one, the right modules do too, by Auslander's equality of left and right global dimension
(`TauCeti.globalDimension_mulOpposite_of_moduleFinite`). So there `τ⁻ M ≃ Ext¹_A(D A, M)` for every
finitely generated `M` (`ModuleCat.nonempty_linearEquiv_arInverseTranslate_ext_of_hereditary`).
This applies, for instance, to the path algebra of a finite quiver without oriented cycles.

This is the Ext description used in Grant, *The Nakayama automorphism of a self-injective
preprojective algebra*, https://arxiv.org/abs/1906.11817, Proposition 2.5.
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.Abelian
open scoped ModuleCat.Algebra

universe u w a

attribute [local instance] moduleOfAlgebra isScalarTower_moduleOfAlgebra

variable (R : Type w) [CommRing R] [IsArtinianRing R] (E : Type w)
  [AddCommGroup E] [Module R E] [Module.Finite R E] [Module.Injective R E]
  {A : Type a} [Ring A] [Algebra R A] [Module.Finite R A]

/-- If the right dual of `M` has projective dimension at most one, there is a left
`A`-linear equivalence between its inverse Auslander–Reiten translate and `Ext¹_A(D A, M)`,
with the action by pullback along dualized left multiplications. The dual uses finite injective
coefficients `E` with `Hom_R(R/𝔪, E)` of length one for each maximal ideal `𝔪`. -/
theorem nonempty_linearEquiv_arInverseTranslate_ext (M : ModuleCat.{max a u w} A)
    [Module.Finite A M] [HasProjectiveDimensionLE (matlisDualObj R E M) 1]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[A]
      ExtWithSourceAction (matlisDualRightRegularEnd.{u, w, w, a} R E (A := A)) M 1) := by
  let N := of Aᵐᵒᵖ (MatlisDual R E M)
  let eN : matlisDualObj R E M ≅ N := (matlisDualObjEquiv R E M).toModuleIso
  have hN : HasProjectiveDimensionLE N 1 := hasProjectiveDimensionLT_of_iso eN 2
  have : Module.Finite R M := Module.Finite.trans A M
  have : Module.Finite Aᵐᵒᵖ (MatlisDual R E M) := Module.Finite.of_restrictScalars_finite R _ _
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
  have : Module.FinitePresentation Aᵐᵒᵖ N := Module.finitePresentation_of_finite Aᵐᵒᵖ _
  obtain ⟨P, hP⟩ := FiniteProjectivePresentation.exists_isMinimal (M := N)
  have hp := P.p_injective_of_hasProjectiveDimensionLE_one hP hN
  obtain ⟨eP⟩ := nonempty_iso_arInverseTranslate.{w, a, u} R E M P hP
  let B : ModuleCat.{max a u w} Aᵐᵒᵖ := of Aᵐᵒᵖ (ULift.{max u w} A)
  have hB : @IsFiniteLength R _ B _ (moduleOfAlgebra R B) := by
    have hscalar : moduleOfAlgebra R B = (inferInstance : Module R (ULift.{max u w} A)) :=
      Module.ext' _ _ fun c x ↦ ULift.ext
        ((Algebra.commutes c x.down).symm.trans (Algebra.smul_def c x.down).symm)
    rw [hscalar]
    exact (ULift.moduleEquiv (R := R) (M := A)).symm.isFiniteLength (isFiniteLength_of_finite R A)
  let eDD : M ≅ matlisDualOpObj R E N :=
    matlisDualEvalIso hE M (isFiniteLength_of_finite_trans R A M) ≪≫
      (matlisDualOp R E).mapIso eN.symm.op
  let e := ExtWithSourceAction.linearEquivOfIso
    (matlisDualRightRegularEnd.{u, w, w, a} R E) eDD.symm 1
  exact ⟨eP.toLinearEquiv.trans
    ((P.rightTransposeLinearEquivExtDual.{u, w, w, a} R E hE hB hp).trans e)⟩

/-- If the right dual of `M` has projective dimension at most one, the left `A`-linear equivalence
`τ⁻ M ≃ Ext¹_A(D A, M)` of `ModuleCat.nonempty_linearEquiv_arInverseTranslate_ext` gives one that is
linear over the base ring `R`, for the `R`-linear structure of `ModuleCat A` on `Ext`. -/
theorem nonempty_baseLinearEquiv_arInverseTranslate_ext (M : ModuleCat.{max a u w} A)
    [Module.Finite A M] [HasProjectiveDimensionLE (matlisDualObj R E M) 1]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[R]
      Ext (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))) M 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_arInverseTranslate_ext.{u, w, a} R E M hE
  let ρ := matlisDualRightRegularEnd.{u, w, w, a} R E (A := A)
  refine ⟨{ e.toAddEquiv.trans (ExtWithSourceAction.toExt ρ) with
    map_smul' := fun r x ↦ ?_ }⟩
  -- Unfold the structure-built equivalence to its underlying map. The action of `r` is that of
  -- `algebraMap R A r`, which acts on `Ext` through the dual of left multiplication on the right
  -- regular module, that is through multiplication by `r`.
  change ExtWithSourceAction.toExt ρ (e (r • x)) = r • ExtWithSourceAction.toExt ρ (e x)
  rw [← algebraMap_smul A r x, e.map_smul, ExtWithSourceAction.toExt_smul,
    matlisDualRightRegularEnd_algebraMap, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]

/-- **The inverse Auslander–Reiten translate over a hereditary Artin algebra.** If every left
`A`-module has projective dimension at most one, then for every finitely generated left module `M`
there is a left `A`-linear equivalence `τ⁻ M ≃ Ext¹_A(D A, M)`, with the action by pullback along
dualized left multiplications. -/
theorem nonempty_linearEquiv_arInverseTranslate_ext_of_hereditary
    [∀ N : ModuleCat.{max a u w} A, HasProjectiveDimensionLE N 1]
    (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[A]
      ExtWithSourceAction (matlisDualRightRegularEnd.{u, w, w, a} R E (A := A)) M 1) := by
  have hA : globalDimension.{max a u w} Aᵐᵒᵖ ≤ 1 := by
    rw [globalDimension_mulOpposite_of_moduleFinite.{max a u w, a, w} R A]
    exact (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ 1).2 inferInstance
  have := (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE _ 1).1 hA (matlisDualObj R E M)
  exact nonempty_linearEquiv_arInverseTranslate_ext R E M hE

end ModuleCat
