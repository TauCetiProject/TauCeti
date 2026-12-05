/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Morphisms out of a line bundle and their lifts

For a line bundle `L` on a scheme `X`, tensoring with the dual `L^∨` is an autoequivalence of
`X.Modules`, so a morphism `L ⟶ M` is the same as a morphism `𝒪_X ⟶ M ⊗ L^∨`, that is a global
section of the twist `M ⊗ L^∨` (`InvertibleSheaf.homEquivUnitHom`).

Combined with the long exact cohomology sequence this gives the lifting criterion for maps out of
a line bundle: in a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0`, every morphism `L ⟶ M₃` lifts
to `M₂` as soon as `H¹(X, M₁ ⊗ L^∨) = 0`
(`Scheme.Modules.surjective_comp_of_subsingleton_cohomology_tensor_dual`). Applied to the
identity of the quotient of an extension of line bundles, it splits the extension.

## References

* Adapted from
  [QPainleve's line bundle lifting](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Cohomology/LineBundleLifting.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

namespace InvertibleSheaf

variable {X : Scheme.{u}}

/-- Tensoring with the dual of a line bundle `L` identifies morphisms `L ⟶ M` with morphisms
`𝒪_X ⟶ M ⊗ L^∨`, that is with global sections of the twist `M ⊗ L^∨`. -/
noncomputable def homEquivUnitHom (L : InvertibleSheaf X) (M : X.Modules) :
    (L.obj ⟶ M) ≃ (𝟙_ X.Modules ⟶ M ⊗ L.dual.obj) :=
  have : (tensorRight L.dual.obj).IsEquivalence := by
    rw [← tensorRightDualEquivalence_functor]
    infer_instance
  ((Functor.FullyFaithful.ofFullyFaithful (tensorRight L.dual.obj)).homEquiv).trans
    (L.evaluationDualIso.homCongr (Iso.refl _))

/-- The morphism `𝒪_X ⟶ M ⊗ L^∨` attached to `f : L ⟶ M` is `f ⊗ L^∨` precomposed with the
inverse of evaluation `L ⊗ L^∨ ≅ 𝒪_X`. -/
@[simp]
lemma homEquivUnitHom_apply (L : InvertibleSheaf X) {M : X.Modules} (f : L.obj ⟶ M) :
    L.homEquivUnitHom M f = L.evaluationDualIso.inv ≫ f ▷ L.dual.obj := by
  simp only [homEquivUnitHom, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom,
    Category.comp_id]
  exact congrArg (L.evaluationDualIso.inv ≫ ·) (Functor.FullyFaithful.homEquiv_apply _ f)

/-- `homEquivUnitHom` is natural in the target. -/
lemma homEquivUnitHom_comp (L : InvertibleSheaf X) {M N : X.Modules} (f : L.obj ⟶ M)
    (g : M ⟶ N) :
    L.homEquivUnitHom N (f ≫ g) = L.homEquivUnitHom M f ≫ g ▷ L.dual.obj := by
  simp [comp_whiskerRight]

end InvertibleSheaf

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- **Lifting maps out of a line bundle.** In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
`𝒪_X`-modules, every morphism `L ⟶ M₃` from a line bundle `L` lifts through `M₂ ⟶ M₃` when the
first cohomology of the twist `M₁ ⊗ L^∨` vanishes. -/
theorem surjective_comp_of_subsingleton_cohomology_tensor_dual {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (L : InvertibleSheaf X)
    (h : Subsingleton (Cohomology (S.X₁ ⊗ L.dual.obj) 1)) :
    Function.Surjective (fun f : L.obj ⟶ S.X₂ ↦ f ≫ S.g) := by
  let F := tensorRight L.dual.obj
  have : F.IsEquivalence := by
    dsimp only [F]
    rw [← InvertibleSheaf.tensorRightDualEquivalence_functor]
    infer_instance
  have hS' : (S.map F).ShortExact := hS.map_of_exact F
  intro g
  obtain ⟨v, hv⟩ := sections_surjective hS' h ((F.obj S.X₃).unitHomEquivTop
    (L.homEquivUnitHom S.X₃ g))
  let t : 𝟙_ X.Modules ⟶ S.X₂ ⊗ L.dual.obj := (F.obj S.X₂).unitHomEquivTop.symm v
  have ht : t ≫ S.g ▷ L.dual.obj = L.homEquivUnitHom S.X₃ g :=
    (F.obj S.X₃).unitHomEquivTop.injective ((unitHomEquivTop_comp _ t (F.map S.g)).trans
      ((congrArg ((S.g ▷ L.dual.obj).app ⊤) ((F.obj S.X₂).unitHomEquivTop.apply_symm_apply v)).trans
        hv))
  refine ⟨(L.homEquivUnitHom S.X₂).symm t, (L.homEquivUnitHom S.X₃).injective ?_⟩
  exact (InvertibleSheaf.homEquivUnitHom_comp L _ S.g).trans
    ((congrArg (· ≫ S.g ▷ L.dual.obj) ((L.homEquivUnitHom S.X₂).apply_symm_apply t)).trans ht)

end Scheme.Modules

end TauCeti.AlgebraicGeometry
