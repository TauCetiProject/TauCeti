/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Band

/-!
# The positive band of lifts through an abelian exact sequence

For a monic exact sequence `0 → S.X₁ → S.X₂ → S.X₃` of abelian sheaves, the automorphism group of
any lift to `S.X₂` of an `S.X₃`-torsor is the group of compatible global sections of `S.X₁`, acting
by positive translation. This is the case of `Torsor.LiftingFiber.kernelTranslationEquiv` in which
`ShortComplex.Exact.abelianSheafToGrpSheaf_range_eq_ker` supplies the kernel calculation.

## References

J. S. Milne, *Étale Cohomology*, IV §2, p. 9, for the lifting gerbe with its kernel band.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor.LiftingFiber

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  [HasSheafify J AddCommGrpCat.{w}]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
  [Mono S.f] (hS : S.Exact)
  {P : Torsor ((abelianSheafToGrpSheaf J).obj S.X₃)}
  (L : LiftingFiber ((abelianSheafToGrpSheaf J).map S.g) P)

/-- The automorphisms of a lift through a monic exact sequence of abelian sheaves are the
compatible global sections of its kernel, written multiplicatively, acting positively. -/
def abelianBandEquiv :
    (((abelianSheafToGrpSheaf J).obj S.X₁).obj ⋙ forget GrpCat).sections ≃* Aut L :=
  kernelTranslationEquiv (injective_abelianSheafToGrpSheaf_map_hom_app S.f)
    hS.abelianSheafToGrpSheaf_range_eq_ker L

/-- The abelian band is the kernel band of the underlying sheaves of groups. -/
lemma abelianBandEquiv_def :
    abelianBandEquiv hS L = kernelTranslationEquiv
      (injective_abelianSheafToGrpSheaf_map_hom_app S.f) hS.abelianSheafToGrpSheaf_range_eq_ker L :=
  (rfl)

/-- The arrow underlying the automorphism attached to `a` is positive translation by `a`. -/
@[simp]
lemma abelianBandEquiv_asIso_hom
    (a : (((abelianSheafToGrpSheaf J).obj S.X₁).obj ⋙ forget GrpCat).sections) :
    (abelianBandEquiv hS L a).asIso.hom =
      kernelTranslationHom (fun U ↦ (hS.abelianSheafToGrpSheaf_range_eq_ker U).le) L a := by
  rw [abelianBandEquiv_def, kernelTranslationEquiv_apply, kernelTranslation_asIso_hom]

/-- The abelian band sends `a` to translation by its positive image under the kernel inclusion. -/
lemma abelianBandEquiv_hom_app
    (a : (((abelianSheafToGrpSheaf J).obj S.X₁).obj ⋙ forget GrpCat).sections)
    (U : Cᵒᵖ) (p : L.left.sheaf.obj.obj U) :
    (abelianBandEquiv hS L a).asIso.hom.left.hom.hom.app U p =
      ((abelianSheafToGrpSheaf J).map S.f).hom.app U (a.val U) • p := by
  rw [abelianBandEquiv_asIso_hom, kernelTranslationHom_hom_app]

/-- The kernel section attached to an automorphism of a lift maps to its displacement at any
local section. -/
lemma app_abelianBandEquiv_symm_apply_val (f : Aut L) (U : Cᵒᵖ) (p : L.left.sheaf.obj.obj U) :
    ((abelianSheafToGrpSheaf J).map S.f).hom.app U (((abelianBandEquiv hS L).symm f).val U) =
      L.left.displacement f.asIso.hom.left U p := by
  rw [abelianBandEquiv_def]
  exact app_kernelTranslationEquiv_symm_apply_val _ _ L f U p

/-- Conjugating by an isomorphism of lifts transports the abelian band. -/
@[simp]
lemma conjAut_abelianBandEquiv {M : LiftingFiber ((abelianSheafToGrpSheaf J).map S.g) P}
    (e : L ≅ M) (a : (((abelianSheafToGrpSheaf J).obj S.X₁).obj ⋙ forget GrpCat).sections) :
    e.conjAut (abelianBandEquiv hS L a) = abelianBandEquiv hS M a := by
  simp only [abelianBandEquiv_def, kernelTranslationEquiv_apply, conjAut_kernelTranslation]

end CategoryTheory.Sheaf.Torsor.LiftingFiber
