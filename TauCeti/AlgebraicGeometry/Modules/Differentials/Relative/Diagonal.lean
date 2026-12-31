/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Conormal

/-!
# The conormal sheaf of a diagonal

For a quasi-compact diagonal, take the second projection as structure map.
The conormal class of the first pullback of a function minus the second maps to its
relative differential. Exchanging the projections negates the comparison.
For a change of source and base respecting both projections of the fibre products,
the induced map on the conormal sheaf corresponds to pullback of differentials.
In particular, exchange acts by negation.

Compare the Stacks Project, [Tag 08S2](https://stacks.math.columbia.edu/tag/08S2),
for the scheme statement. We use the section and base change argument of the first proof of
[Tag 00RW](https://stacks.math.columbia.edu/tag/00RW) with the projections exchanged.
Taking the second projection as structure map makes `1 ⊗ a` constant, so our inverse sends
`da` to the class of `a ⊗ 1 − 1 ⊗ a`, the negative of the Stacks convention.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {X Y P : Scheme.{u}} {p : X ⟶ Y} {g f : P ⟶ X} {δ : X ⟶ P}
  [QuasiCompact δ] (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X)

/-- The conormal of a quasi-compact diagonal is the sheaf of relative differentials.
The second projection is the structure morphism. -/
def diagonalConormalIso (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X) (hg : δ ≫ g = 𝟙 X) :
    (pullback δ).obj δ.ker.sheaf ≅ p.relativeDifferentials :=
  have := δ.isIso_conormalMap_of_comp_eq_id hf
  asIso (δ.conormalMap f le_rfl) ≪≫ (pullback δ).mapIso H.relativeDifferentialsBaseChangeIso.symm ≪≫
    (pullbackCompIsoId hg).app _

/-- Transporting the diagonal comparison back to the second projection gives the conormal
map of the diagonal as a section of that projection. -/
@[reassoc]
lemma diagonalConormalIso_hom_comp :
    (H.diagonalConormalIso hf hg).hom ≫ (pullbackCompIsoId hg).inv.app p.relativeDifferentials ≫
      (pullback δ).map H.toCommSq.relativeDifferentialsPullbackHom = δ.conormalMap f le_rfl := by
  have := δ.isIso_conormalMap_of_comp_eq_id hf
  simp only [diagonalConormalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom, Iso.app_hom, Category.assoc]
  rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp, ← H.relativeDifferentialsBaseChangeIso_hom]
  rw [Iso.inv_hom_id, Functor.map_id, Category.comp_id]

/-- The conormal class of the first pullback minus the second maps to the differential. -/
@[simp]
lemma diagonalConormalIso_hom_app_sub {U : X.Opens} {V : P.Opens}
    (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : V ≤ f ⁻¹ᵁ U) (hδ : U ≤ δ ⁻¹ᵁ V) (a : Γ(X, U)) :
    (H.diagonalConormalIso hf hg).hom.app U (δ.pullbackSectionsLE δ.ker.sheaf V U hδ
      (δ.ker.sectionMk _ (δ.sub_mem_ker_sections_of_comp_eq (hg.trans hf.symm) h₁ h₂ a))) =
      p.universalDerivation.d a := by
  have hu := (preimage_preimage_of_comp_eq_id g hg U).ge
  have := δ.isIso_conormalMap_of_comp_eq_id hf
  simp only [diagonalConormalIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.conormalMap_app_pullbackSectionsLE, Scheme.IdealSheafData.sheafι_app_sectionMk,
    map_sub, f.universalDerivation.d_hom_appLE, sub_zero]
  refine (congrArg (((pullbackCompIsoId hg).app p.relativeDifferentials).hom.app U)
    (δ.pullbackSectionsLE_naturality f.relativeDifferentials V U hδ
      H.relativeDifferentialsBaseChangeIso.inv _)).trans ?_
  rw [H.relativeDifferentialsBaseChangeIso_inv_app_d_appLE,
    g.pullbackSectionsLE_apply p.relativeDifferentials U V h₁ (p.universalDerivation.d a)]
  refine (congrArg (((pullbackCompIsoId hg).app p.relativeDifferentials).hom.app U)
    (δ.pullbackSectionsLE_map _ _ _ hu (homOfLE h₁) hδ _)).trans ?_
  exact pullbackCompIsoId_hom_app_pullbackSectionsLE hg _ U _

/-- A differential corresponds to the first pullback minus the second. -/
lemma diagonalConormalIso_inv_app_d {U : X.Opens} {V : P.Opens}
    (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : V ≤ f ⁻¹ᵁ U) (hδ : U ≤ δ ⁻¹ᵁ V) (a : Γ(X, U)) :
    (H.diagonalConormalIso hf hg).inv.app U (p.universalDerivation.d a) =
      δ.pullbackSectionsLE δ.ker.sheaf V U hδ (δ.ker.sectionMk _
        (δ.sub_mem_ker_sections_of_comp_eq (hg.trans hf.symm) h₁ h₂ a)) := by
  refine (congrArg ((H.diagonalConormalIso hf hg).inv.app U)
    (H.diagonalConormalIso_hom_app_sub hf hg h₁ h₂ hδ a).symm).trans ?_
  exact Iso.modules_hom_inv_id_app_apply _ _ _

/-- On the intersection of the preimages of an open, the two projections
give a canonical representative for the class of a differential. -/
@[simp]
lemma diagonalConormalIso_inv_app_d_inf (U : X.Opens) (a : Γ(X, U)) :
    (H.diagonalConormalIso hf hg).inv.app U (p.universalDerivation.d a) =
      δ.pullbackSectionsLE δ.ker.sheaf (g ⁻¹ᵁ U ⊓ f ⁻¹ᵁ U) U (by
        rw [Scheme.Hom.preimage_inf, preimage_preimage_of_comp_eq_id g hg,
          preimage_preimage_of_comp_eq_id f hf, inf_idem])
        (δ.ker.sectionMk _ (δ.sub_mem_ker_sections_of_comp_eq
          (hg.trans hf.symm) inf_le_left inf_le_right a)) :=
  H.diagonalConormalIso_inv_app_d hf hg _ _ _ a

/-- Interchanging the two projection maps reverses the sign of the conormal comparison. -/
lemma diagonalConormalIso_hom_flip :
    (H.flip.diagonalConormalIso hg hf).hom = -(H.diagonalConormalIso hf hg).hom := by
  rw [← Preadditive.neg_iso_hom, ← Iso.inv_eq_inv, Preadditive.neg_iso_inv]
  apply p.relativeDifferentials_hom_ext
  intro U a
  let V := g ⁻¹ᵁ U.unop ⊓ f ⁻¹ᵁ U.unop
  have hδ : U.unop ≤ δ ⁻¹ᵁ V := by
    unfold V
    rw [Scheme.Hom.preimage_inf, preimage_preimage_of_comp_eq_id g hg,
      preimage_preimage_of_comp_eq_id f hf, inf_idem]
  have h₁ : V ≤ g ⁻¹ᵁ U.unop := inf_le_left
  have h₂ : V ≤ f ⁻¹ᵁ U.unop := inf_le_right
  -- Both differences live on V. Negation of a module map acts pointwise on sections.
  refine (H.flip.diagonalConormalIso_inv_app_d hg hf h₂ h₁ hδ a).trans
    (Eq.trans ?_ (congrArg Neg.neg (H.diagonalConormalIso_inv_app_d_inf hf hg U.unop a)).symm)
  refine Eq.trans (congrArg (δ.pullbackSectionsLE δ.ker.sheaf V U.unop hδ) ?_)
    (map_neg (δ.pullbackSectionsLE δ.ker.sheaf V U.unop hδ) _)
  apply δ.ker.sheafι_app_injective
  rw [map_neg, Scheme.IdealSheafData.sheafι_app_sectionMk,
    Scheme.IdealSheafData.sheafι_app_sectionMk]
  exact (neg_sub ..).symm

/-- For a quasi-compact diagonal, the pullback of its first kernel ideal power is the
relative cotangent sheaf. -/
def diagonalPullbackKerPowOneIso (H : IsPullback g f p p) (hf : δ ≫ f = 𝟙 X)
    (hg : δ ≫ g = 𝟙 X) : δ.pullbackKerPow 1 ≅ p.relativeDifferentials :=
  (pullback δ).mapIso (eqToIso (congrArg Scheme.IdealSheafData.sheaf (pow_one δ.ker))) ≪≫
    H.diagonalConormalIso hf hg

/-- The comparison transports along the equality of the first power with the ideal. -/
@[reassoc]
lemma diagonalPullbackKerPowOneIso_hom :
    (H.diagonalPullbackKerPowOneIso hf hg).hom =
      (pullback δ).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf (pow_one δ.ker))) ≫
        (H.diagonalConormalIso hf hg).hom := by
  rw [diagonalPullbackKerPowOneIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]

/-- The inverse comparison transports the diagonal class into the first ideal power. -/
@[reassoc]
lemma diagonalPullbackKerPowOneIso_inv :
    (H.diagonalPullbackKerPowOneIso hf hg).inv =
      (H.diagonalConormalIso hf hg).inv ≫
        (pullback δ).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf (pow_one δ.ker).symm)) := by
  rw [diagonalPullbackKerPowOneIso, Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv]

/-- The comparison sends a class represented by the difference to the differential. -/
@[simp]
lemma diagonalPullbackKerPowOneIso_hom_app_sub {U : X.Opens} {V : P.Opens}
    (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : V ≤ f ⁻¹ᵁ U) (hδ : U ≤ δ ⁻¹ᵁ V) (a : Γ(X, U)) :
    (H.diagonalPullbackKerPowOneIso hf hg).hom.app U
      (δ.pullbackSectionsLE _ V U hδ ((δ.ker ^ 1).sectionMk
        (g.appLE U V h₁ a - f.appLE U V h₂ a) (by
          rw [pow_one]
          exact δ.sub_mem_ker_sections_of_comp_eq (hg.trans hf.symm) h₁ h₂ a))) =
      p.universalDerivation.d a := by
  rw [diagonalPullbackKerPowOneIso_hom, eqToHom_map, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Hom.eqToHom_app_pullbackSectionsLE_sectionMk δ
      (pow_one δ.ker)]
  exact H.diagonalConormalIso_hom_app_sub hf hg h₁ h₂ hδ a

/-- The inverse comparison represents the differential by a difference of pullbacks. -/
lemma diagonalPullbackKerPowOneIso_inv_app_d {U : X.Opens} {V : P.Opens}
    (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : V ≤ f ⁻¹ᵁ U) (hδ : U ≤ δ ⁻¹ᵁ V) (a : Γ(X, U)) :
    (H.diagonalPullbackKerPowOneIso hf hg).inv.app U (p.universalDerivation.d a) =
      δ.pullbackSectionsLE _ V U hδ ((δ.ker ^ 1).sectionMk
        (g.appLE U V h₁ a - f.appLE U V h₂ a) (by
          rw [pow_one]
          exact δ.sub_mem_ker_sections_of_comp_eq (hg.trans hf.symm) h₁ h₂ a)) := by
  refine (congrArg ((H.diagonalPullbackKerPowOneIso hf hg).inv.app U)
    (H.diagonalPullbackKerPowOneIso_hom_app_sub hf hg h₁ h₂ hδ a).symm).trans ?_
  exact Iso.modules_hom_inv_id_app_apply _ _ _

/-- A representative for the inverse comparison on the intersection of the two preimages. -/
@[simp]
lemma diagonalPullbackKerPowOneIso_inv_app_d_inf (U : X.Opens) (a : Γ(X, U)) :
    (H.diagonalPullbackKerPowOneIso hf hg).inv.app U (p.universalDerivation.d a) =
      δ.pullbackSectionsLE _ (g ⁻¹ᵁ U ⊓ f ⁻¹ᵁ U) U (by
        rw [Scheme.Hom.preimage_inf, preimage_preimage_of_comp_eq_id g hg,
          preimage_preimage_of_comp_eq_id f hf, inf_idem])
        ((δ.ker ^ 1).sectionMk (g.appLE U _ inf_le_left a - f.appLE U _ inf_le_right a) (by
          rw [pow_one]
          exact δ.sub_mem_ker_sections_of_comp_eq (hg.trans hf.symm) inf_le_left inf_le_right a)) :=
  H.diagonalPullbackKerPowOneIso_inv_app_d hf hg inf_le_left inf_le_right _ a

/-- The first conormal comparison for quasi-compact diagonals commutes with changes of
the source and base respecting both projections.
The projection squares and section equations imply `wδ` by `H.hom_ext`. We accept it
explicitly to identify the map for the given square. -/
@[reassoc]
lemma diagonalPullbackKerPowOneIso_naturality
    {X' Y' P' : Scheme.{u}} {p' : X' ⟶ Y'} {g' f' : P' ⟶ X'} {δ' : X' ⟶ P'}
    [QuasiCompact δ'] (H' : IsPullback g' f' p' p')
    (hf' : δ' ≫ f' = 𝟙 X') (hg' : δ' ≫ g' = 𝟙 X')
    {a : X' ⟶ X} {h : Y' ⟶ Y} {b : P' ⟶ P}
    (u : CommSq a p' p h) (wf : CommSq b f' f a) (wg : CommSq g' b a g)
    (wδ : CommSq a δ' δ b) :
    (pullback a).map (H.diagonalPullbackKerPowOneIso hf hg).hom ≫
        u.relativeDifferentialsPullbackHom =
      CommSq.pullbackKerPowMap wδ 1 ≫ (H'.diagonalPullbackKerPowOneIso hf' hg').hom := by
  rw [← cancel_epi ((pullback a).map (H.diagonalPullbackKerPowOneIso hf hg).inv),
    Iso.inv_hom_id_map_assoc]
  apply Scheme.Hom.pullback_relativeDifferentials_hom_ext
  intro U x
  let V := g ⁻¹ᵁ U ⊓ f ⁻¹ᵁ U
  have h₁ : V ≤ g ⁻¹ᵁ U := inf_le_left
  have h₂ : V ≤ f ⁻¹ᵁ U := inf_le_right
  have hδ : U ≤ δ ⁻¹ᵁ V := by
    unfold V
    rw [Scheme.Hom.preimage_inf, preimage_preimage_of_comp_eq_id g hg,
      preimage_preimage_of_comp_eq_id f hf, inf_idem]
  have ha := wδ.flip.preimage_le_preimage_of_le hδ
  have hg₁ := wg.preimage_le_preimage_of_le h₁
  have hf₂ := wf.flip.preimage_le_preimage_of_le h₂
  have he : b.appLE V _ le_rfl (g.appLE U V h₁ x - f.appLE U V h₂ x) =
      g'.appLE _ _ hg₁ (a.app U x) - f'.appLE _ _ hf₂ (a.app U x) := by
    rw [map_sub, ← Scheme.Hom.appLE_eq_app]
    exact congrArg₂ (· - ·)
      (ConcreteCategory.congr_hom (wg.flip.appLE_comp_appLE_eq U V _ _ le_rfl h₁ hg₁ le_rfl) x)
      (ConcreteCategory.congr_hom (wf.appLE_comp_appLE_eq U V _ _ le_rfl h₂ hf₂ le_rfl) x)
  rw [u.relativeDifferentialsPullbackHom_app_pullbackSections_d, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hi := H.diagonalPullbackKerPowOneIso_inv_app_d hf hg h₁ h₂ hδ x
  rw [a.pullbackSections_naturality p.relativeDifferentials U
    (H.diagonalPullbackKerPowOneIso hf hg).inv (p.universalDerivation.d x), hi]
  rw [← a.pullbackSectionsLE_self (δ.pullbackKerPow 1) U,
    CommSq.pullbackKerPowMap_app_pullbackSectionsLE wδ 1 hδ le_rfl le_rfl ha]
  simp only [he]
  exact (H'.diagonalPullbackKerPowOneIso_hom_app_sub hf' hg' hg₁ hf₂ ha _).symm

include H hf in
/-- Exchange of the factors induces the negative of the identity-square map
on the conormal sheaf of a quasi-compact diagonal. If the exchange fixes `δ`, then
`δ ≫ f = δ ≫ g`. -/
lemma pullbackKerPowMap_one_exchange {b : P ⟶ P} (wf : b ≫ f = g) (wg : b ≫ g = f)
    (wδ : CommSq (𝟙 X) δ δ b) :
    CommSq.pullbackKerPowMap wδ 1 =
      -CommSq.pullbackKerPowMap (IsPullback.id_horiz δ).toCommSq 1 := by
  have hg : δ ≫ g = 𝟙 X := by
    rw [← wf, ← Category.assoc, ← wδ.w, Category.id_comp, hf]
  have u := (IsPullback.id_horiz p).toCommSq
  have e₁ := H.diagonalPullbackKerPowOneIso_naturality hf hg H hf hg u ⟨by simp⟩
    ⟨by simp⟩ (IsPullback.id_horiz δ).toCommSq
  have e₂ := H.diagonalPullbackKerPowOneIso_naturality hf hg H.flip hg hf u
    ⟨by simp [wf]⟩ ⟨by simp [wg]⟩ wδ
  rw [H.flip.diagonalPullbackKerPowOneIso_hom hg hf, H.diagonalConormalIso_hom_flip hf hg,
    Preadditive.comp_neg, ← H.diagonalPullbackKerPowOneIso_hom hf hg, Preadditive.comp_neg] at e₂
  rw [← cancel_mono (H.diagonalPullbackKerPowOneIso hf hg).hom, Preadditive.neg_comp, ← e₁, e₂,
    neg_neg]

end CategoryTheory.IsPullback
