/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Commuter.Basic
-- Read the existential witnesses privately; callers need no chosen companion data.
import all TauCeti.CategoryTheory.DoubleCategory.Commuter.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Pasting
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat

/-!
# Closure of commuters and cells between companions

The closure proofs use the landed companion sliding pasting laws. Cocommuter results
are transported through the loose opposite.

The companion-cell bijection pastes the source unit and target counit. Its tight
and loose pasting laws undo the adjacent bends with the canonical restriction
and extension hom equivalences; the resulting cells have matching frames and
can be pasted directly, with the displayed unitors in the loose case.

## References

E. Patterson, Transposing cartesian and other structure in double categories,
Journal of Pure and Applied Algebra 230 (2026), no. 4, 108233, arXiv:2404.08835v3,
Lemmas A.8–A.12 and Lemma 2.11. Item numbers refer to arXiv version 3.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Commuters are closed under loose composition. -/
theorem IsCommuter.hcomp {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {α : Cell m n f g} {β : Cell m' n' g h}
    (hα : IsCommuter α) (hβ : IsCommuter β) : IsCommuter (hcomp α β) := by
  obtain ⟨F, G, hF⟩ := hα
  have hα : IsCommuter α := ⟨F, G, hF⟩
  obtain ⟨G0, H, hG⟩ := hβ
  have hβ : IsCommuter β := ⟨G0, H, hG⟩
  have : IsIsoCell (slideCompanionEquiv F G α) := (isCommuter_iff F G α).mp hα
  have : IsIsoCell (slideCompanionEquiv G H β) := (isCommuter_iff G H β).mp hβ
  have : IsIso (C := LooseHom a b') (slideCompanionEquiv F G α) :=
    (Globular.isIsoCell_iff_isIso _).mp ((isCommuter_iff F G α).mp hα)
  have : IsIso (C := LooseHom b c') (slideCompanionEquiv G H β) :=
    (Globular.isIsoCell_iff_isIso _).mp ((isCommuter_iff G H β).mp hβ)
  refine (isCommuter_iff F H _).mpr ?_
  rw [slideCompanionEquiv_hcomp F G H]
  refine (Globular.isIsoCell_iff_isIso _).mpr ?_
  dsimp only [Bicategory.leftAdjointSquare.vcomp]
  simp only [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    LooseBicat.associator_hom, LooseBicat.associator_inv]
  infer_instance

/-- Commuters are closed under tight composition, with the composite companions. -/
theorem IsCommuter.vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {α : Cell m n f g} {β : Cell n p f' g'}
    (hα : IsCommuter α) (hβ : IsCommuter β) : IsCommuter (vcomp α β rfl rfl) := by
  obtain ⟨F, G, hF⟩ := hα
  have hα : IsCommuter α := ⟨F, G, hF⟩
  obtain ⟨F', G', hG⟩ := hβ
  have hβ : IsCommuter β := ⟨F', G', hG⟩
  have : IsIsoCell (slideCompanionEquiv F G α) := (isCommuter_iff F G α).mp hα
  have : IsIsoCell (slideCompanionEquiv F' G' β) := (isCommuter_iff F' G' β).mp hβ
  have : IsIso (C := LooseHom a d) (slideCompanionEquiv F G α) :=
    (Globular.isIsoCell_iff_isIso _).mp ((isCommuter_iff F G α).mp hα)
  have : IsIso (C := LooseHom c e') (slideCompanionEquiv F' G' β) :=
    (Globular.isIsoCell_iff_isIso _).mp ((isCommuter_iff F' G' β).mp hβ)
  have : IsIso (C := LooseHom a e')
      (Globular.whiskerRight (slideCompanionEquiv F G α) G'.loose) := inferInstance
  have : IsIso (C := LooseHom a e')
      (Globular.whiskerLeft F.loose (slideCompanionEquiv F' G' β)) := inferInstance
  have : IsIso (C := LooseHom a e') (associatorInv m G.loose G'.loose) :=
    (Globular.isIsoCell_iff_isIso _).mp inferInstance
  have : IsIso (C := LooseHom a e') (associator F.loose n G'.loose) :=
    (Globular.isIsoCell_iff_isIso _).mp inferInstance
  have : IsIso (C := LooseHom a e') (associatorInv F.loose F'.loose p) :=
    (Globular.isIsoCell_iff_isIso _).mp inferInstance
  refine (isCommuter_iff (F.comp F') (G.comp G') _).mpr ?_
  rw [slideCompanionEquiv_vcomp_comp F F' G G']
  refine (Globular.isIsoCell_iff_isIso _).mpr ?_
  dsimp only [Bicategory.leftAdjointSquare.hcomp]
  simp only [LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    LooseBicat.associator_hom, LooseBicat.associator_inv]
  change IsIso (C := LooseHom a e')
    (associatorInv m G.loose G'.loose ≫
      Globular.whiskerRight (slideCompanionEquiv F G α) G'.loose ≫
      associator F.loose n G'.loose ≫
      Globular.whiskerLeft F.loose (slideCompanionEquiv F' G' β) ≫
      associatorInv F.loose F'.loose p)
  infer_instance

/-- Invertible globular changes of the source and target preserve and reflect commuters. -/
theorem isCommuter_vcomp_globular_iff {a b c d : D}
    {m' m : Loose a b} {n n' : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (γ : Globular m' m)
    (α : Cell m n f g) (δ : Globular n n') [IsIsoCell γ] [IsIsoCell δ] :
    IsCommuter (vcomp γ (vcomp α δ (Category.comp_id f) (Category.comp_id g))
      (Category.id_comp f) (Category.id_comp g)) ↔ IsCommuter α := by
  have hiff (F : Companion f) (G : Companion g) :
    IsCommuter (vcomp γ (vcomp α δ (Category.comp_id f) (Category.comp_id g))
      (Category.id_comp f) (Category.id_comp g)) ↔ IsCommuter α  := by
    rw [isCommuter_iff F G, isCommuter_iff F G,
      slideCompanionEquiv_vcomp_left, slideCompanionEquiv_vcomp_right]
    rw [Globular.isIsoCell_iff_isIso, Globular.isIsoCell_iff_isIso]
    have : IsIso (C := LooseHom a d) (Globular.whiskerRight γ G.loose) := inferInstance
    have : IsIso (C := LooseHom a d) (Globular.whiskerLeft F.loose δ) := inferInstance
    change IsIso (C := LooseHom a d)
      (Globular.whiskerRight γ G.loose ≫
        (slideCompanionEquiv F G α ≫ Globular.whiskerLeft F.loose δ)) ↔
      IsIso (C := LooseHom a d) (slideCompanionEquiv F G α)
    rw [isIso_comp_left_iff, isIso_comp_right_iff]
  constructor
  · rintro ⟨F, G, h⟩
    exact (hiff F G).mp ⟨F, G, h⟩
  · rintro ⟨F, G, h⟩
    exact (hiff F G).mpr ⟨F, G, h⟩

/-- Sliding an identity cell along identity companions is the canonical unitor comparison. -/
theorem slideCompanionEquiv_identity {a b : D} (m : Loose a b) :
    slideCompanionEquiv (Companion.id a) (Companion.id b) (cellId m) =
      Globular.comp (rightUnitor m) (leftUnitorInv m) := by
  rw [slideCompanionEquiv_id_globular]
  rw [← Globular.id_def, Globular.id_comp]

section Flat

open scoped IsFlat

/-- In a flat equipment, a commuter is characterized by the reverse sliding inequality. -/
theorem isCommuter_iff_reverse_le [IsFlat D] {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (F : Companion f) (G : Companion g) (α : Cell m n f g) :
    IsCommuter α ↔ @LE.le (LooseHom a d) _ (F.loose ⊙ n) (m ⊙ G.loose) := by
  rw [isCommuter_iff F G, Globular.isIsoCell_iff_isIso]
  exact IsFlat.isIso_iff_le (slideCompanionEquiv F G α)

end Flat

/-- Reshape a cell between companions to a cell between loose identities. -/
@[expose]
noncomputable def companionCellEquiv {a b c d : D}
    {h : a ⟶ b} {h' : c ⟶ d} (H : Companion h) (H' : Companion h')
    (f : a ⟶ c) (g : b ⟶ d) :
    Cell H.loose H'.loose f g ≃ Cell (looseId a) (looseId d) (f ≫ h') (h ≫ g) :=
  ((Restriction.ofIsCartesianCell H'.counit).homEquiv H.loose f g rfl
    (Category.comp_id g)).trans
    ((Extension.ofIsOpcartesianCell H.unit).homEquiv (looseId d) (f ≫ h') g
      (Category.id_comp _) rfl)

/-- The reshaping pastes the companion unit above and counit below the given cell. -/
theorem companionCellEquiv_apply {a b c d : D}
    {h : a ⟶ b} {h' : c ⟶ d} (H : Companion h) (H' : Companion h')
    (f : a ⟶ c) (g : b ⟶ d) (α : Cell H.loose H'.loose f g) :
    companionCellEquiv H H' f g α =
      vcomp H.unit (vcomp α H'.counit rfl (Category.comp_id g))
        (Category.id_comp _) rfl := by
  unfold companionCellEquiv
  erw [Equiv.trans_apply, Extension.homEquiv_apply, Restriction.homEquiv_apply,
    Extension.ofIsOpcartesianCell_cell, Restriction.ofIsCartesianCell_cell]
  rfl

/-- Loose duality identifies cocommuters with commuters. -/
theorem isCocommuter_iff_isCommuter_lop {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (α : Cell m n f g) :
    IsCocommuter α ↔ IsCommuter (D := LooseOp D) (LooseOp.lopCell α) := by
  have hiff (F : Conjoint f) (G : Conjoint g) :
    IsCocommuter α ↔ IsCommuter (D := LooseOp D) (LooseOp.lopCell α)  := by
    erw [isCocommuter_iff F G, isCommuter_iff (D := LooseOp D)
      ((Companion.looseOpEquivConjoint g).symm G)
      ((Companion.looseOpEquivConjoint f).symm F),
      slideConjointEquiv_eq_unlop_slideCompanionEquiv]
    have h : LooseOp.lopCell α = LooseOp.Cell.lop α :=
      LooseOp.lopCell_unlop (LooseOp.Cell.lop α)
    erw [← h]
    exact (LooseOp.isIsoCell_iff (D := D)
      (slideCompanionEquiv ((Companion.looseOpEquivConjoint g).symm G)
        ((Companion.looseOpEquivConjoint f).symm F) (LooseOp.lopCell α))).symm
  constructor
  · rintro ⟨F, G, h⟩
    exact (hiff F G).mp ⟨F, G, h⟩
  · rintro ⟨G, F, h⟩
    exact (hiff ((Companion.looseOpEquivConjoint f) F)
      ((Companion.looseOpEquivConjoint g) G)).mpr ⟨G, F, h⟩

/-- Cocommuters are closed under loose composition by loose duality. -/
theorem IsCocommuter.hcomp {a b c a' b' c' : D}
    {m : Loose a b} {m' : Loose b c} {n : Loose a' b'} {n' : Loose b' c'}
    {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {α : Cell m n f g} {β : Cell m' n' g h}
    (hα : IsCocommuter α) (hβ : IsCocommuter β) : IsCocommuter (hcomp α β) := by
  rw [isCocommuter_iff_isCommuter_lop]
  erw [LooseOp.lopCell_hcomp]
  exact IsCommuter.hcomp
    ((isCocommuter_iff_isCommuter_lop β).mp hβ)
    ((isCocommuter_iff_isCommuter_lop α).mp hα)

/-- Cocommuters are closed under tight composition by loose duality. -/
theorem IsCocommuter.vcomp {a b c d e e' : D}
    {m : Loose a b} {n : Loose c d} {p : Loose e e'}
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ e'}
    {α : Cell m n f g} {β : Cell n p f' g'}
    (hα : IsCocommuter α) (hβ : IsCocommuter β) : IsCocommuter (vcomp α β rfl rfl) := by
  rw [isCocommuter_iff_isCommuter_lop]
  erw [LooseOp.lopCell_vcomp]
  exact IsCommuter.vcomp
    ((isCocommuter_iff_isCommuter_lop α).mp hα)
    ((isCocommuter_iff_isCommuter_lop β).mp hβ)

/-- Invertible globular changes preserve and reflect cocommuters by loose duality. -/
theorem isCocommuter_vcomp_globular_iff {a b c d : D}
    {m' m : Loose a b} {n n' : Loose c d} {f : a ⟶ c} {g : b ⟶ d}
    (γ : Globular m' m)
    (α : Cell m n f g) (δ : Globular n n') [IsIsoCell γ] [IsIsoCell δ] :
    IsCocommuter (vcomp γ (vcomp α δ (Category.comp_id f) (Category.comp_id g))
      (Category.id_comp f) (Category.id_comp g)) ↔ IsCocommuter α := by
  have : IsIso (C := LooseOp D) (LooseOp.lopHom (𝟙 a)) := inferInstance
  have : IsIso (C := LooseOp D) (LooseOp.lopHom (𝟙 b)) := inferInstance
  have : IsIso (C := LooseOp D) (LooseOp.lopHom (𝟙 c)) := inferInstance
  have : IsIso (C := LooseOp D) (LooseOp.lopHom (𝟙 d)) := inferInstance
  have : IsIsoCell (D := LooseOp D) (f := 𝟙 (LooseOp.lop b))
      (g := 𝟙 (LooseOp.lop a)) (LooseOp.lopCell γ) :=
    (LooseOp.isIsoCell_iff (D := D) (LooseOp.lopCell γ)).mpr
      (by erw [LooseOp.unlop_lopCell]; change IsIsoCell γ; infer_instance)
  have : IsIsoCell (D := LooseOp D) (f := 𝟙 (LooseOp.lop d))
      (g := 𝟙 (LooseOp.lop c)) (LooseOp.lopCell δ) :=
    (LooseOp.isIsoCell_iff (D := D) (LooseOp.lopCell δ)).mpr
      (by erw [LooseOp.unlop_lopCell]; change IsIsoCell δ; infer_instance)
  rw [isCocommuter_iff_isCommuter_lop, isCocommuter_iff_isCommuter_lop]
  erw [LooseOp.lopCell_vcomp, LooseOp.lopCell_vcomp]
  exact
    isCommuter_vcomp_globular_iff
      (LooseOp.lopCell γ) (LooseOp.lopCell α) (LooseOp.lopCell δ)

/-- A unit-cell image is precisely the counit compatibility of a commuting square. -/
theorem companionCellEquiv_eq_unit_iff {a b c d : D}
    {h : a ⟶ b} {h' : c ⟶ d} (H : Companion h) (H' : Companion h')
    {f : a ⟶ c} {g : b ⟶ d} (hsq : h ≫ g = f ≫ h')
    (α : Cell H.loose H'.loose f g) :
    companionCellEquiv H H' f g α = (unitCell (h ≫ g)).cast hsq rfl ↔
      vcomp α H'.counit rfl (Category.comp_id g) =
        vcomp H.counit (unitCell g) hsq (Category.id_comp g) := by
  let E := (Extension.ofIsOpcartesianCell H.unit).homEquiv
    (looseId d) (f ≫ h') g (Category.id_comp _) rfl
  have hmap (θ : Cell H.loose (looseId d) (f ≫ h') g) :
      E θ = vcomp H.unit θ (Category.id_comp _) rfl := by
    dsimp only [E]
    erw [Extension.homEquiv_apply, Extension.ofIsOpcartesianCell_cell]
    rfl
  have hE : E (vcomp H.counit (unitCell g) hsq (Category.id_comp g)) =
      (unitCell (h ≫ g)).cast hsq rfl := by
    erw [Extension.homEquiv_apply, Extension.ofIsOpcartesianCell_cell,
      H.unit_vcomp_counit_assoc]
    rw [← PseudoDoubleCategory.cast_vcomp (unitCell h) (unitCell g) rfl rfl hsq rfl,
      PseudoDoubleCategory.unitCell_comp h g rfl]
  constructor
  · intro hα
    apply E.injective
    exact ((hmap _).trans ((companionCellEquiv_apply H H' f g α).symm.trans hα)).trans
      hE.symm
  · intro hα
    rw [companionCellEquiv_apply, hα]
    exact (hmap _).symm.trans hE

/-- The cell corresponding to the unit cell of a commuting square is a commuter. -/
theorem isCommuter_companionCellEquiv_symm_unitCell {a b c d : D}
    {h : a ⟶ b} {h' : c ⟶ d} (H : Companion h) (H' : Companion h')
    {f : a ⟶ c} {g : b ⟶ d} (F : Companion f) (G : Companion g)
    (hsq : h ≫ g = f ≫ h') :
    IsCommuter ((companionCellEquiv H H' f g).symm
      ((unitCell (h ≫ g)).cast hsq rfl)) := by
  refine (isCommuter_iff F G _).mpr ?_
  rw [slideCompanionEquiv_eq_uniqueUpToIso_of_counit H H' F G hsq _
    ((companionCellEquiv_eq_unit_iff H H' hsq _).mp (Equiv.apply_symm_apply _ _))]
  exact (((H.comp G).cast hsq).uniqueUpToIso (F.comp H')).isIsoCell

/-- Tight pasting becomes tight pasting after undoing the two adjacent companion bends. -/
theorem companionCellEquiv_vcomp {a b c d e z : D}
    {h : a ⟶ b} {h' : c ⟶ d} {h'' : e ⟶ z}
    (H : Companion h) (H' : Companion h') (H'' : Companion h'')
    {f : a ⟶ c} {g : b ⟶ d} {f' : c ⟶ e} {g' : d ⟶ z}
    (α : Cell H.loose H'.loose f g) (β : Cell H'.loose H''.loose f' g') :
    let R := (Restriction.ofIsCartesianCell H'.counit).homEquiv
      (looseId a) f (h ≫ g) rfl (Category.comp_id _)
    let E := (Extension.ofIsOpcartesianCell H'.unit).homEquiv
      (looseId z) (f' ≫ h'') g' (Category.id_comp _) rfl
    companionCellEquiv H H'' (f ≫ f') (g ≫ g') (vcomp α β rfl rfl) =
      vcomp (R.symm (companionCellEquiv H H' f g α))
        (E.symm (companionCellEquiv H' H'' f' g' β))
        (Category.assoc f f' h'').symm (Category.assoc h g g') := by
  let R := (Restriction.ofIsCartesianCell H'.counit).homEquiv
    (looseId a) f (h ≫ g) rfl (Category.comp_id _)
  let E := (Extension.ofIsOpcartesianCell H'.unit).homEquiv
    (looseId z) (f' ≫ h'') g' (Category.id_comp _) rfl
  have hR : R.symm (companionCellEquiv H H' f g α) =
      vcomp H.unit α (Category.id_comp f) rfl := by
    apply R.injective
    rw [R.apply_symm_apply, companionCellEquiv_apply]
    dsimp only [R]
    erw [Restriction.homEquiv_apply, Restriction.ofIsCartesianCell_cell]
    erw [PseudoDoubleCategory.vcomp_assoc H.unit α H'.counit
      (f₂₃ := f ≫ h') (g₂₃ := g)]
  have hE : E.symm (companionCellEquiv H' H'' f' g' β) =
      vcomp β H''.counit rfl (Category.comp_id g') := by
    apply E.injective
    rw [E.apply_symm_apply, companionCellEquiv_apply]
    dsimp only [E]
    erw [Extension.homEquiv_apply, Extension.ofIsOpcartesianCell_cell]
    rfl
  dsimp only
  rw [hR, hE, companionCellEquiv_apply]
  erw [PseudoDoubleCategory.vcomp_assoc α β H''.counit
    (f₂₃ := f' ≫ h'') (g₂₃ := g'),
    PseudoDoubleCategory.vcomp_assoc H.unit α
      (vcomp β H''.counit rfl (Category.comp_id g'))
      (f₂₃ := (f ≫ f') ≫ h'') (g₂₃ := g ≫ g')]


/-- Loose pasting of unit-boundary images uses their adjacent extension and restriction lifts. -/
theorem companionCellEquiv_hcomp {a b c d e z : D}
    {h : a ⟶ b} {h' : c ⟶ d} {k : b ⟶ e} {k' : d ⟶ z}
    (H : Companion h) (H' : Companion h') (K : Companion k) (K' : Companion k')
    {f : a ⟶ c} {g : b ⟶ d} {j : e ⟶ z}
    (α : Cell H.loose H'.loose f g) (β : Cell K.loose K'.loose g j) :
    let E := (Extension.ofIsOpcartesianCell H.unit).homEquiv
      (looseId d) (f ≫ h') g (Category.id_comp _) rfl
    let R := (Restriction.ofIsCartesianCell K'.counit).homEquiv
      (looseId b) g (k ≫ j) rfl (Category.comp_id _)
    companionCellEquiv (H.comp K) (H'.comp K') f j (hcomp α β) =
      vcomp H.unit
        (vcomp (rightUnitorInv H.loose)
          (vcomp (hcomp (E.symm (companionCellEquiv H H' f g α))
              (R.symm (companionCellEquiv K K' g j β)))
            (vcomp (leftUnitor K'.loose) K'.counit
              (Category.id_comp _) (Category.id_comp _))
            (Category.assoc f h' k') (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.assoc h k j).symm := by
  let E := (Extension.ofIsOpcartesianCell H.unit).homEquiv
    (looseId d) (f ≫ h') g (Category.id_comp _) rfl
  let R := (Restriction.ofIsCartesianCell K'.counit).homEquiv
    (looseId b) g (k ≫ j) rfl (Category.comp_id _)
  have hE : E.symm (companionCellEquiv H H' f g α) =
      vcomp α H'.counit rfl (Category.comp_id g) := by
    apply E.injective
    rw [E.apply_symm_apply, companionCellEquiv_apply]
    dsimp only [E]
    erw [Extension.homEquiv_apply, Extension.ofIsOpcartesianCell_cell]
    rfl
  have hR : R.symm (companionCellEquiv K K' g j β) =
      vcomp K.unit β (Category.id_comp g) rfl := by
    apply R.injective
    rw [R.apply_symm_apply, companionCellEquiv_apply]
    dsimp only [R]
    erw [Restriction.homEquiv_apply, Restriction.ofIsCartesianCell_cell,
      PseudoDoubleCategory.vcomp_assoc K.unit β K'.counit (f₂₃ := g ≫ k') (g₂₃ := j)]
  have hmid :
      vcomp (vcomp (hcomp (cellId H.loose) K.unit) (hcomp α β)
        (Category.id_comp f) rfl)
        (hcomp H'.counit (cellId K'.loose)) rfl (Category.comp_id _) =
      hcomp (vcomp α H'.counit rfl (Category.comp_id g))
        (vcomp K.unit β (Category.id_comp g) rfl) := by
    rw [← PseudoDoubleCategory.interchange (hf := Category.id_comp f)
      (hg := Category.id_comp g) (hh := rfl), PseudoDoubleCategory.id_vcomp,
      ← PseudoDoubleCategory.interchange (hf := rfl)
        (hg := Category.comp_id g) (hh := Category.comp_id _),
      PseudoDoubleCategory.vcomp_id]
  dsimp only
  erw [hE, hR, companionCellEquiv_apply, Companion.comp_unit, Companion.comp_counit]
  dsimp only [Companion.comp, Restriction.ofIsCartesianCell, Extension.ofIsOpcartesianCell]
  let V := vcomp (leftUnitor K'.loose) K'.counit (Category.id_comp k') (Category.id_comp (𝟙 z))
  let Q := vcomp (hcomp H'.counit (cellId K'.loose)) V rfl (Category.comp_id (𝟙 z))
  let C := vcomp (hcomp α β) Q rfl (Category.comp_id j)
  erw [PseudoDoubleCategory.vcomp_assoc (hcomp H'.counit (cellId K'.loose))
    (leftUnitor K'.loose) K'.counit (f₂₃ := k') (g₂₃ := 𝟙 z),
    PseudoDoubleCategory.vcomp_assoc
      (vcomp H.unit (rightUnitorInv H.loose) (Category.comp_id (𝟙 a))
        (Category.comp_id h)) (hcomp (cellId H.loose) K.unit) C
      (f₂₃ := f ≫ (h' ≫ k')) (g₂₃ := k ≫ j),
    PseudoDoubleCategory.vcomp_assoc H.unit (rightUnitorInv H.loose)
      (vcomp (hcomp (cellId H.loose) K.unit) C (Category.id_comp _) rfl)
      (f₂₃ := f ≫ (h' ≫ k')) (g₂₃ := k ≫ j),
    ← PseudoDoubleCategory.vcomp_assoc (hcomp (cellId H.loose) K.unit)
      (hcomp α β) Q (f₁₂ := f) (g₁₂ := k ≫ j),
    ← PseudoDoubleCategory.vcomp_assoc
      (vcomp (hcomp (cellId H.loose) K.unit) (hcomp α β) (Category.id_comp f) rfl)
      (hcomp H'.counit (cellId K'.loose)) V
      (f₁₂ := f ≫ h') (g₁₂ := k ≫ j), hmid]

end TauCeti
