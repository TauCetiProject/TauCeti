/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.Iso.HEq
public import TauCeti.CategoryTheory.FiberedCategory.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Transport

/-!
# Restriction and extension pseudofunctors

The loose hom-categories of an equipment vary contravariantly by restriction and covariantly
by extension along pairs of tight arrows. These actions are pseudofunctors: their coherence
comes from the cleavage and cocleavage of the source–target functor, transported along
`LooseArrow.fiberEquivLooseHom`. In particular, the restriction action is the pseudofunctor
of fibers expressed in loose hom-categories, rather than in the larger categories of fibers.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory Opposite PseudoDoubleCategoryStruct LooseArrow
open scoped CategoryTheory.Bicategory

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [IsEquipment D]

/-- Restriction as a contravariant pseudofunctor on pairs of tight objects, obtained from
the source–target cleavage by the equivalences between fibers and loose hom-categories. -/
-- Expose the object data so components have the concrete loose hom-category types.
@[expose]
noncomputable def restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  srcTgtCleavage.pseudofunctor.transport
    (fun p ↦ fiberEquivLooseHom p.unop.1 p.unop.2)

/-- Extension as a covariant pseudofunctor on pairs of tight objects, obtained from
the source–target cocleavage by the equivalences between fibers and loose hom-categories. -/
-- As for restriction, components use the concrete loose hom-category types.
@[expose]
noncomputable def extendPseudofunctor : LocallyDiscrete (D × D) ⥤ᵖ Cat.{x, w} :=
  srcTgtCocleavage.pseudofunctor.transport (fun p ↦ fiberEquivLooseHom p.1 p.2)

@[simp]
theorem restrictPseudofunctor_obj (p : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.obj p = Cat.of (LooseHom p.as.unop.1 p.as.unop.2) := (rfl)

@[simp]
theorem extendPseudofunctor_obj (p : LocallyDiscrete (D × D)) :
    extendPseudofunctor.obj p = Cat.of (LooseHom p.as.1 p.as.2) := (rfl)

/-- The transported pullback functor is restriction along the two tight frames. -/
@[simp]
theorem restrictPseudofunctor_map_toFunctor {p q : LocallyDiscrete (D × D)ᵒᵖ}
    (f : p ⟶ q) :
    (restrictPseudofunctor.map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 := by
  have h := looseHomToFiber_comp_pullback_comp_fiberToLooseHom f.as.unop.1 f.as.unop.2
  rw [← fiberEquivLooseHom_inverse, ← fiberEquivLooseHom_functor] at h
  -- Transport's map is this conjugation; the cleavage pseudofunctor's map is its pullback.
  exact h

/-- The transported pushforward functor is extension along the two tight frames. -/
@[simp]
theorem extendPseudofunctor_map_toFunctor {p q : LocallyDiscrete (D × D)} (f : p ⟶ q) :
    (extendPseudofunctor.map f).toFunctor = extendFunctor f.as.1 f.as.2 := by
  have h := looseHomToFiber_comp_pushforward_comp_fiberToLooseHom f.as.1 f.as.2
  rw [← fiberEquivLooseHom_inverse, ← fiberEquivLooseHom_functor] at h
  -- Transport's map is this conjugation; the cocleavage pseudofunctor's map is its pushforward.
  exact h

/-- Composition in the restriction pseudofunctor is the canonical restriction comparison,
with its endpoints transported by the arrow-functor identifications. -/
@[simp]
theorem restrictPseudofunctor_mapComp_hom_app {p q r : LocallyDiscrete (D × D)ᵒᵖ}
    (f : p ⟶ q) (g : q ⟶ r) (n : LooseHom p.as.unop.1 p.as.unop.2) :
    (restrictPseudofunctor.mapComp f g).hom.toNatTrans.app n =
      eqToHom (by simp; rfl) ≫
        (restrictCompIso g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2).hom ≫
          eqToHom (by simp; rfl) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  unfold restrictPseudofunctor
  -- The flexible transport formula reduces the fiber categories when matching its equivalences.
  erw [← Pseudofunctor.mapComp'_eq_mapComp,
    Pseudofunctor.transport_mapComp'_hom_toNatTrans_app]
  simp only [Pseudofunctor.transport.equivalence]
  -- The middle unit contributes only endpoint transport, which does not change the cell.
  erw [fiberEquivLooseHom_unit_app]
  erw [Functor.map_comp, eqToHom_map, eqToHom_map]
  refine (comp_eqToHom_heq _ _).trans ?_
  refine (Functor.hcongr_hom (fiberEquivLooseHom_functor _ _) _).trans ?_
  refine (fiberToLooseHom_map_heq _).trans ?_
  -- On canonical fiber objects, project the chosen comparison to its underlying globular cell.
  erw [fiberEquivLooseHom_inverse,
    Functor.Cleavage.pseudofunctor_mapComp'_hom_toNatTrans_app]
  have h := congrArg (fun i ↦ i.hom)
    (srcTgtCleavage_pullbackComp_app g.as.unop.1 f.as.unop.1 n
      g.as.unop.2 f.as.unop.2)
  simp only [Iso.app_hom, Functor.mapIso_hom, GlobularIso.toIso_hom, looseHomToFiber_map] at h
  exact congr_arg_heq (fun φ ↦ φ.val.cell) h

/-- The inverse restriction composition comparison, with endpoints transported. -/
@[simp]
theorem restrictPseudofunctor_mapComp_inv_app {p q r : LocallyDiscrete (D × D)ᵒᵖ}
    (f : p ⟶ q) (g : q ⟶ r) (n : LooseHom p.as.unop.1 p.as.unop.2) :
    (restrictPseudofunctor.mapComp f g).inv.toNatTrans.app n =
      eqToHom (by simp; rfl) ≫
        (restrictCompIso g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2).inv ≫
          eqToHom (by simp; rfl) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  simp only [← GlobularIso.toIso_inv]
  refine Iso.inv_heq_of_hom_heq
    (i := ()) (j := ()) (D := fun _ : Unit ↦ LooseHom r.as.unop.1 r.as.unop.2)
    ((Cat.Hom.toNatIso (restrictPseudofunctor.mapComp f g)).app n)
    (restrictCompIso g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2).toIso rfl
    (heq_of_eq (by simp)) (heq_of_eq (by simp; rfl)) ?_
  have h := (conj_eqToHom_iff_heq' _ _ _ _).mp
    (restrictPseudofunctor_mapComp_hom_app f g n)
  simp only [GlobularIso.toIso_hom]
  exact h

/-- Composition in the extension pseudofunctor is the canonical extension comparison,
with its endpoints transported by the arrow-functor identifications. -/
@[simp]
theorem extendPseudofunctor_mapComp_hom_app {p q r : LocallyDiscrete (D × D)}
    (f : p ⟶ q) (g : q ⟶ r) (n : LooseHom p.as.1 p.as.2) :
    (extendPseudofunctor.mapComp f g).hom.toNatTrans.app n =
      eqToHom (by simp; rfl) ≫
        (extendCompIso f.as.1 g.as.1 n f.as.2 g.as.2).hom ≫
          eqToHom (by simp; rfl) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  unfold extendPseudofunctor
  -- The flexible transport formula reduces the fiber categories when matching its equivalences.
  erw [← Pseudofunctor.mapComp'_eq_mapComp,
    Pseudofunctor.transport_mapComp'_hom_toNatTrans_app]
  simp only [Pseudofunctor.transport.equivalence]
  -- The middle unit contributes only endpoint transport, which does not change the cell.
  erw [fiberEquivLooseHom_unit_app]
  erw [Functor.map_comp, eqToHom_map, eqToHom_map]
  refine (comp_eqToHom_heq _ _).trans ?_
  refine (Functor.hcongr_hom (fiberEquivLooseHom_functor _ _) _).trans ?_
  refine (fiberToLooseHom_map_heq _).trans ?_
  -- On canonical fiber objects, project the chosen comparison to its underlying globular cell.
  erw [fiberEquivLooseHom_inverse,
    Functor.Cocleavage.pseudofunctor_mapComp'_hom_toNatTrans_app]
  have h := congrArg (fun i ↦ i.hom)
    (srcTgtCocleavage_pushforwardComp_app f.as.1 g.as.1 n
      f.as.2 g.as.2)
  simp only [Iso.app_hom, Functor.mapIso_hom, GlobularIso.toIso_hom, looseHomToFiber_map] at h
  exact congr_arg_heq (fun φ ↦ φ.val.cell) h

/-- The inverse extension composition comparison, with endpoints transported. -/
@[simp]
theorem extendPseudofunctor_mapComp_inv_app {p q r : LocallyDiscrete (D × D)}
    (f : p ⟶ q) (g : q ⟶ r) (n : LooseHom p.as.1 p.as.2) :
    (extendPseudofunctor.mapComp f g).inv.toNatTrans.app n =
      eqToHom (by simp; rfl) ≫
        (extendCompIso f.as.1 g.as.1 n f.as.2 g.as.2).inv ≫
          eqToHom (by simp; rfl) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  simp only [← GlobularIso.toIso_inv]
  refine Iso.inv_heq_of_hom_heq
    (i := ()) (j := ()) (D := fun _ : Unit ↦ LooseHom r.as.1 r.as.2)
    ((Cat.Hom.toNatIso (extendPseudofunctor.mapComp f g)).app n)
    (extendCompIso f.as.1 g.as.1 n f.as.2 g.as.2).toIso rfl
    (heq_of_eq (by simp)) (heq_of_eq (by simp; rfl)) ?_
  have h := (conj_eqToHom_iff_heq' _ _ _ _).mp
    (extendPseudofunctor_mapComp_hom_app f g n)
  simp only [GlobularIso.toIso_hom]
  exact h

/-- The restriction unit comparison is the canonical identity-restriction comparison. -/
@[simp]
theorem restrictPseudofunctor_mapId_hom_app (p : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom p.as.unop.1 p.as.unop.2) :
    (restrictPseudofunctor.mapId p).hom.toNatTrans.app n =
      eqToHom (by simp) ≫
        (restrictFunctorIdIso p.as.unop.1 p.as.unop.2).hom.app n ≫
          eqToHom (by rfl) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  unfold restrictPseudofunctor
  -- As for composition, the transport formula needs the concrete fiber categories.
  erw [Pseudofunctor.transport_mapId_hom_toNatTrans_app]
  simp only [Pseudofunctor.transport.equivalence]
  erw [fiberEquivLooseHom_counit_app]
  refine (comp_eqToHom_heq _ _).trans ?_
  refine (Functor.hcongr_hom (fiberEquivLooseHom_functor _ _) _).trans ?_
  refine (fiberToLooseHom_map_heq _).trans ?_
  -- On canonical fiber objects, project the chosen comparison to its underlying globular cell.
  erw [fiberEquivLooseHom_inverse, Functor.Cleavage.pseudofunctor_mapId]
  have h := congrArg (fun i ↦ i.hom)
    (srcTgtCleavage_pullbackId_app p.as.unop.1 p.as.unop.2 n)
  simp only [Iso.app_hom, Functor.mapIso_hom, looseHomToFiber_map] at h
  exact congr_arg_heq (fun φ ↦ φ.val.cell) h

/-- The extension unit comparison is inverse to the identity-extension comparison. -/
@[simp]
theorem extendPseudofunctor_mapId_hom_app (p : LocallyDiscrete (D × D))
    (n : LooseHom p.as.1 p.as.2) :
    (extendPseudofunctor.mapId p).hom.toNatTrans.app n =
      eqToHom (by simp) ≫
        (extendFunctorIdIso p.as.1 p.as.2).inv.app n ≫
          eqToHom (by rfl) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  unfold extendPseudofunctor
  -- As for composition, the transport formula needs the concrete fiber categories.
  erw [Pseudofunctor.transport_mapId_hom_toNatTrans_app]
  simp only [Pseudofunctor.transport.equivalence]
  erw [fiberEquivLooseHom_counit_app]
  refine (comp_eqToHom_heq _ _).trans ?_
  refine (Functor.hcongr_hom (fiberEquivLooseHom_functor _ _) _).trans ?_
  refine (fiberToLooseHom_map_heq _).trans ?_
  -- On canonical fiber objects, project the chosen comparison to its underlying globular cell.
  erw [fiberEquivLooseHom_inverse, Functor.Cocleavage.pseudofunctor_mapId]
  have h := congrArg (fun i ↦ i.hom)
    (srcTgtCocleavage_pushforwardId_app p.as.1 p.as.2 n)
  simp only [Iso.app_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.app_inv, looseHomToFiber_map] at h
  exact congr_arg_heq (fun φ ↦ φ.val.cell) h

/-- The inverse restriction unit comparison is the inverse identity-restriction comparison. -/
@[simp]
theorem restrictPseudofunctor_mapId_inv_app (p : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom p.as.unop.1 p.as.unop.2) :
    (restrictPseudofunctor.mapId p).inv.toNatTrans.app n =
      eqToHom (by rfl) ≫
        (restrictFunctorIdIso p.as.unop.1 p.as.unop.2).inv.app n ≫
          eqToHom (by simp) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  refine Iso.inv_heq_of_hom_heq (i := ()) (j := ())
    (D := fun _ : Unit ↦ LooseHom p.as.unop.1 p.as.unop.2)
    ((Cat.Hom.toNatIso (restrictPseudofunctor.mapId p)).app n)
    ((restrictFunctorIdIso p.as.unop.1 p.as.unop.2).app n) rfl
    (heq_of_eq (by simp)) (heq_of_eq (by rfl)) ?_
  simp only [Iso.app_hom]
  exact (conj_eqToHom_iff_heq' _ _ _ _).mp (restrictPseudofunctor_mapId_hom_app p n)

/-- The inverse extension unit comparison is the identity-extension comparison. -/
@[simp]
theorem extendPseudofunctor_mapId_inv_app (p : LocallyDiscrete (D × D))
    (n : LooseHom p.as.1 p.as.2) :
    (extendPseudofunctor.mapId p).inv.toNatTrans.app n =
      eqToHom (by rfl) ≫
        (extendFunctorIdIso p.as.1 p.as.2).hom.app n ≫
          eqToHom (by simp) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  refine Iso.inv_heq_of_hom_heq (i := ()) (j := ())
    (D := fun _ : Unit ↦ LooseHom p.as.1 p.as.2)
    ((Cat.Hom.toNatIso (extendPseudofunctor.mapId p)).app n)
    ((extendFunctorIdIso p.as.1 p.as.2).app n).symm rfl
    (heq_of_eq (by simp)) (heq_of_eq (by rfl)) ?_
  simp only [Iso.symm_hom, Iso.app_inv]
  exact (conj_eqToHom_iff_heq' _ _ _ _).mp (extendPseudofunctor_mapId_hom_app p n)

end TauCeti.IsEquipment
