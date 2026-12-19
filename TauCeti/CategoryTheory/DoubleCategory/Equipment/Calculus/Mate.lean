/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor

/-!
# Beck–Chevalley comparison as a mate

Commuting squares of tight arrows give a natural isomorphism between the two iterated
restriction functors. Its mate under extension–restriction adjunctions is the
Beck–Chevalley comparison defined by pasting universal cells. This identifies the
universal-cell construction with the adjunction calculus without an invertibility
assumption on the Beck–Chevalley comparison.

The argument uses Mathlib's `CategoryTheory.mateEquiv` and its counit characterization,
as in the bifibration construction in
`TauCeti.CategoryTheory.FiberedCategory.Bifibration`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]
  {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

private noncomputable def restrictCommSqSource (h : a' ⟶ a) (k : b' ⟶ b)
    (p : a ⟶ x) (q : b ⟶ y) (n : Loose x y) : Restriction (h ≫ p) n (k ≫ q) :=
  (Restriction.ofIsCartesianCell (restrictCell p n q)).comp
    (Restriction.ofIsCartesianCell (n := restrict p n q)
      (restrictCell h (restrict p n q) k)) rfl rfl

private noncomputable def restrictCommSqTarget (s : CommSq h f p u) (t : CommSq k g q v)
    (n : Loose x y) : Restriction (h ≫ p) n (k ≫ q) :=
  (Restriction.ofIsCartesianCell (restrictCell u n v)).comp
    (Restriction.ofIsCartesianCell (n := restrict u n v)
      (restrictCell f (restrict u n v) g)) s.w.symm t.w.symm

private theorem restrictCommSq_vcomp_ext (s : CommSq h f p u) (t : CommSq k g q v)
    {n : Loose x y} {m : LooseHom a' b'} {α β : m ⟶ restrict f (restrict u n v) g}
    (hαβ : vcomp α (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v)
        s.w.symm t.w.symm) (Category.id_comp _) (Category.id_comp _) =
      vcomp β (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v)
        s.w.symm t.w.symm) (Category.id_comp _) (Category.id_comp _)) : α = β := by
  have := (restrictCommSqTarget s t n).isCartesianCell
  exact IsCartesianCell.vcomp_ext (restrictCommSqTarget s t n).cell
    (Category.id_comp _) (Category.id_comp _) hαβ

/-- The two iterated restrictions around commuting tight squares are canonically isomorphic.
The isomorphism is determined by their composite cartesian cells. -/
noncomputable def restrictCommSqComponentIso (s : CommSq h f p u) (t : CommSq k g q v)
    (n : Loose x y) :
    Iso (C := LooseHom a' b') (restrict h (restrict p n q) k)
      (restrict f (restrict u n v) g) :=
  ((restrictCommSqSource h k p q n).uniqueUpToIso (restrictCommSqTarget s t n)).toIso

/-- Pasting the restriction-square isomorphism with the two cartesian cells gives the
other pair of cartesian cells. -/
@[simp]
theorem restrictCommSqComponentIso_hom_vcomp (s : CommSq h f p u) (t : CommSq k g q v)
    (n : Loose x y) :
    vcomp (restrictCommSqComponentIso s t n).hom
        (vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) s.w.symm t.w.symm)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl := by
  rw [restrictCommSqComponentIso, GlobularIso.toIso_hom]
  exact Restriction.uniqueUpToIso_hom_vcomp_cell
    (restrictCommSqSource h k p q n) (restrictCommSqTarget s t n)

/-- Pasting the inverse restriction-square isomorphism with the source cartesian cells
gives the target cartesian cells. -/
@[simp]
theorem restrictCommSqComponentIso_inv_vcomp (s : CommSq h f p u) (t : CommSq k g q v)
    (n : Loose x y) :
    vcomp (restrictCommSqComponentIso s t n).inv
        (vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl)
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (restrictCell f (restrict u n v) g) (restrictCell u n v) s.w.symm t.w.symm := by
  rw [restrictCommSqComponentIso, GlobularIso.toIso_inv]
  exact Restriction.uniqueUpToIso_inv_vcomp_cell
    (restrictCommSqSource h k p q n) (restrictCommSqTarget s t n)

/-- The comparison of iterated restrictions is natural in the loose arrow. -/
theorem restrictCommSqComponentIso_naturality (s : CommSq h f p u) (t : CommSq k g q v)
    {m n : LooseHom x y} (α : m ⟶ n) :
    restrictMap h k (restrictMap p q α) ≫ (restrictCommSqComponentIso s t n).hom =
      (restrictCommSqComponentIso s t m).hom ≫ restrictMap f g (restrictMap u v α) := by
  apply restrictCommSq_vcomp_ext s t
  simp only [LooseHom.comp_def, PseudoDoubleCategory.globular_vcomp_vcomp]
  rw [restrictCommSqComponentIso_hom_vcomp]
  simp only [← PseudoDoubleCategory.globular_vcomp_vcomp,
    restrictMap_vcomp_restrictCell, PseudoDoubleCategory.vcomp_globular_vcomp]
  rw [← PseudoDoubleCategory.vcomp_vcomp_globular _ _ α s.w.symm t.w.symm,
    PseudoDoubleCategory.globular_vcomp_vcomp (restrictCommSqComponentIso s t m).hom
      (restrictCell f (restrict u m v) g) (restrictCell u m v) s.w.symm t.w.symm,
    restrictCommSqComponentIso_hom_vcomp]
  exact (PseudoDoubleCategory.vcomp_vcomp_globular _ _ α rfl rfl).symm

/-- Pseudofunctoriality of restriction around a pair of commuting tight squares. -/
noncomputable def restrictCommSqIso (s : CommSq h f p u) (t : CommSq k g q v) :
    restrictFunctor p q ⋙ restrictFunctor h k ≅ restrictFunctor u v ⋙ restrictFunctor f g :=
  NatIso.ofComponents (restrictCommSqComponentIso s t)
    (fun α ↦ restrictCommSqComponentIso_naturality s t α)

@[simp]
theorem restrictCommSqIso_hom_app (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom x y) :
    (restrictCommSqIso s t).hom.app n = (restrictCommSqComponentIso s t n).hom := (rfl)

@[simp]
theorem restrictCommSqIso_inv_app (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom x y) :
    (restrictCommSqIso s t).inv.app n = (restrictCommSqComponentIso s t n).inv := (rfl)

/-- The Beck–Chevalley comparison bundled as a natural transformation on loose hom-categories. -/
noncomputable def beckChevalleyNatTrans (s : CommSq h f p u) (t : CommSq k g q v) :
    restrictFunctor h k ⋙ extendFunctor f g ⟶ extendFunctor p q ⋙ restrictFunctor u v where
  app m := beckChevalley s t m
  naturality _ _ α := beckChevalley_naturality s t α

@[simp]
theorem beckChevalleyNatTrans_app (s : CommSq h f p u) (t : CommSq k g q v)
    (m : LooseHom a b) :
    (beckChevalleyNatTrans s t).app m = beckChevalley s t m := (rfl)

private theorem beckChevalley_counit_vcomp (s : CommSq h f p u) (t : CommSq k g q v)
    (n : LooseHom x y) :
    vcomp (extendCell f (restrict h (restrict p n q) k) g)
        (vcomp (Globular.comp (beckChevalley s t (restrict p n q))
            (restrictMap u v ((extensionRestrictionAdjunction p q).counit.app n)))
          (restrictCell u n v) (Category.id_comp u) (Category.id_comp v))
        s.w.symm t.w.symm =
      vcomp (restrictCell h (restrict p n q) k) (restrictCell p n q) rfl rfl := by
  -- Slide the counit through restriction, apply the Beck–Chevalley pasting equation,
  -- and cancel the extension cell against the counit to recover the cartesian cell.
  -- Reduce functor-object endpoints before rewriting the dependent cell compositions.
  dsimp only [extendFunctor, restrictFunctor, Functor.comp_obj, Functor.id_obj]
  simp only [Globular.comp_def, ← PseudoDoubleCategory.vcomp_globular_vcomp]
  rw [PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm,
    restrictMap_vcomp_restrictCell,
    ← PseudoDoubleCategory.vcomp_vcomp_globular _ _ _ s.w.symm t.w.symm,
    PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ s.w.symm t.w.symm,
    extendCell_vcomp_beckChevalley_vcomp_restrictCell,
    PseudoDoubleCategory.vcomp_vcomp_globular,
    extendCell_vcomp_extensionRestrictionAdjunction_counit_app]

/-- The mate of Beck–Chevalley is the canonical isomorphism of iterated restrictions. -/
theorem mateEquiv_beckChevalleyNatTrans (s : CommSq h f p u) (t : CommSq k g q v) :
    mateEquiv (extensionRestrictionAdjunction p q) (extensionRestrictionAdjunction f g)
        (beckChevalleyNatTrans s t) = (restrictCommSqIso s t).hom := by
  ext n
  have hmate := mateEquiv_counit (extensionRestrictionAdjunction p q)
    (extensionRestrictionAdjunction f g) (beckChevalleyNatTrans s t) n
  have hbc := beckChevalley_counit_vcomp s t n
  -- Reduce functor projections together so the dependent globular-cell endpoints agree.
  dsimp only [extendFunctor, restrictFunctor, Functor.comp_obj, beckChevalleyNatTrans_app]
    at hmate hbc ⊢
  apply restrictCommSq_vcomp_ext s t
  rw [restrictCommSqIso_hom_app, restrictCommSqComponentIso_hom_vcomp]
  have hfac := congrArg
    (fun φ ↦ vcomp (extendCell f (restrict h (restrict p n q) k) g)
      (vcomp φ (restrictCell u n v) (Category.id_comp u) (Category.id_comp v))
      s.w.symm t.w.symm) hmate
  -- The right side is the Beck–Chevalley/counit pasting; on the left, the
  -- extension map and counit recover the cartesian cell after the mate.
  simp only [LooseHom.comp_def, beckChevalleyNatTrans_app] at hfac
  simp only [Globular.comp_def] at hbc
  rw [hbc] at hfac
  simp only [← PseudoDoubleCategory.vcomp_globular_vcomp] at hfac
  rw [extendCell_vcomp_extendMap,
    PseudoDoubleCategory.globular_vcomp_vcomp,
    extendCell_vcomp_extensionRestrictionAdjunction_counit_app] at hfac
  simpa only [PseudoDoubleCategory.globular_vcomp_vcomp] using hfac

/-- Beck–Chevalley is the inverse mate of restriction pseudofunctoriality. -/
theorem beckChevalleyNatTrans_eq_mateEquiv_symm (s : CommSq h f p u)
    (t : CommSq k g q v) :
    beckChevalleyNatTrans s t =
      (mateEquiv (extensionRestrictionAdjunction p q)
        (extensionRestrictionAdjunction f g)).symm (restrictCommSqIso s t).hom :=
  (Equiv.eq_symm_apply _).mpr (mateEquiv_beckChevalleyNatTrans s t)

end TauCeti.IsEquipment
