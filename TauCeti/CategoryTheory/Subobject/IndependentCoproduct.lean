/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Order.SupIndep

import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Coproduct maps of independent subobjects

Finite independent families of subobjects embed as a coproduct. The same holds for
arbitrary families if the colimit of finite subcoproducts preserves monomorphisms.
-/

public section

open CategoryTheory Limits Subobject

universe w v u

namespace TauCeti

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasPullbacks D] [HasImages D] [HasFiniteCoproducts D] {X : D}

/-- The coproduct map of a finite supremum-independent family of subobjects is monic. -/
theorem mono_sigmaDesc_of_supIndep_univ {ι : Type*} [Fintype ι]
    (S : ι → Subobject X) (h : Finset.univ.SupIndep S) :
    Mono (Sigma.desc fun i ↦ (S i).arrow) := by
  classical
  let A (i : ι) := (S i : D)
  let f : (∐ A) ⟶ X := Sigma.desc fun i ↦ (S i).arrow
  apply Preadditive.mono_of_cancel_zero
  intro Y g hg
  have hsum : (∑ i, Sigma.π A i ≫ Sigma.ι A i) = 𝟙 (∐ A) := by
    apply Sigma.hom_ext
    intro i
    simpa only [Category.comp_id] using
      (Sigma.ι_comp_sum_π_comp_ι A (t := Finset.univ) (Finset.mem_univ i))
  let a (i : ι) := (g ≫ Sigma.π A i) ≫ (S i).arrow
  have ha : (∑ i, a i) = 0 := by
    calc
      (∑ i, a i) = g ≫ (∑ i, Sigma.π A i ≫ Sigma.ι A i) ≫ f := by
        simp only [a, f, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
          Sigma.ι_comp_desc]
      _ = 0 := by
        rw [hsum, Category.id_comp]
        exact hg
  have hcoord (i : ι) : g ≫ Sigma.π A i = 0 := by
    let s := Finset.univ.erase i
    let T := s.sup S
    have hd : Disjoint (S i) T :=
      Finset.supIndep_iff_disjoint_erase.mp h i (Finset.mem_univ i)
    have hrest : T.Factors (∑ j ∈ s, a j) := by
      refine Finset.sum_induction a T.Factors (fun b c ↦ factors_add b c) factors_zero ?_
      exact fun j hj ↦ factors_of_le _ (Finset.le_sup hj)
        (factors_comp_arrow (P := S j) (g ≫ Sigma.π A j))
    have htotal : T.Factors (a i + ∑ j ∈ s, a j) := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), ha]
      exact factors_zero
    apply zero_of_comp_mono (S i).arrow
    apply (bot_factors_iff_zero _).mp
    rw [← hd.eq_bot, inf_factors]
    exact ⟨factors_comp_arrow (g ≫ Sigma.π A i), factors_left_of_factors_add _ _ htotal hrest⟩
  rw [← Category.comp_id g, ← hsum, Preadditive.comp_sum]
  simp [← Category.assoc, hcoord]

/-- The coproduct map of a family of subobjects is monic if every finite subfamily is
supremum-independent and colimits of the shape of finite subcoproducts preserve
monomorphisms. -/
theorem mono_sigmaDesc_of_forall_supIndep {ι : Type w} (S : ι → Subobject X)
    [HasCoproduct fun i ↦ (S i : D)] [HasColimitsOfShape (Finset (Discrete ι)) D]
    [(colim : (Finset (Discrete ι) ⥤ D) ⥤ D).PreservesMonomorphisms]
    (h : ∀ s : Finset ι, s.SupIndep S) :
    Mono (Sigma.desc fun i ↦ (S i).arrow) := by
  let A (i : ι) := (S i : D)
  let c := CoproductsFromFiniteFiltered.finiteSubcoproductsCocone A
  let f : (∐ A) ⟶ X := Sigma.desc fun i ↦ (S i).arrow
  let α : CoproductsFromFiniteFiltered.liftToFinsetObj (Discrete.functor A) ⟶
      (Functor.const (Finset (Discrete ι))).obj X :=
    { app J := c.ι.app J ≫ f
      naturality J K g := by simpa using c.w_assoc g f }
  have hα (J : Finset (Discrete ι)) : Mono (α.app J) := by
    have he : α.app J = Sigma.desc (fun j : J ↦ (S j.val.as).arrow) := by
      apply Sigma.hom_ext
      intro j
      -- Make the domain of the finite-stage leg explicit so the coproduct equations match.
      change Sigma.ι (fun k : J ↦ A k.val.as) j ≫
          Sigma.desc (fun k : J ↦ Sigma.ι A k.val.as) ≫ f =
        Sigma.ι (fun k : J ↦ A k.val.as) j ≫ Sigma.desc (fun k : J ↦ (S k.val.as).arrow)
      simp [f]
    rw [he]
    apply mono_sigmaDesc_of_supIndep_univ
    exact (Finset.supIndep_map.mp (h (J.map discreteEquiv.toEmbedding))).attach
  have : Mono α := NatTrans.mono_of_mono_app α
  let : IsConnected (Finset (Discrete ι)) := IsFiltered.isConnected _
  exact colim.map_mono' α (CoproductsFromFiniteFiltered.isColimitFiniteSubproductsCocone A)
    (isColimitConstCocone _ X) f (by intro J; simp [α, c])

end TauCeti
