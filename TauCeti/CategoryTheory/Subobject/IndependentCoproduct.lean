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
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Coproduct maps of independent subobjects

Finite independent families of subobjects embed as a coproduct. When the filtered colimit
of finite subsums is exact, the same holds for arbitrary coproducts.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Subobject

variable {D : Type u} [Category.{v} D] [Abelian D] {X : D}

/-- Composing a subobject with the quotient by a disjoint subobject is monic. -/
theorem mono_arrow_comp_cokernel_π_of_disjoint {S T : Subobject X} (h : Disjoint S T) :
    Mono (S.arrow ≫ cokernel.π T.arrow) := by
  apply Preadditive.mono_of_cancel_zero
  intro Y g hg
  apply zero_of_comp_mono S.arrow
  have hT : T.Factors (g ≫ S.arrow) := by
    have hker : kernelSubobject (cokernel.π T.arrow) = T := by simp
    rw [← hker, kernelSubobject_factors_iff]
    simpa only [Category.assoc] using hg
  apply (bot_factors_iff_zero _).mp
  rw [← h.eq_bot, inf_factors]
  exact ⟨factors_comp_arrow g, hT⟩

/-- The coproduct map of a finite supremum-independent family of subobjects is monic. -/
theorem mono_sigmaDesc_of_supIndep_univ {ι : Type*} [Fintype ι]
    (S : ι → Subobject X) (h : Finset.univ.SupIndep S) :
    Mono (Sigma.desc fun i ↦ (S i).arrow) := by
  classical
  let A (i : ι) := (S i : D)
  let f : (∐ A) ⟶ X := Sigma.desc fun i ↦ (S i).arrow
  apply Preadditive.mono_of_cancel_zero
  intro Y g hg
  have hcoord (i : ι) : g ≫ Sigma.π A i = 0 := by
    let T := (Finset.univ.erase i).sup S
    let q := cokernel.π T.arrow
    have hmono : Mono ((S i).arrow ≫ q) := mono_arrow_comp_cokernel_π_of_disjoint
      ((Finset.supIndep_iff_disjoint_erase.mp h) i (Finset.mem_univ i))
    have hπ : f ≫ q = Sigma.π A i ≫ (S i).arrow ≫ q := by
      apply Sigma.hom_ext
      intro j
      by_cases hj : j = i
      · subst j
        simp [f]
      · have hz : (S j).arrow ≫ q = 0 := by
          have hle : S j ≤ T := Finset.le_sup (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          rw [← ofLE_arrow hle, Category.assoc, cokernel.condition, comp_zero]
        simpa only [f, Sigma.ι_comp_desc_assoc, Sigma.ι_π_of_ne_assoc A hj, zero_comp] using hz
    apply zero_of_comp_mono ((S i).arrow ≫ q)
    rw [Category.assoc, ← hπ, ← Category.assoc, hg, zero_comp]
  have hsum : (∑ i, Sigma.π A i ≫ Sigma.ι A i) = 𝟙 (∐ A) := by
    apply Sigma.hom_ext
    intro i
    simpa only [Category.comp_id] using
      (Sigma.ι_comp_sum_π_comp_ι A (t := Finset.univ) (Finset.mem_univ i))
  rw [← Category.comp_id g, ← hsum, Preadditive.comp_sum]
  simp [← Category.assoc, hcoord]

/-- The coproduct map of a family of subobjects is monic if every finite subfamily is
supremum-independent and the filtered colimit of finite subcoproducts is exact. -/
theorem mono_sigmaDesc_of_forall_supIndep {ι : Type w} (S : ι → Subobject X)
    [HasCoproduct fun i ↦ (S i : D)] [HasColimitsOfShape (Finset (Discrete ι)) D]
    [HasExactColimitsOfShape (Finset (Discrete ι)) D]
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

end CategoryTheory.Subobject
