/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Detecting finite generation by directed colimits

A left module `M` is finitely generated exactly when the comparison from the colimit of
the groups `Hom(M, Nᵢ)` to `Hom(M, colim Nᵢ)` is injective for every directed system.
It suffices to test systems with zero colimit. The detecting system consists of quotients
of `M` by spans of finite subsets. Its colimit is zero, but a quotient projection represents
zero in the colimit of Hom groups only if a finite subset spans all of `M`.

`CategoryTheory.Limits.IsColimit.exists_comp_map_eq_zero_of_finite` shows that a map from
a finitely generated module that vanishes in a filtered colimit vanishes at a later stage.

This is the degree-zero criterion of K. S. Brown, *Homological criteria for finiteness*
(1975), Lemma 1(a) and Theorem 2.
-/

public section

universe u v w

open CategoryTheory Limits Opposite

namespace CategoryTheory.Limits.IsColimit

/-- A map from a finitely generated module that vanishes in a filtered colimit
already vanishes at a later stage. -/
theorem exists_comp_map_eq_zero_of_finite {R : Type*} [Ring R]
    {J : Type v} [Category.{w} J] [IsFiltered J] {F : J ⥤ ModuleCat.{u} R}
    [PreservesColimit F (forget (ModuleCat.{u} R))] {c : Cocone F} (hc : IsColimit c)
    {M : ModuleCat.{u} R} [Module.Finite R M] {j : J} {f : M ⟶ F.obj j}
    (hf : f ≫ c.ι.app j = 0) : ∃ (k : J) (t : j ⟶ k), f ≫ F.map t = 0 := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨k, t, ht⟩ := Concrete.isColimit_exists_of_rep_eq_fin F hc
    (x := fun a ↦ f (s a)) (y := fun _ ↦ 0) (fun a ↦ by
      simpa using ConcreteCategory.congr_hom hf (s a))
  exact ⟨k, t, ModuleCat.hom_ext (LinearMap.ext_on_range hs fun a ↦ by simpa using ht a)⟩

end CategoryTheory.Limits.IsColimit

namespace ModuleCat

variable {R : Type*} [Ring R] (M : ModuleCat.{u} R)

/-- For a finitely generated source, the comparison from the filtered colimit of the Hom
groups to the Hom group into the colimit is injective. -/
theorem mono_colimit_post_preadditiveCoyoneda_of_finite [Module.Finite R M]
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ ModuleCat.{u} R) :
    Mono (colimit.post F (preadditiveCoyoneda.obj (op M))) := by
  let H := preadditiveCoyoneda.obj (op M)
  apply (AddCommGrpCat.mono_iff_injective _).2
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  obtain ⟨j, (f : M ⟶ F.obj j), rfl⟩ := Concrete.colimit_exists_rep (F ⋙ H) z
  have hf : f ≫ colimit.ι F j = 0 :=
    (ConcreteCategory.congr_hom (colimit.ι_post F H j) f).symm.trans hz
  obtain ⟨k, t, hft⟩ := (colimit.isColimit F).exists_comp_map_eq_zero_of_finite hf
  rw [← colimit.w (F ⋙ H) t]
  exact (congrArg (fun g : M ⟶ F.obj k ↦ colimit.ι (F ⋙ H) k g) hft).trans (map_zero _)

/-- Brown's zero-colimit criterion. A module is finitely generated if and only if
`Hom(M, −)` takes every directed system with zero colimit to a system with zero colimit. -/
theorem finite_iff_isZero_colimit_preadditiveCoyoneda :
    Module.Finite R M ↔ ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J]
      (F : J ⥤ ModuleCat.{u} R), IsZero (colimit F) →
        IsZero (colimit (F ⋙ preadditiveCoyoneda.obj (op M))) := by
  constructor
  · intro _ J _ _ _ F hF
    have := M.mono_colimit_post_preadditiveCoyoneda_of_finite F
    exact IsZero.of_mono (colimit.post F (preadditiveCoyoneda.obj (op M)))
      ((preadditiveCoyoneda.obj (op M)).map_isZero hF)
  · intro h
    classical
    let S (s : Finset M) := Submodule.span R (s : Set M)
    let Q : Finset M ⥤ ModuleCat.{u} R :=
      { obj s := of R (M ⧸ S s)
        map f := ofHom (Submodule.factor (Submodule.span_mono f.le))
        map_id s := by ext; rfl
        map_comp f g := by ext; rfl }
    -- Every quotient class dies after adjoining its representative to the finite subset.
    have hQ : IsZero (colimit Q) := by
      apply TauCeti.ModuleCat.isZero_of_isColimit_of_forall_exists_apply_eq_zero _
        (colimit.isColimit Q)
      intro s y
      obtain ⟨x, rfl⟩ := (S s).mkQ_surjective y
      refine ⟨insert x s, homOfLE (Finset.subset_insert x s), ?_⟩
      exact (Submodule.Quotient.mk_eq_zero (S (insert x s))).mpr
        (Submodule.subset_span (Finset.mem_insert_self x s))
    let D := Q ⋙ preadditiveCoyoneda.obj (op M)
    have hD : Subsingleton ↑(colimit D) := AddCommGrpCat.isZero_iff_subsingleton.mp (h _ Q hQ)
    -- The entire projection must therefore die at a single finite stage.
    let π : M ⟶ Q.obj ∅ := ofHom (S ∅).mkQ
    obtain ⟨s, t, _, ht⟩ := Concrete.colimit_exists_of_rep_eq D (i := ∅) (j := ∅) π 0
      (hD.elim _ _)
    have hz : (S s).mkQ = 0 := by
      have hπ : π ≫ Q.map t = 0 := ht.trans (map_zero _)
      exact (Submodule.factor_comp_mk (Submodule.span_mono t.le)).symm.trans (congrArg Hom.hom hπ)
    exact ⟨s, (Submodule.ker_mkQ (S s)).symm.trans (by rw [hz, LinearMap.ker_zero])⟩

/-- A module is finitely generated if and only if the Hom comparison is injective for
every directed system of modules. -/
theorem finite_iff_mono_colimit_post_preadditiveCoyoneda :
    Module.Finite R M ↔ ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J]
      (F : J ⥤ ModuleCat.{u} R), Mono (colimit.post F (preadditiveCoyoneda.obj (op M))) := by
  refine ⟨fun _ _ _ _ _ F ↦ M.mono_colimit_post_preadditiveCoyoneda_of_finite F, fun h ↦ ?_⟩
  apply M.finite_iff_isZero_colimit_preadditiveCoyoneda.mpr
  intro J _ _ _ F hF
  have := h J F
  exact IsZero.of_mono (colimit.post F (preadditiveCoyoneda.obj (op M)))
    ((preadditiveCoyoneda.obj (op M)).map_isZero hF)

end ModuleCat
