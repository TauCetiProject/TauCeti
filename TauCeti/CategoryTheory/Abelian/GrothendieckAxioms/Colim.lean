/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Preadditive.FunctorCategory

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Logic.Equiv.List
import TauCeti.CategoryTheory.Filtered.Countable

/-!
# Exact sequential colimits

In an abelian category in which colimits indexed by `ℕ` are exact, a morphism out of the colimit
of a sequence is a monomorphism as soon as, at every stage, the next transition map kills
everything that the induced morphism from that stage kills
(`CategoryTheory.Limits.IsColimit.mono_of_comp_map_succ_eq_zero`). The kernels of the stages
then form a sequence with zero transitions, whose colimit vanishes, and exactness identifies
that colimit with the kernel of the morphism. This criterion detects injectivity on homology
for complexes built by successively killing homology classes, such as K-flat resolutions
obtained by attaching cells.

More generally, for colimits indexed by a connected category `J`, exactness lets kernels be
compared stage by stage: if, at every stage, the kernel of the restriction of a morphism `f` out of
the colimit is killed by the restriction of a morphism `g`, then the kernel of `f` is killed by `g`
(`CategoryTheory.Limits.IsColimit.comp_eq_zero_of_comp_eq_zero`). For the colimit of an increasing
union of subobjects, this is the distributivity of a meet over the union that defines Grothendieck's
axiom AB5.

Exactness of sequential colimits also implies exactness of countable coproducts, one index type at
a time (`CategoryTheory.hasExactColimitsOfShape_discrete_of_nat`), and of colimits indexed by a
countable filtered category such as `ℤᵒᵖ` (`CategoryTheory.hasExactColimitsOfShape_of_nat`).
-/

public section

namespace CategoryTheory

open Limits

/-- If colimits indexed by `ℕ` are exact, then so are coproducts indexed by a countable type `J`.
Unlike Mathlib's `CountableAB4.of_countableAB5`, this only assumes that coproducts indexed by `J`
exist, and it takes biproducts from the finite limits of a preadditive category. -/
theorem hasExactColimitsOfShape_discrete_of_nat (C : Type*) [Category* C] [Preadditive C]
    [HasFiniteLimits C] [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (J : Type*) [Countable J] [HasColimitsOfShape (Discrete J) C] :
    HasExactColimitsOfShape (Discrete J) C := by
  have : HasFiniteBiproducts C := .of_hasFiniteProducts
  have : HasColimitsOfShape (Finset (Discrete J)) C :=
    Functor.Final.hasColimitsOfShape_of_final
      (IsFiltered.sequentialFunctor (Finset (Discrete J)))
  have := hasExactColimitsOfShape_of_final C (IsFiltered.sequentialFunctor (Finset (Discrete J)))
  exact hasExactColimitsOfShape_discrete_of_hasExactColimitsOfShape_finset_discrete C J

/-- If colimits indexed by `ℕ` exist, so do colimits indexed by a countable filtered category `J`,
such as `ℤᵒᵖ`, along a final functor `ℕ ⥤ J` (`TauCeti.IsFiltered.exists_final_nat`). -/
theorem hasColimitsOfShape_of_nat (C : Type*) [Category* C] [HasColimitsOfShape ℕ C]
    (J : Type*) [Category* J] [CountableCategory J] [IsFiltered J] : HasColimitsOfShape J C :=
  have ⟨F, _⟩ := TauCeti.IsFiltered.exists_final_nat J
  Functor.Final.hasColimitsOfShape_of_final F

/-- If colimits indexed by `ℕ` are exact, so are colimits indexed by a countable filtered category
`J`, such as `ℤᵒᵖ`, along a final functor `ℕ ⥤ J` (`TauCeti.IsFiltered.exists_final_nat`). -/
theorem hasExactColimitsOfShape_of_nat (C : Type*) [Category* C] [HasFiniteLimits C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] (J : Type*) [Category* J]
    [CountableCategory J] [IsFiltered J] [HasColimitsOfShape J C] :
    HasExactColimitsOfShape J C :=
  have ⟨F, _⟩ := TauCeti.IsFiltered.exists_final_nat J
  hasExactColimitsOfShape_of_final C F

end CategoryTheory

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- In an abelian category in which sequential colimits are exact, a morphism `ψ` out of the
colimit of a sequence is a monomorphism when at every stage the next transition map kills
everything which the induced morphism from that stage kills. -/
theorem IsColimit.mono_of_comp_map_succ_eq_zero [HasColimitsOfShape ℕ C]
    [HasExactColimitsOfShape ℕ C] {F : ℕ ⥤ C} {c : Cocone F} (hc : IsColimit c) {T : C}
    (ψ : c.pt ⟶ T)
    (h : ∀ (k : ℕ) {X : C} (g : X ⟶ F.obj k), g ≫ c.ι.app k ≫ ψ = 0 →
      g ≫ F.map (homOfLE (k.le_add_right 1)) = 0) :
    Mono ψ := by
  let α : F ⟶ (CategoryTheory.Functor.const ℕ).obj T :=
    { app k := c.ι.app k ≫ ψ
      naturality _ _ _ := by simp }
  -- the kernels of the stages form a sequence with zero transitions, so its colimit is zero
  have hzero : IsZero (colimit (kernel α)) := by
    have hmap (k : ℕ) : (kernel α).map (homOfLE (k.le_add_right 1)) = 0 := by
      rw [← cancel_mono ((kernel.ι α).app (k + 1)), NatTrans.naturality, zero_comp]
      have hk := congr_app (kernel.condition α) k
      rw [NatTrans.comp_app, NatTrans.app_zero] at hk
      exact h k _ hk
    rw [IsZero.iff_id_eq_zero]
    refine colimit.hom_ext fun k ↦ ?_
    rw [← colimit.w (kernel α) (homOfLE (k.le_add_right 1)), hmap]
    simp
  -- `colim` preserves kernels, so `colim.map α` is a monomorphism
  have : Mono (colim.map α) :=
    Preadditive.mono_of_isZero_kernel _ (hzero.of_iso (PreservesKernel.iso colim α).symm)
  -- `colim.map α` is `ψ` followed by the inclusion of `T` into the colimit of the constant
  -- sequence
  have hfac : colim.map α = (IsColimit.coconePointUniqueUpToIso (colimit.isColimit F) hc).hom ≫
      ψ ≫ colimit.ι ((CategoryTheory.Functor.const ℕ).obj T) 0 := by
    refine colimit.hom_ext fun k ↦ ?_
    rw [colim_map, ι_colimMap,
      ← colimit.w ((CategoryTheory.Functor.const ℕ).obj T) (homOfLE (Nat.zero_le k))]
    have := IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F) hc k
    simp only [colimit.cocone_ι] at this
    simp [α, reassoc_of% this]
  rw [hfac] at this
  have : Mono (ψ ≫ colimit.ι ((CategoryTheory.Functor.const ℕ).obj T) 0) := by
    simpa using mono_comp
      (IsColimit.coconePointUniqueUpToIso (colimit.isColimit F) hc).inv
      ((IsColimit.coconePointUniqueUpToIso (colimit.isColimit F) hc).hom ≫
        ψ ≫ colimit.ι ((CategoryTheory.Functor.const ℕ).obj T) 0)
  exact mono_of_mono ψ (colimit.ι ((CategoryTheory.Functor.const ℕ).obj T) 0)

/-- Let colimits of shape `J` be exact, for a connected category `J`, and let `c` be a colimit
cocone. If, at every stage `j`, every morphism into `F.obj j` killed by the restriction
`c.ι.app j ≫ f` of a morphism `f` is killed by the restriction of a morphism `g`, then every
morphism into the colimit killed by `f` is killed by `g`. -/
theorem IsColimit.comp_eq_zero_of_comp_eq_zero {J : Type*} [Category* J] [IsConnected J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) {Z Z' : C} (f : c.pt ⟶ Z) (g : c.pt ⟶ Z')
    (h : ∀ j {W : C} (t : W ⟶ F.obj j), t ≫ c.ι.app j ≫ f = 0 → t ≫ c.ι.app j ≫ g = 0)
    {W : C} (t : W ⟶ c.pt) (ht : t ≫ f = 0) : t ≫ g = 0 := by
  let β : F ⟶ (Functor.const J).obj Z :=
    { app j := c.ι.app j ≫ f
      naturality _ _ _ := by simp }
  -- the colimit of the kernels of the stages maps onto the kernel of `f`
  have hS := colim.exact_mapShortComplex (S := ShortComplex.mk (kernel.ι β) β (kernel.condition β))
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel β)) (colimit.isColimit _) hc
    (isColimitConstCocone J Z)
    (colimit.desc _ (Cocone.mk c.pt (kernel.ι β ≫ c.ι))) f (fun j ↦ by simp)
    (fun j ↦ by simp [β])
  obtain ⟨A, π, _, x, hx⟩ := hS.exact_up_to_refinements t ht
  have hzero : colimit.desc _ (Cocone.mk c.pt (kernel.ι β ≫ c.ι)) ≫ g = 0 := by
    refine colimit.hom_ext fun j ↦ ?_
    have hj := congr_app (kernel.condition β) j
    rw [NatTrans.comp_app, NatTrans.app_zero] at hj
    rw [colimit.ι_desc_assoc, comp_zero, NatTrans.comp_app, Category.assoc]
    exact h j _ (by simpa [β] using hj)
  -- `hx` is stated in the objects of the short complex of colimits; restate it in those of `c`
  have hx' : π ≫ t = (show A ⟶ colimit (kernel β) from x) ≫
      colimit.desc _ (Cocone.mk c.pt (kernel.ι β ≫ c.ι)) := hx
  rw [← cancel_epi π, comp_zero, ← Category.assoc, hx', Category.assoc, hzero, comp_zero]

end CategoryTheory.Limits
