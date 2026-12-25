/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Maps into coproducts of module-valued functors

A vector in an evaluated coproduct is fixed by a finite sum of the projections back onto
summands. Consequently a composite through such a coproduct vanishes if it vanishes through
each summand separately. This allows matrix calculations with infinite coproducts without
requiring a natural transformation into the coproduct to have finite support.

Pointwise finite support suffices to assemble a family of maps into a single map to the
coproduct. In particular, pairwise orthogonal retracts of a pointwise Noetherian functor
split off simultaneously, even when there are infinitely many retracts.
-/

public section

open CategoryTheory Limits

universe u v w

namespace CategoryTheory.Limits.Sigma

variable {C : Type*} [Category* C] {R : Type u} [Ring R] {ι : Type v} [DecidableEq ι]
  (F : ι → C ⥤ ModuleCat.{max v w} R)

/-- Every vector in an evaluated coproduct of module-valued functors is the sum of finitely
many of its components. -/
theorem exists_sum_π_ι_app_eq (c : C) (x : (∐ F).obj c) :
    ∃ s : Finset ι, ((∑ i ∈ s, Sigma.π F i ≫ Sigma.ι F i).app c).hom x = x := by
  classical
  let M := fun i ↦ (F i).obj c
  let e := sigmaObjIso F c ≪≫ ModuleCat.coprodIsoDirectSum M
  obtain ⟨y, rfl⟩ := e.symm.toLinearEquiv.surjective x
  let z : DirectSum ι (fun i ↦ M i) := y
  refine ⟨z.support, ?_⟩
  have hy : y = ∑ i ∈ z.support, DirectSum.lof R ι (fun i ↦ M i) i (z i) :=
    (DirectSum.sum_support_of z).symm
  rw [hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := NatTrans.congr_app (Sigma.ι_comp_sum_π_comp_ι F hi) c
  have he : e.symm.toLinearEquiv (DirectSum.lof R ι (fun j ↦ M j) i (z i)) =
      (Sigma.ι F i).app c (z i) := by
    rw [Iso.toLinearEquiv_apply, Iso.symm_hom, Iso.trans_inv, ModuleCat.comp_apply,
      ModuleCat.lof_coprodIsoDirectSum_inv_apply, ← ModuleCat.comp_apply,
      ι_comp_sigmaObjIso_inv]
  rw [he]
  exact ConcreteCategory.congr_hom h (z i)

/-- A composite through a coproduct of module-valued functors vanishes if every term
obtained by projecting onto a single summand and reinserting it vanishes. -/
theorem comp_eq_zero_of_components {X Y : C ⥤ ModuleCat.{max v w} R}
    (f : X ⟶ ∐ F) (g : ∐ F ⟶ Y)
    (h : ∀ i, f ≫ Sigma.π F i ≫ Sigma.ι F i ≫ g = 0) :
    f ≫ g = 0 := by
  ext c x
  obtain ⟨s, hs⟩ := exists_sum_π_ι_app_eq F c ((f.app c).hom x)
  have hz : f ≫ (∑ i ∈ s, Sigma.π F i ≫ Sigma.ι F i) ≫ g = 0 := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, h, Finset.sum_const_zero]
  simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, hs] using
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hz c)) x

/-- The projections of a coproduct of module-valued functors are jointly monic, even for
an infinite family. -/
theorem hom_ext_of_π {X : C ⥤ ModuleCat.{max v w} R} (f g : X ⟶ ∐ F)
    (h : ∀ i, f ≫ Sigma.π F i = g ≫ Sigma.π F i) : f = g := by
  rw [← sub_eq_zero, ← Category.comp_id (_ - _)]
  refine comp_eq_zero_of_components F _ _ fun i ↦ ?_
  rw [← Category.assoc, Preadditive.sub_comp, h, sub_self, zero_comp]

omit [DecidableEq ι] in
/-- If the coproduct at `c` is finitely generated, only finitely many summands are nonzero
at `c`. -/
theorem finite_setOf_not_isZero_app (c : C) [h : Module.Finite R ((∐ F).obj c)] :
    {i | ¬ IsZero ((F i).obj c)}.Finite := by
  classical
  let M (i : ι) := (F i).obj c
  let e := sigmaObjIso F c ≪≫ ModuleCat.coprodIsoDirectSum M
  simpa only [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] using
    TauCeti.DirectSum.finite_setOf_nontrivial_of_finite (fun i ↦ ↥(M i)) (h.equiv e.toLinearEquiv)

/-- Pairwise orthogonal retracts of a pointwise Noetherian module-valued functor form a
simultaneous retract: the coproduct inclusion has a left inverse with the given components. -/
theorem exists_retraction_of_orthogonal {X : C ⥤ ModuleCat.{max v w} R}
    (hX : ∀ c, IsNoetherian R (X.obj c))
    (r : ∀ i, Retract (F i) X) (h : Pairwise fun i j ↦ (r i).i ≫ (r j).r = 0) :
    ∃ q : X ⟶ ∐ F, Sigma.desc (fun i ↦ (r i).i) ≫ q = 𝟙 _ ∧ ∀ i, q ≫ Sigma.π F i = (r i).r := by
  classical
  let a := Sigma.desc fun i ↦ (r i).i
  have comp (i : ι) : a ≫ (r i).r = Sigma.π F i := by
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    by_cases hj : j = i
    · subst j; simp [a]
    · simp [a, h hj, Sigma.ι_π_of_ne F hj]
  have hmono : Mono a := by
    constructor
    intro Y f g hfg
    refine hom_ext_of_π F _ _ fun i ↦ ?_
    rw [← comp, ← Category.assoc, ← Category.assoc, hfg]
  have fin (c : C) : {i | (r i).r.app c ≠ 0}.Finite := by
    have := hX c
    have hfin := Module.Finite.of_injective (a.app c).hom
      ((ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app a).mp hmono c))
    exact (finite_setOf_not_isZero_app F c).subset fun i hi hz ↦ hi (hz.eq_of_tgt _ _)
  obtain ⟨q, hq⟩ := exists_lift_of_finite_support F (fun i ↦ (r i).r) fin
  refine ⟨q, hom_ext_of_π F _ _ fun i ↦ ?_, hq⟩
  rw [Category.assoc, hq, Category.id_comp]
  exact comp i

end CategoryTheory.Limits.Sigma
