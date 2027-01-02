/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Detecting natural transformations at a generator

Finite copowers detect natural transformations out of a functor that preserves finite
coproducts and takes the chosen covers to epimorphisms. Evaluation at the generator is then
injective, and over a linear target it is an injective linear map, which transports finiteness
and bounds the rank of the space of natural transformations.

## Main results

* `TauCeti.natTrans_app_injective_of_finite_copower_cover` and
  `TauCeti.natTrans_app_injective_of_epi_finite_copower_cover`: the two cover interfaces.
* `TauCeti.natTrans_finite_of_finite_copower_cover` and
  `TauCeti.natTrans_finrank_le_of_finite_copower_cover`: the linear consequences.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Definitions 1.8.5, 1.8.6 and 7.12.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {M N : Type*} [Category* M] [Category* N] [HasFiniteCoproducts M]
  {F G : M ⥤ N} [PreservesFiniteCoproducts F]

/-- Evaluation at `P` is injective when every source object has a finite copower cover
whose image under `F` is an epimorphism. The index type can be empty. -/
theorem natTrans_app_injective_of_finite_copower_cover (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi (F.map p)) :
    Function.Injective (fun τ : F ⟶ G => τ.app P) := by
  intro α β h
  dsimp only at h
  ext X
  obtain ⟨n, p, hp⟩ := covers X
  let _ := hp
  apply (cancel_epi (F.map p)).mp
  rw [α.naturality, β.naturality]
  congr 1
  apply (isColimitOfPreserves F (coproductIsCoproduct (fun _ : Fin n => P))).hom_ext
  intro j
  -- Reduce the mapped cocone leg to `F.map (Sigma.ι _ j.as)`, including in the implicit
  -- source and target objects, so that naturality applies.
  dsimp only [Functor.mapCocone_ι_app, Cofan.mk_ι_app, Cofan.mk_pt, Discrete.functor_obj_eq_as]
  rw [α.naturality, β.naturality, h]

/-- Epimorphic finite copower covers suffice when `F` preserves epimorphisms. -/
theorem natTrans_app_injective_of_epi_finite_copower_cover [F.PreservesEpimorphisms] (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi p) :
    Function.Injective (fun τ : F ⟶ G => τ.app P) := by
  apply natTrans_app_injective_of_finite_copower_cover P
  intro X
  obtain ⟨n, p, hp⟩ := covers X
  let _ := hp
  exact ⟨n, p, inferInstance⟩

variable {k : Type*} [Semiring k] [Preadditive N] [Linear k N]

/-- A Noetherian Hom space at a generator makes the space of natural transformations detected
by evaluation there a finite module. -/
theorem natTrans_finite_of_finite_copower_cover (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi (F.map p))
    [IsNoetherian k (F.obj P ⟶ G.obj P)] :
    Module.Finite k (F ⟶ G) :=
  Module.Finite.of_injective (NatTrans.appLinearMap (R := k) P)
    (natTrans_app_injective_of_finite_copower_cover P covers)

/-- The rank of the space of natural transformations is at most the rank of the Hom space at a
generator whose finite copower covers are sent to epimorphisms. -/
theorem natTrans_finrank_le_of_finite_copower_cover [StrongRankCondition k] (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi (F.map p))
    [Module.Finite k (F.obj P ⟶ G.obj P)] :
    Module.finrank k (F ⟶ G) ≤ Module.finrank k (F.obj P ⟶ G.obj P) :=
  LinearMap.finrank_le_finrank_of_injective (f := NatTrans.appLinearMap (R := k) P)
    (natTrans_app_injective_of_finite_copower_cover P covers)

end TauCeti
