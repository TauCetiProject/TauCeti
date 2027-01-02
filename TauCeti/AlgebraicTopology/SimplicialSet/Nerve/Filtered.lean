/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteFactorization
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Weak contractibility of filtered and cofiltered nerves

A finite simplicial diagram in a filtered category factors through an over category.
It suffices to choose a cocone compatible with the finitely many edges of the diagram,
even though the homotopy category of its indexing simplicial set may be infinite.
The over category has a terminal object, so its nerve is weakly contractible.
-/

open CategoryTheory SSet.HomotopyCategory
open scoped Simplicial

universe u v

namespace SSet

/-- A functor from the homotopy category of a simplicial set with finitely many edges
to a filtered category admits a cocone. Degenerate edges account for all vertices. -/
public theorem HomotopyCategory.cocone_nonempty_of_finite {K : SSet.{u}}
    [Finite (K _⦋1⦌)]
    {C : Type*} [Category* C] [IsFiltered C] (F : K.HomotopyCategory ⥤ C) :
    Nonempty (Limits.Cocone F) := by
  classical
  have : Finite (K _⦋0⦌) := Finite.of_injective (K.σ 0)
    (Function.LeftInverse.injective (g := K.δ 0) (K.δ_comp_σ_self_apply 0))
  let : Fintype (K _⦋0⦌) := Fintype.ofFinite _
  let : Fintype (K _⦋1⦌) := Fintype.ofFinite _
  let O := Finset.univ.image fun x : K _⦋0⦌ ↦ F.obj (mk x)
  have m (x : K.HomotopyCategory) : F.obj x ∈ O :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (objEquiv x))
  let A {x y : K _⦋0⦌} (e : Edge x y) :
      Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y :=
    ⟨_, _, m (mk x), m (mk y), F.map (homMk e)⟩
  let H := Finset.univ.image fun s : K _⦋1⦌ ↦ A (Edge.mk' s)
  obtain ⟨z, p, hp⟩ := IsFiltered.sup_exists O H
  refine ⟨⟨z, fun x ↦ p (m x), ?_⟩⟩
  intro x y f
  refine Eq.trans ?_ (Category.comp_id (p (m x))).symm
  induction f using hom_rec with
  | homMk e =>
    apply hp
    change A e ∈ H
    have h : A e = A (Edge.mk' e.edge) := by
      obtain ⟨s, rfl, rfl⟩ := e
      rfl
    exact h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ e.edge)
  | comp f g hf hg => rw [F.map_comp, Category.assoc, hg, hf]

private theorem weaklyContractible_nerve_of_small (C : Type u) [SmallCategory C]
    [IsFiltered C] : IsWeaklyContractible (nerve C) := by
  refine isWeaklyContractible_iff_forall_finite_exists_comp_eq.2 fun K _ f ↦ ?_
  let F := (nerveAdjunction.homEquiv K (Cat.of C)).symm f
  obtain ⟨c⟩ := cocone_nonempty_of_finite (C := C) (K := K) F.toFunctor
  let G : hoFunctor.obj K ⟶ Cat.of (Over c.pt) := (Over.lift F.toFunctor c.ι).toCatHom
  let P := (Over.forget c.pt).toCatHom
  refine ⟨nerve (Over c.pt), Over.mkIdTerminal.isWeaklyContractible_nerve,
    nerveAdjunction.homEquiv K _ G, nerveFunctor.map P, ?_⟩
  refine (nerveAdjunction.homEquiv_naturality_right G P).symm.trans ?_
  exact (nerveAdjunction.homEquiv K (Cat.of C)).apply_symm_apply f

/-- The nerve of any filtered category is weakly contractible. -/
public theorem isWeaklyContractible_nerve_of_isFiltered (C : Type u) [Category.{v} C]
    [IsFiltered C] : IsWeaklyContractible (nerve C) := by
  have := weaklyContractible_nerve_of_small (AsSmall.{0} C)
  exact IsWeaklyContractible.of_iso (nerve.asSmallZeroIso C)

/-- The nerve of any cofiltered category is weakly contractible. -/
public theorem isWeaklyContractible_nerve_of_isCofiltered (C : Type u) [Category.{v} C]
    [IsCofiltered C] : IsWeaklyContractible (nerve C) := by
  have := isWeaklyContractible_nerve_of_isFiltered Cᵒᵖ
  exact (isWeaklyContractible_op_iff _).1 (IsWeaklyContractible.of_iso (nerve.opIso C))

end SSet
