/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
import TauCeti.CategoryTheory.GrothendieckGroup.Split.HomFinrank

/-!
# The classes of a split simple family are a basis of split `K₀`

Let `S : ι → C` be a split simple family over a commutative semiring `R` which satisfies the strong
rank condition, for instance a nontrivial commutative ring (`TauCeti.IsSplitSimpleFamily`). Every
object of `C` is a finite direct sum of members of the family, and the number of summands `S i` in
`X` is the rank of `S i ⟶ X`. So the classes of the `S i` are a `ℤ`-basis of `TauCeti.SplitK0 C`,
and the coordinates of the class of `X` are the ranks of the modules `S i ⟶ X`.

If `C` is a finite semisimple abelian category, then `TauCeti.SplitK0.simpleBasis` is the basis
given by chosen representatives of all simple classes, without a linear structure on `C`.

## Main definitions

* `TauCeti.IsSplitSimpleFamily.splitK0Basis`: the basis.

## Main results

* `TauCeti.IsSplitSimpleFamily.splitK0Basis_repr_of`: the coordinates of the class of an object, as
  ranks of `S i ⟶ X`; `TauCeti.IsSplitSimpleFamily.splitK0Basis_repr_of'` gives them as ranks of
  `X ⟶ S i`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.IsSplitSimpleFamily

universe w v u t

variable {R : Type w} [CommSemiring R] [StrongRankCondition R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable [HasBinaryBiproducts C] [EssentiallySmall.{t} C] {ι : Type*} {S : ι → C}

private theorem linearIndependent_of (hS : IsSplitSimpleFamily R S) :
    LinearIndependent ℤ fun i ↦ (SplitK0.of (S i) : SplitK0.{t} C) :=
  have hfree i X := (hS.free_finite_hom i X).1
  have hfin i X := (hS.free_finite_hom i X).2
  .of_pairwise_dual_eq_zero_one _ (fun i ↦ (SplitK0.homFinrank R (S i)).toIntLinearMap)
    (fun i j hij ↦ by simp [hS.finrank_hom_of_ne hij]) fun i ↦ by simp [hS.finrank_hom_self]

omit [StrongRankCondition R] in
private theorem top_le_span_of (hS : IsSplitSimpleFamily R S) :
    ⊤ ≤ Submodule.span ℤ (Set.range fun i ↦ (SplitK0.of (S i) : SplitK0.{t} C)) := by
  rintro x -
  induction x using SplitK0.induction_on with
  | zero => exact zero_mem _
  | of X =>
    obtain ⟨κ, _, f, ⟨e⟩⟩ := hS.exists_iso_biproduct X
    rw [SplitK0.of_congr e, SplitK0.of_biproduct]
    exact sum_mem fun k _ ↦ Submodule.subset_span ⟨f k, rfl⟩
  | add a b ha hb => exact add_mem ha hb
  | neg a ha => exact neg_mem ha

/-- **The classes of the members of a split simple family are a `ℤ`-basis of split `K₀`.** -/
noncomputable def splitK0Basis (hS : IsSplitSimpleFamily R S) :
    Module.Basis ι ℤ (SplitK0.{t} C) :=
  .mk hS.linearIndependent_of hS.top_le_span_of

/-- The `i`-th vector of the basis is the class of the `i`-th member of the family. -/
@[simp]
theorem splitK0Basis_apply (hS : IsSplitSimpleFamily R S) (i : ι) :
    hS.splitK0Basis i = (SplitK0.of (S i) : SplitK0.{t} C) :=
  Module.Basis.mk_apply _ _ i

/-- The `i`-th coordinate of the class of `X` is the rank of the module of morphisms from the
`i`-th member of the family to `X`. -/
@[simp]
theorem splitK0Basis_repr_of (hS : IsSplitSimpleFamily R S) (X : C) (i : ι) :
    hS.splitK0Basis.repr (SplitK0.of X : SplitK0.{t} C) i = Module.finrank R (S i ⟶ X) := by
  have hfree X := (hS.free_finite_hom i X).1
  have hfin X := (hS.free_finite_hom i X).2
  have h : hS.splitK0Basis.coord i = (SplitK0.homFinrank R (S i)).toIntLinearMap := by
    refine hS.splitK0Basis.ext fun j ↦ ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, splitK0Basis_apply,
      AddMonoidHom.coe_toIntLinearMap, SplitK0.homFinrank_of]
    obtain rfl | hij := eq_or_ne i j
    · rw [Finsupp.single_eq_same, hS.finrank_hom_self, Nat.cast_one]
    · rw [Finsupp.single_eq_of_ne hij, hS.finrank_hom_of_ne hij, Nat.cast_zero]
  exact (LinearMap.congr_fun h _).trans (SplitK0.homFinrank_of R (S i) X)

/-- The `i`-th coordinate of the class of `X` is also the rank of the module of morphisms from `X`
to the `i`-th member of the family. -/
theorem splitK0Basis_repr_of' (hS : IsSplitSimpleFamily R S) (X : C) (i : ι) :
    hS.splitK0Basis.repr (SplitK0.of X : SplitK0.{t} C) i = Module.finrank R (X ⟶ S i) := by
  obtain ⟨_, _, _, u, v, -⟩ := hS.exists_dual_bases i X
  rw [splitK0Basis_repr_of, Module.finrank_eq_card_basis u, Module.finrank_eq_card_basis v]

end TauCeti.IsSplitSimpleFamily
