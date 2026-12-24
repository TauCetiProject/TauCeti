/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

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

* `TauCeti.IsSplitSimpleFamily.splitK0Basis_repr_of`: the coordinates of the class of an object.
-/

public section

open CategoryTheory Limits

namespace TauCeti.IsSplitSimpleFamily

universe w v u t

variable {R : Type w} [CommSemiring R] [StrongRankCondition R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable [HasBinaryBiproducts C] [EssentiallySmall.{t} C] {ι : Type*} {S : ι → C}

/-- The rank of the module of morphisms from the `i`-th member of the family, as a homomorphism on
split `K₀`. -/
private noncomputable def finrankHom (hS : IsSplitSimpleFamily R S) (i : ι) :
    SplitK0.{t} C →+ ℤ :=
  SplitK0.lift
    { obj X := Module.finrank R (S i ⟶ X)
      map_iso _ _ e := by rw [(Linear.homCongr R (Iso.refl _) e).finrank_eq]
      map_biprod X Y := by
        obtain ⟨_, _⟩ := hS.free_finite_hom i X
        obtain ⟨_, _⟩ := hS.free_finite_hom i Y
        rw [finrank_homTo_biprod, Nat.cast_add] }

private theorem finrankHom_of (hS : IsSplitSimpleFamily R S) (i : ι) (X : C) :
    hS.finrankHom i (SplitK0.of X : SplitK0.{t} C) = Module.finrank R (S i ⟶ X) :=
  SplitK0.lift_of _ X

private theorem linearIndependent_of (hS : IsSplitSimpleFamily R S) :
    LinearIndependent ℤ fun i ↦ (SplitK0.of (S i) : SplitK0.{t} C) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
  have h := congrArg (hS.finrankHom i) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [finrankHom_of, hS.finrank_hom_self] using h
  · intro j _ hj
    rw [map_zsmul, finrankHom_of, hS.finrank_hom_of_ne hj.symm, Nat.cast_zero, smul_zero]
  · exact fun h ↦ absurd hi h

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
  have h : FunLike.evalLinearMap ℤ (ι →₀ ℤ) i ∘ₗ hS.splitK0Basis.repr.toLinearMap =
      (hS.finrankHom i).toIntLinearMap := by
    refine hS.splitK0Basis.ext fun j ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self,
      FunLike.evalLinearMap_apply, AddMonoidHom.coe_toIntLinearMap, splitK0Basis_apply,
      finrankHom_of]
    obtain rfl | hij := eq_or_ne i j
    · rw [Finsupp.single_eq_same, hS.finrank_hom_self, Nat.cast_one]
    · rw [Finsupp.single_eq_of_ne hij, hS.finrank_hom_of_ne hij, Nat.cast_zero]
  exact (LinearMap.congr_fun h _).trans (hS.finrankHom_of i X)

end TauCeti.IsSplitSimpleFamily
