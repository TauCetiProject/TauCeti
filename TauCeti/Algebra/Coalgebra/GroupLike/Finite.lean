/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut

/-!
# Finiteness of group-like elements

Group-like elements in a finite torsion-free coalgebra over a domain form a finite type,
since they are linearly independent.

Let `L` be a domain over a commutative ring `K`, for instance a field extension, not necessarily
algebraic, and let `A` be a coalgebra over `K` such that `L ⊗[K] A` is torsion-free. The
automorphisms of `L` over `K` act on the group-like elements of `L ⊗[K] A`, and every orbit is
finite (`TauCeti.ScalarAut.finite_orbit_groupLike`). Indeed, a group-like element lies in the image
of `L ⊗[K] N` for a finitely generated submodule `N` of `A`. So does its orbit, and distinct
group-like elements are linearly independent. For the coordinate ring of an affine group `G` over
`K` this says that the characters of `G` over `L` have finite orbits.
-/

public section

open scoped TensorProduct

namespace GroupLike

/-- A finite torsion-free coalgebra over a domain has finitely many group-like elements. -/
instance finite {R A : Type*} [CommRing R] [IsDomain R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] [Module.IsTorsionFree R A] [Module.Finite R A] : Finite (GroupLike R A) :=
  (linearIndep_groupLikeVal (R := R) (A := A)).finite

end GroupLike

namespace TauCeti.ScalarAut

variable {K L A : Type*} [CommRing K] [CommRing L] [IsDomain L] [Algebra K L] [AddCommGroup A]
  [Module K A] [Coalgebra K A] [Module.IsTorsionFree L (L ⊗[K] A)]

/-- **Finite orbits on group-like elements.** Let `L` be a domain over `K` and `A` a coalgebra over
`K` such that `L ⊗[K] A` is torsion-free over `L`. The orbit of a group-like element of `L ⊗[K] A`
under the automorphisms of `L` over `K` is finite. -/
theorem finite_orbit_groupLike (x : GroupLike L (L ⊗[K] A)) :
    (MulAction.orbit (L ≃ₐ[K] L) x).Finite := by
  obtain ⟨N, _, hN⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite _
    (Set.finite_singleton x.val)
  obtain ⟨y, hy⟩ := hN rfl
  -- The orbit of `x` lies in `L ⊗[K] N`.
  have hmem (z : MulAction.orbit (L ≃ₐ[K] L) x) :
      z.val.val ∈ LinearMap.range (N.subtype.baseChange L) := by
    obtain ⟨_, σ, rfl⟩ := z
    refine ⟨σ • y, ?_⟩
    rw [map_smul_eq_of_forall_one_tmul σ _ (semilinearMap σ) (fun a ↦ by
      rw [LinearMap.baseChange_tmul, semilinearMap_apply, smul_tmul, map_one]), semilinearMap_apply]
    exact (congrArg (σ • ·) hy).trans (val_smul σ x).symm
  have hli : LinearIndependent L fun z : MulAction.orbit (L ≃ₐ[K] L) x ↦
      (⟨z.val.val, hmem z⟩ : LinearMap.range (N.subtype.baseChange L)) :=
    .of_comp (Submodule.subtype _) (linearIndep_groupLikeVal.comp _ Subtype.val_injective)
  exact Set.finite_coe_iff.mp hli.finite

end TauCeti.ScalarAut
