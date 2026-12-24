/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic

import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.Weight.PointsAction
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Mixed points of diagonalizable groups and split tori

Let `X` be a commutative group and `D(X)` the diagonalizable group over a field `k` with character
group `X` and coordinate ring `k[X]`. The eigenvalues of a point `g` of `D(X)` on the
finite-dimensional representations of `D(X)` are the values `x(g)` of the characters `x ∈ X`. So `g`
is mixed relative to `q` (`TauCeti.HopfAlgebra.IsMixedPoint`) exactly when every `x(g)` is a Weil
`q`-number of some integer weight.

For the split torus with coordinates indexed by a finite set `σ`, and `q > 1`, it suffices that the
coordinates of `g` are Weil `q`-numbers, because the Weil `q`-numbers of integer weight form a
group.

## Main results

* `TauCeti.DiagonalizableGroup.isMixedPoint_iff`: a point of `D(X)` is mixed exactly when the values
  of all characters at it are Weil `q`-numbers of integer weights.
* `TauCeti.SplitTorus.isMixedPoint_iff`: for a split torus it suffices to test the coordinates.

## References

* D. Ciubotaru, M. Harris, *Geometric local parameters and the purity of discrete series*,
  §2.3, Definition 2.5.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.12.
-/

public section

open WithConv TauCeti.HopfAlgebra
open scoped TensorProduct

namespace TauCeti

universe u v w

variable {k : Type u} {K : Type w} [Field k] [Field K] [Algebra k K] [Algebra ℚ K] {q : ℝ}

/-- **Mixed points of a diagonalizable group.** A point `g` of `D(X)` is mixed relative to `q`
exactly when the value at `g` of every character `x ∈ X` is a Weil `q`-number of some integer
weight. -/
theorem DiagonalizableGroup.isMixedPoint_iff {X : Type v} [CommGroup X]
    {g : WithConv (MonoidAlgebra k X →ₐ[k] K)} :
    IsMixedPoint q g ↔ ∀ x : X, ∃ n : ℤ, IsWeilNumber q n (pointsMulEquiv g x : K) := by
  constructor
  · intro hg x
    -- The value `x(g)` is an eigenvalue of `g` on a subrepresentation of the regular one.
    obtain ⟨N, _, hN⟩ := Comodule.exists_hasEigenvalue_endOfPoint_liftEquiv g.ofConv
      (groupLikeBaseChange (MonoidAlgebra.groupLikeOf k X x))
    refine (hg.isMixed_endOfPoint N).exists_isWeilNumber_of_mem_aroots ?_
    rw [LinearMap.mem_aroots_charpoly_iff, Polynomial.coe_aeval_eq_eval, ← Polynomial.IsRoot.def,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    simpa using hN
  · intro hg
    refine isMixedPoint_def.mpr fun M _ _ _ _ ↦ ?_
    rw [← Comodule.isMixed_endOfPoint_comp_iff (IsScalarTower.toAlgHom k K (AlgebraicClosure K)),
      isMixed_iff_forall_hasEigenvalue]
    intro α hα
    -- The group-like elements of `K ⊗[k] k[X]` are the `1 ⊗ x` for `x ∈ X`, and they span it.
    have hk : Submodule.span k (Set.range (GroupLike.val (R := k) (A := MonoidAlgebra k X))) = ⊤ :=
      Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
        (MonoidAlgebra.groupLikeSetSpan_eq_top k X)
    have hK : Submodule.span K
        (Set.range (GroupLike.val (R := K) (A := K ⊗[k] MonoidAlgebra k X))) = ⊤ := by
      refine eq_top_iff.mpr ((span_one_tmul_eq_top hk).ge.trans (Submodule.span_mono ?_))
      rintro _ ⟨γ, rfl⟩
      exact ⟨groupLikeBaseChange γ, val_groupLikeBaseChange γ⟩
    obtain ⟨ψ, rfl⟩ :=
      Comodule.exists_algebraMap_liftEquiv_eq_of_hasEigenvalue_endOfPoint hK g.ofConv hα
    obtain ⟨γ, rfl⟩ := (groupLikeBaseChangeEquiv hk).surjective ψ
    obtain ⟨x, rfl⟩ := (MonoidAlgebra.groupLikeEquiv k (H := X)).symm.surjective γ
    simpa [isWeilNumber_map_iff] using hg x

/-- **Mixed points of a split torus.** For `q > 1`, a point of the split torus with coordinates
indexed by a finite set is mixed relative to `q` exactly when each of its coordinates is a Weil
`q`-number of some integer weight. -/
theorem SplitTorus.isMixedPoint_iff {σ : Type v} (hq : 1 < q)
    {g : WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] K)} :
    IsMixedPoint q g ↔ ∀ i, ∃ n : ℤ, IsWeilNumber q n (pointsMulEquiv g i : K) := by
  rw [DiagonalizableGroup.isMixedPoint_iff]
  refine ⟨fun h i ↦ ?_, fun h x ↦ ?_⟩
  · simpa [pointsMulEquiv_eq_freeAbelianCharEquiv] using h (.ofAdd (.single i 1))
  · refine exists_isWeilNumber_of_mem_closure (S := Set.range (pointsMulEquiv g)) hq
      (Set.forall_mem_range.mpr h) (u := DiagonalizableGroup.pointsMulEquiv g x) ?_
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [← freeAbelianCharEquiv.symm_apply_apply (DiagonalizableGroup.pointsMulEquiv g),
      freeAbelianCharEquiv_symm_apply_ofAdd, ← pointsMulEquiv_eq_freeAbelianCharEquiv]
    exact prod_mem fun i _ ↦ zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _

end TauCeti
