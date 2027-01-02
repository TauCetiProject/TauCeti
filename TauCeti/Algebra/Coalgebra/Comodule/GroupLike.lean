/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Comodules with a group-like basis

A basis `b` of a module `M` together with a family `c` of group-like elements of a coalgebra `C`
determines a right `C`-comodule structure on `M`, namely the linear extension of

```text
b x ↦ b x ⊗ c x.
```

The comodule axioms hold entry by entry: coassociativity is `Δ(c x) = c x ⊗ c x` and the counit
law is `ε(c x) = 1`, which is exactly what group-likeness says. Its coefficient matrix in the
basis `b` is the diagonal matrix of the `c x`.

When `C = R[G]` is the coordinate Hopf algebra of a diagonalizable group `D(G)` and
`c x = single (wt x) 1` for a weight function `wt`, this is the representation of `D(G)` acting on
the `x`-th basis vector through the character `wt x`; the basis vectors then lie in the weight
submodules of `TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic`. This construction is
complementary to the weight decomposition proved there: that file splits a comodule into weight
spaces, while this one builds a comodule from a basis equipped with a prescribed weight function.

## Main declarations

* `TauCeti.Comodule.ofGroupLike`: the comodule structure with prescribed group-like eigenvalues
  on a basis.
* `TauCeti.Comodule.ofWeights`: its specialization to the coalgebra `R[G]` and the group-like
  elements `single (wt x) 1`, for a weight function `wt : η → G`. Here `G` may be any type.

## Main results

* `TauCeti.Comodule.coefficientMatrix_ofGroupLike`: the coefficient matrix of a group-like basis
  is diagonal.
* `TauCeti.Comodule.corestrict_eq_ofWeights`: corestriction along a coalgebra morphism to `R[G]`
  which makes the coefficient matrix in a finite basis diagonal, with entries `single (wt x) 1`, is
  the comodule with weights `wt`.
* `TauCeti.Comodule.basis_mem_weightSpace_ofWeights`: the `x`-th basis vector has weight `wt x`.
* `TauCeti.Comodule.mem_weightSpace_ofWeights_iff`: a vector has weight `g` exactly when every
  basis vector in its support has weight `g`.
* `TauCeti.Comodule.weightProj_ofWeights_eq`: for distinct weights, weight projection extracts
  the corresponding basis coordinate.
* `TauCeti.Comodule.weightProj_ofWeights_eq_repr_sum`, `weightProj_ofWeights_eq_sum` and
  `weightProj_ofWeights_pi_eq`: for repeated weights, weight projection keeps the coordinates of the
  given weight.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §12.c.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x

namespace Comodule

variable {R : Type u} {C : Type v} {M : Type w} {η : Type x}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M]

/-! ## The comodule attached to a group-like basis -/

/-- The right `C`-comodule structure on a free module which sends each basis vector `b x` to
`b x ⊗ c x`, for a prescribed family `c` of group-like elements of `C`.

Group-likeness of `c x` is exactly the pair of comodule axioms evaluated at `b x`. -/
@[instance_reducible] noncomputable def ofGroupLike (b : Module.Basis η R M) (c : η → C)
    (hc : ∀ x, IsGroupLikeElem R (c x)) : Comodule R C M where
  coact := b.constr R fun x => b x ⊗ₜ[R] c x
  coassoc := by
    refine b.ext fun x => ?_
    simp [Module.Basis.constr_basis, (hc x).comul_eq_tmul_self]
  lTensor_counit_comp_coact := by
    refine b.ext fun x => ?_
    simp [Module.Basis.constr_basis, (hc x).counit_eq_one]

/-- The coaction of `ofGroupLike` on a basis vector. -/
@[simp]
theorem ofGroupLike_coact_basis (b : Module.Basis η R M) (c : η → C)
    (hc : ∀ x, IsGroupLikeElem R (c x)) (x : η) :
    (ofGroupLike b c hc).coact (b x) = b x ⊗ₜ[R] c x :=
  b.constr_basis R _ x

/-- The coaction of `ofGroupLike` on an arbitrary vector expands its coordinates. -/
theorem ofGroupLike_coact (b : Module.Basis η R M) (c : η → C)
    (hc : ∀ x, IsGroupLikeElem R (c x)) (m : M) :
    (ofGroupLike b c hc).coact m = (b.repr m).sum fun x r => r • (b x ⊗ₜ[R] c x) := by
  conv_lhs => rw [← b.linearCombination_repr m]
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun x _ => by
    rw [map_smul, ofGroupLike_coact_basis]

/-- **The coefficient matrix of a group-like basis is diagonal**, with the prescribed group-like
elements down the diagonal. -/
theorem coefficientMatrix_ofGroupLike [DecidableEq η] (b : Module.Basis η R M) (c : η → C)
    (hc : ∀ x, IsGroupLikeElem R (c x)) :
    letI : Comodule R C M := ofGroupLike b c hc
    coefficientMatrix (C := C) b = Matrix.diagonal c := by
  let : Comodule R C M := ofGroupLike b c hc
  ext i j
  rw [coefficientMatrix_apply, matrixCoefficient_def, ofGroupLike_coact_basis,
    TensorProduct.map_tmul]
  simp only [LinearMap.id_coe, id_eq, TensorProduct.lid_tmul, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [Ne.symm hij, Matrix.diagonal_apply_ne _ hij]

/-! ## Weights over a group algebra -/

section MonoidAlgebra

variable {G : Type*}

/-- The right `R[G]`-comodule structure on a free module determined by a weight function
`wt : η → G` on a basis: the coaction is `b x ↦ b x ⊗ single (wt x) 1`. Here `G` may be any type,
and `R[G]` is the coalgebra in which every `single g 1` is group-like.

When `R` is a commutative ring and `G` is a commutative group, so that `R[G]` is the coordinate Hopf
algebra of the diagonalizable group `D(G)`, this is the representation of `D(G)` which is diagonal
in the basis `b` and acts on `b x` through the character `wt x`. -/
@[instance_reducible] noncomputable def ofWeights (b : Module.Basis η R M) (wt : η → G) :
    Comodule R (MonoidAlgebra R G) M :=
  ofGroupLike b (fun x => MonoidAlgebra.single (wt x) 1) fun _ =>
    MonoidAlgebra.isGroupLikeElem_single_one _

/-- The coaction of `ofWeights` on a basis vector.

This is not a `simp` lemma: `ofWeights` unfolds to `ofGroupLike`, whose corresponding lemma is
the simp normal form. -/
theorem ofWeights_coact_basis (b : Module.Basis η R M) (wt : η → G) (x : η) :
    (ofWeights b wt).coact (b x) = b x ⊗ₜ[R] MonoidAlgebra.single (wt x) (1 : R) :=
  ofGroupLike_coact_basis b _ _ x

/-- **The `x`-th basis vector of `ofWeights` has weight `wt x`.** -/
theorem basis_mem_weightSpace_ofWeights (b : Module.Basis η R M) (wt : η → G) (x : η) :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    b x ∈ weightSpace R G M (wt x) := by
  let : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
  rw [mem_weightSpace]
  exact ofWeights_coact_basis b wt x

/-- **Weight projection of a diagonal comodule.** Projecting to the weight `g` keeps exactly the
coordinates whose weight is `g`; the weights need not be distinct and the basis need not be
finite. -/
theorem weightProj_ofWeights_eq_repr_sum [DecidableEq G] (b : Module.Basis η R M)
    (wt : η → G) (g : G) (m : M) :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    weightProj R G M g m = (b.repr m).sum fun x r ↦ if wt x = g then r • b x else 0 := by
  classical
  let _ : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
  conv_lhs => rw [← b.linearCombination_repr m]
  rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul]
  split_ifs with h
  · rw [weightProj_of_mem]
    exact h ▸ basis_mem_weightSpace_ofWeights b wt x
  · rw [weightProj_of_mem_of_ne (Ne.symm h) (basis_mem_weightSpace_ofWeights b wt x), smul_zero]

/-- **Weight vectors of a diagonal comodule.** A vector has weight `g` exactly when every basis
vector in its support has weight `g`. -/
theorem mem_weightSpace_ofWeights_iff (b : Module.Basis η R M) (wt : η → G) (g : G) (m : M) :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    m ∈ weightSpace R G M g ↔ ∀ x ∈ (b.repr m).support, wt x = g := by
  let _ : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
  rw [b.comoduleWeightSpace_eq_span wt (basis_mem_weightSpace_ofWeights b wt) g, b.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq]

/-- In a basis with pairwise distinct weights, projection to the weight of a basis vector
extracts exactly that basis coordinate. -/
@[simp]
theorem weightProj_ofWeights_eq (b : Module.Basis η R M) (wt : η → G)
    (hwt : Function.Injective wt) (x : η) (m : M) :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    weightProj R G M (wt x) m = (b.repr m x) • b x := by
  classical
  let _ : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
  rw [weightProj_ofWeights_eq_repr_sum, Finsupp.sum]
  simp only [hwt.eq_iff, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

/-- **Weight projection of a diagonal comodule on a finite basis.** Projecting to the weight `g`
keeps exactly the coordinates whose weight is `g`; the weights need not be distinct. -/
theorem weightProj_ofWeights_eq_sum [Fintype η] [DecidableEq G] (b : Module.Basis η R M)
    (wt : η → G) (g : G) (m : M) :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    weightProj R G M g m = ∑ x with wt x = g, (b.repr m x) • b x := by
  classical
  let _ : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
  rw [weightProj_ofWeights_eq_repr_sum, Finsupp.sum_fintype _ _ (by simp), Finset.sum_filter]

/-- The weight projection of the diagonal comodule on `I → R` keeps the coordinates of weight `g`
and zeroes the others. -/
theorem weightProj_ofWeights_pi_eq [Finite η] [DecidableEq G] (wt : η → G) (g : G) (v : η → R) :
    letI : Comodule R (MonoidAlgebra R G) (η → R) := ofWeights (Pi.basisFun R η) wt
    weightProj R G (η → R) g v = fun a ↦ if wt a = g then v a else 0 := by
  classical
  let _ := Fintype.ofFinite η
  rw [weightProj_ofWeights_eq_sum]
  ext a
  simp [Finset.sum_apply, Pi.single_apply]

/-- The coefficient matrix of `ofWeights` is the diagonal matrix of the group-like elements
`single (wt x) 1`. -/
theorem coefficientMatrix_ofWeights [DecidableEq η] (b : Module.Basis η R M) (wt : η → G) :
    letI : Comodule R (MonoidAlgebra R G) M := ofWeights b wt
    coefficientMatrix (C := MonoidAlgebra R G) b =
      Matrix.diagonal fun x => MonoidAlgebra.single (wt x) (1 : R) :=
  coefficientMatrix_ofGroupLike b _ _

/-- **A corestricted comodule with diagonal coefficient matrix is a weight comodule.** If a
coalgebra morphism `f : C → R[G]` sends the coefficient matrix of a `C`-comodule in a finite basis
`b` to the diagonal matrix of the group-like elements `single (wt x) 1`, then corestriction along
`f` gives the comodule in which `b x` has weight `wt x`. -/
theorem corestrict_eq_ofWeights [Finite η] [DecidableEq η] [Comodule R C M]
    (b : Module.Basis η R M) (f : C →ₗc[R] MonoidAlgebra R G) (wt : η → G)
    (h : (coefficientMatrix (C := C) b).map f =
      Matrix.diagonal fun x ↦ MonoidAlgebra.single (wt x) 1) :
    Corestrict f = ofWeights b wt := by
  let _ := Fintype.ofFinite η
  refine Comodule.ext (b.ext fun j ↦ ?_)
  let _ : Comodule R (MonoidAlgebra R G) M := Corestrict f
  rw [ofWeights_coact_basis, coact_basis_eq_sum_coefficientMatrix, coefficientMatrix_corestrict, h,
    Finset.sum_eq_single j, Matrix.diagonal_apply_eq]
  · intro i _ hij
    rw [Matrix.diagonal_apply_ne _ hij, TensorProduct.tmul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

end MonoidAlgebra

end Comodule

end TauCeti
