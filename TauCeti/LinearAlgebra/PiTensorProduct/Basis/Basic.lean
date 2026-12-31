/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Product bases of tensor products: coordinates and dimension

For a basis `b` of `M`, the product basis `Basis.piTensorProduct fun _ ↦ b` of a finite indexed
tensor product `⨂[R] _ : ι, M` is indexed by words `w : ι → κ`. Reindexing the factors along an
equivalence `e : ι ≃ ι₂` reindexes these coordinates: the coordinate of `reindex e t` at `w` is the
coordinate of `t` at `w ∘ e`. For a binary tensor product of product bases, reindexing one
block acts on its word coordinate, and regrouping splits a word of pairs into two words.
Counting the product basis of a finite tensor product of free modules
shows that its dimension is the product of their dimensions.

## Main declarations

* `Basis.piTensorProduct_repr_reindex`: reindexing the factors of a tensor reindexes its
  coordinates in a product basis.
* `Basis.tensorProduct_repr_lTensor_reindex`: reindexing the right block reindexes its word
  coordinate in the tensor product basis.
* `Basis.tensorProduct_repr_tensorDistribEquiv`: regrouping a tensor of pairs splits its
  word coordinate into the two block coordinates.
* `TauCeti.piTensorProduct_unitsSMul`: rescaling individual basis vectors scales a tensor basis
  vector by the product of its factors’ units.
* `Basis.piTensorProduct_unitsSMul_const_repr`: coordinates of any tensor in a uniformly
  rescaled product basis.
* `Module.finrank_piTensorProduct`: the dimension of `⨂[R] i, M i` is `∏ i, finrank R (M i)`.
* `Module.finrank_tensorProduct_piTensorProduct`: the dimension of `(⨂[R] _ : ι, M) ⊗[R] N` is
  `(finrank R M) ^ |ι| * finrank R N`.
-/

public section

open PiTensorProduct Module
open scoped TensorProduct

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Reindexing the factors of a tensor along `e : ι ≃ ι₂` reindexes its coordinates in a product
basis: the coordinate of `reindex e t` at the word `w` is the coordinate of `t` at `w ∘ e`. -/
@[simp]
theorem Basis.piTensorProduct_repr_reindex {ι ι₂ κ : Type*} [Finite ι] [Finite ι₂]
    (b : Basis κ R M) (e : ι ≃ ι₂) (t : ⨂[R] _ : ι, M) (w : ι₂ → κ) :
    (Basis.piTensorProduct fun _ : ι₂ ↦ b).repr (reindex R (fun _ ↦ M) e t) w =
      (Basis.piTensorProduct fun _ : ι ↦ b).repr t (w ∘ e) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι₂
  -- both sides are linear in `t`, so it suffices to compare them on the product basis
  have h : (FunLike.evalLinearMap _ _ w ∘ₗ (Basis.piTensorProduct fun _ : ι₂ ↦ b).repr.toLinearMap)
      ∘ₗ
      (reindex R (fun _ ↦ M) e).toLinearMap =
      FunLike.evalLinearMap _ _ (w ∘ e) ∘ₗ (Basis.piTensorProduct fun _ : ι ↦ b).repr.toLinearMap
          := by
    refine (Basis.piTensorProduct fun _ : ι ↦ b).ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.piTensorProduct_apply,
      reindex_tprod, FunLike.evalLinearMap_apply, Basis.piTensorProduct_repr_tprod_apply,
      Basis.repr_self, Finsupp.single_apply]
    exact Fintype.prod_equiv e.symm _ _ fun i ↦ by simp
  exact LinearMap.congr_fun h t

/-- Reindexing the right tensor factor precomposes its coordinate word with the
index equivalence and leaves the left coordinate unchanged. -/
@[simp]
theorem Module.Basis.tensorProduct_repr_lTensor_reindex {ι ι₂ κ η A : Type*}
    [Finite ι] [Finite ι₂] [AddCommMonoid A] [Module R A]
    (a : Basis η R A) (b : Basis κ R M) (e : ι ≃ ι₂)
    (z : A ⊗[R] (⨂[R] _ : ι, M)) (s : η) (t : ι₂ → κ) :
    (a.tensorProduct (Basis.piTensorProduct fun _ : ι₂ ↦ b)).repr
        ((PiTensorProduct.reindex R (fun _ ↦ M) e).toLinearMap.lTensor A z) (s, t) =
      (a.tensorProduct (Basis.piTensorProduct fun _ : ι ↦ b)).repr z (s, t ∘ e) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Basis.tensorProduct_repr_tmul_apply]
  | add x y hx hy => simp [hx, hy]

/-- Regrouping pairs of tensor factors separates a word of pairs into two words
without changing its product-basis coordinate. -/
@[simp]
theorem Module.Basis.tensorProduct_repr_tensorDistribEquiv {ι : Type*} [Finite ι]
    {A B κ η : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)]
    (a : ∀ i, Basis (κ i) R (A i)) (b : ∀ i, Basis (η i) R (B i))
    (z : ⨂[R] i, A i ⊗[R] B i) (s : ∀ i, κ i) (t : ∀ i, η i) :
    ((Basis.piTensorProduct a).tensorProduct (Basis.piTensorProduct b)).repr
        (tensorDistribEquiv R A B z) (s, t) =
      (Basis.piTensorProduct fun i ↦ (a i).tensorProduct (b i)).repr z
        (fun i ↦ (s i, t i)) := by
  classical
  let := Fintype.ofFinite ι
  have h : ((Basis.piTensorProduct a).tensorProduct (Basis.piTensorProduct b)).coord (s, t) ∘ₗ
      (tensorDistribEquiv R A B).toLinearMap =
      (Basis.piTensorProduct fun i ↦ (a i).tensorProduct (b i)).coord (fun i ↦ (s i, t i)) := by
    apply ext_tprod_tmul
    intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorDistribEquiv_tprod,
      Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply,
      Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, Finset.prod_mul_distrib]
  exact LinearMap.congr_fun h z

/-- The dimension of a finite tensor product of free modules is the product of their dimensions. The
modules may have infinite rank, for which `finrank` is `0`. -/
@[simp]
theorem Module.finrank_piTensorProduct {ι R : Type*} [Fintype ι] [CommSemiring R]
    [StrongRankCondition R] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] :
    finrank R (⨂[R] i, M i) = ∏ i, finrank R (M i) := by
  rw [finrank_eq_nat_card_basis (Basis.piTensorProduct fun i ↦ Module.Free.chooseBasis R (M i)),
    Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    (finrank_eq_nat_card_basis (Module.Free.chooseBasis R (M i))).symm

/-- Let `R` be a commutative semiring satisfying the strong rank condition, and let `ι` be a finite
index type. For free `R`-modules `M` and `N`, the tensor product `(⨂[R] _ : ι, M) ⊗[R] N`, with one
factor `M` for each element of `ι`, has dimension `(finrank R M) ^ |ι| * finrank R N`. This computes
the dimension of a constant tensor power tensored with a further module. For empty `ι` the exponent
is zero, giving `finrank R N`. A free module of infinite rank has `finrank` equal to `0` by
convention. -/
theorem Module.finrank_tensorProduct_piTensorProduct {ι R M N : Type*} [Fintype ι] [CommSemiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M] [Module.Free R M] [AddCommMonoid N]
    [Module R N] [Module.Free R N] :
    finrank R ((⨂[R] _ : ι, M) ⊗[R] N) = finrank R M ^ Fintype.card ι * finrank R N := by
  rw [finrank_tensorProduct, finrank_piTensorProduct, Finset.prod_const, Finset.card_univ]

section

variable {ι : Type*} [Fintype ι]
variable {κ V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

namespace TauCeti

/-- Rescaling the individual basis vectors rescales the product basis by their products. -/
@[simp]
theorem piTensorProduct_unitsSMul (b : ∀ i, Basis (κ i) R (V i)) (u : ∀ i, κ i → Rˣ) :
    Basis.piTensorProduct (fun i ↦ (b i).unitsSMul (u i)) =
      (Basis.piTensorProduct b).unitsSMul (fun w ↦ ∏ i, u i (w i)) := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  simp only [Basis.piTensorProduct_apply, Basis.unitsSMul_apply, Units.smul_def, Units.coe_prod]
  simpa only [RingHom.id_apply] using
    (tprod R (s := V)).map_smul_univ (fun i ↦ (u i (w i) : R)) (fun i ↦ b i (w i))

end TauCeti

/-- Scaling the frame in each tensor factor by the same unit multiplies the coordinate of a
fixed tensor by the corresponding inverse power. -/
theorem Basis.piTensorProduct_unitsSMul_const_repr {η : Type*} (b : Basis η R M) (u : Rˣ)
    (t : ⨂[R] _ : ι, M) (w : ι → η) :
    (Basis.piTensorProduct fun _ : ι ↦ b.unitsSMul fun _ ↦ u).repr t w =
      ((u⁻¹ : Rˣ) : R) ^ Fintype.card ι * (Basis.piTensorProduct fun _ : ι ↦ b).repr t w := by
  rw [TauCeti.piTensorProduct_unitsSMul, Basis.repr_unitsSMul]
  simp [Units.smul_def]

end
