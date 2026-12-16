/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Product bases of tensor products: coordinates and dimension

For a basis `b` of `M`, the product basis `Basis.piTensorProduct fun _ ↦ b` of a finite indexed
tensor product `⨂[R] _ : ι, M` is indexed by words `w : ι → κ`. Reindexing the factors along an
equivalence `e : ι ≃ ι₂` reindexes these coordinates: the coordinate of `reindex e t` at `w` is the
coordinate of `t` at `w ∘ e`. Counting the product basis of a tensor product of finite free modules
shows that its dimension is the product of their dimensions.

## Main declarations

* `Basis.piTensorProduct_repr_reindex`: reindexing the factors of a tensor reindexes its
  coordinates in a product basis.
* `TauCeti.piTensorProduct_unitsSMul`: rescaling individual basis vectors scales a tensor basis
  vector by the product of its factors’ units.
* `Basis.piTensorProduct_unitsSMul_const_repr`: coordinates of any tensor in a uniformly
  rescaled product basis.
* `Module.finrank_piTensorProduct`: the dimension of `⨂[R] i, M i` is `∏ i, finrank R (M i)`.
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

/-- The dimension of a finite tensor product of finite free modules is the product of their
dimensions. -/
@[simp]
theorem Module.finrank_piTensorProduct {ι R : Type*} [Fintype ι] [CommSemiring R]
    [StrongRankCondition R] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)] :
    finrank R (⨂[R] i, M i) = ∏ i, finrank R (M i) := by
  classical
  rw [finrank_eq_card_basis (Basis.piTensorProduct fun i ↦ Module.Free.chooseBasis R (M i)),
    Fintype.card_pi]
  simp [finrank_eq_card_chooseBasisIndex]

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
