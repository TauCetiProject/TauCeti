/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Coop
import TauCeti.Algebra.Coalgebra.Basic

/-!
# Co-opposite bialgebras

For an `R`-bialgebra `A`, the co-opposite `TauCeti.Coop A` (equipped with the coalgebra
structure from `TauCeti.Algebra.Coalgebra.Coop`) is again an `R`-bialgebra
(`TauCeti.Coop.instBialgebra`). The comultiplication of `A`, with its right leg read in
`Coop A`, is an algebra map `A → A ⊗ Coop A` (`TauCeti.Coop.comulAlgHom`). Its coproduct in the
bialgebra `A ⊗ Coop A` is `Σ (a₁ ⊗ a₄) ⊗ (a₂ ⊗ a₃)` in four-fold Sweedler notation, regrouped
as `Σ (a₁ ⊗ a₃) ⊗ comulAlgHom a₂` in three-fold notation (`TauCeti.Coop.comul_comulAlgHom`,
`TauCeti.Coop.comulAlgHomRepr`).
-/

@[expose] public section

open scoped TensorProduct

namespace TauCeti.Coop

universe u v

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Bialgebra R A]

noncomputable instance instBialgebra : Bialgebra R (Coop A) :=
  Bialgebra.mk' R (Coop A)
    (by rw [counit_apply, val_one, Bialgebra.counit_one])
    (fun {a b} ↦ by rw [counit_apply, val_mul, counit_apply, counit_apply, Bialgebra.counit_mul])
    (by
      rw [← mk_one, comul_mk, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      simp [Algebra.TensorProduct.one_def])
    (fun {a b} ↦ by
      induction a with | mk a =>
      induction b with | mk b =>
      let f : A ⊗[R] A →ₐ[R] Coop A ⊗[R] Coop A :=
        (Algebra.TensorProduct.map (algEquiv R A).symm.toAlgHom
          (algEquiv R A).symm.toAlgHom).comp (Algebra.TensorProduct.comm R A A).toAlgHom
      have hf (z : A ⊗[R] A) :
          TensorProduct.map (linearEquiv R A).symm.toLinearMap
              (linearEquiv R A).symm.toLinearMap (TensorProduct.comm R A A z) = f z := by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul x y => simp [f]
      simp only [← mk_mul, comul_mk, Bialgebra.comul_mul, hf]
      exact map_mul f (Coalgebra.comul (R := R) a) (Coalgebra.comul (R := R) b))

end TauCeti.Coop

end

public section

open scoped TensorProduct
open Coalgebra

namespace TauCeti.Coop

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

variable (R A) in
/-- The comultiplication `a ↦ Σ a₁ ⊗ a₂` of `A` as an algebra map `A → A ⊗ Coop A`, with the
right leg read in the co-opposite. -/
noncomputable def comulAlgHom : A →ₐ[R] A ⊗[R] Coop A :=
  (Algebra.TensorProduct.map (AlgHom.id R A) (algEquiv R A).symm.toAlgHom).comp
    (Bialgebra.comulAlgHom R A)

/-- `comulAlgHom` in any representation of `Δ a`. -/
theorem comulAlgHom_apply {a : A} {ι : Type*} (r : Repr R a ι) :
    comulAlgHom R A a = ∑ i ∈ r.index, r.left i ⊗ₜ[R] mk (r.right i) := by
  simp [comulAlgHom, ← r.eq, map_sum]

/-- The coproduct of `comulAlgHom a` in the bialgebra `A ⊗ Coop A`:
`Δ (Σ a₁ ⊗ a₂) = Σ (a₁ ⊗ a₃) ⊗ comulAlgHom a₂`, for a representation `r` of `Δ a` and
representations `s i` of the coproducts of its left legs. -/
theorem comul_comulAlgHom {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) :
    comul (R := R) (comulAlgHom R A a) = ∑ i ∈ r.index, ∑ j ∈ (s i).index,
      ((s i).left j ⊗ₜ[R] mk (r.right i)) ⊗ₜ[R] comulAlgHom R A ((s i).right j) := by
  let u := fun i ↦ ℛ R (r.right i)
  let v := fun i j ↦ ℛ R ((s i).right j)
  -- `N (p ⊗ q ⊗ x ⊗ y) = (p ⊗ y) ⊗ (q ⊗ x)`
  let N : A ⊗[R] (A ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] Coop A) ⊗[R] (A ⊗[R] Coop A) :=
    TensorProduct.map ((linearEquiv R A).symm.toLinearMap.lTensor A)
        ((linearEquiv R A).symm.toLinearMap.lTensor A) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A A A A).toLinearMap ∘ₗ
      (TensorProduct.assoc R A A (A ⊗[R] A)).symm.toLinearMap ∘ₗ
      ((TensorProduct.comm R A A).toLinearMap.lTensor A).lTensor A
  have h := congrArg N (sum_tmul_tmul_tmul_eq r s u v)
  simp only [N, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    linearEquiv_symm_apply] at h
  rw [comulAlgHom_apply r, map_sum]
  simp only [comulAlgHom_apply (v _ _), TensorProduct.tmul_sum]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ((s i).tmul (u i).coop).eq]
  simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Repr.coop_index, Repr.coop_left,
    Repr.coop_right, Finset.sum_product]

/-- The representation `Δ (Σ a₁ ⊗ a₂) = Σ (a₁ ⊗ a₃) ⊗ comulAlgHom a₂` of the coproduct of
`comulAlgHom a`, indexed by pairs. -/
noncomputable def comulAlgHomRepr {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) :
    Repr R (comulAlgHom R A a) ((i : ι) × κ i) where
  index := r.index.sigma fun i ↦ (s i).index
  left p := (s p.1).left p.2 ⊗ₜ[R] mk (r.right p.1)
  right p := comulAlgHom R A ((s p.1).right p.2)
  eq := by rw [comul_comulAlgHom r s, Finset.sum_sigma]

@[simp]
theorem comulAlgHomRepr_index {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) :
    (comulAlgHomRepr r s).index = r.index.sigma fun i ↦ (s i).index :=
  (rfl)

@[simp]
theorem comulAlgHomRepr_left {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) (p : (i : ι) × κ i) :
    (comulAlgHomRepr r s).left p = (s p.1).left p.2 ⊗ₜ[R] mk (r.right p.1) :=
  (rfl)

@[simp]
theorem comulAlgHomRepr_right {a : A} {ι : Type*} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) (p : (i : ι) × κ i) :
    (comulAlgHomRepr r s).right p = comulAlgHom R A ((s p.1).right p.2) :=
  (rfl)

end TauCeti.Coop
