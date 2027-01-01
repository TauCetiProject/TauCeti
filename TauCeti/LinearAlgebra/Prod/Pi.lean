/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Linear maps into the product of a module and a finite family of modules

Let `f : V → W` and `g i : V → U i` be linear maps, for a finite family of indices `i`. A linear map
on `W × ∀ i, U i`, composed with `f.prod (pi g) : V → W × ∀ i, U i`, is the sum of its components,
each composed with `f` or `g i`.

## Main results

* `LinearMap.comp_prod_pi`: this formula.
* `LinearMap.comp_baseChange_prod_pi`, `LinearMap.ext_baseChange_prod_pi`: a linear map on a base
  change of `W × ∀ i, U i`, composed with the base change of `f.prod (pi g)`, is the sum of its
  components, and it is determined by these components.
* `LinearMap.range_dualMap_prod_pi`: over a commutative semiring, the range of the dual of
  `f.prod (pi g)` is the sum of the ranges of the duals of `f` and of the `g i`. For an infinite
  family there is the inclusion `LinearMap.range_dualMap_sup_iSup_le_range_dualMap_prod_pi`.
* `LinearMap.injective_comp_add_sum_comp_of_smul`: let a monoid `S` act on an additive group `M`
  by commuting linear maps. If the sum of the compositions with `f` and the `g i`, taken with
  scalars `n i` in `S`, determines linear maps from `W` and the `U i` to `M`, then so does the sum
  without scalars.
* `LinearMap.injective_comp_prod_pi_of_injective`: under the same condition composition with
  `f.prod (pi g)` is injective on the linear maps from `W × ∀ i, U i` to `M`.
-/

public section

namespace LinearMap

variable {R V W M ι : Type*} {U : ι → Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [∀ i, AddCommMonoid (U i)] [∀ i, Module R (U i)]
  [AddCommMonoid M] [Module R M] [Fintype ι] {f : V →ₗ[R] W} {g : ∀ i, V →ₗ[R] U i}

/-- A linear map on `W × ∀ i, U i`, composed with `f.prod (pi g)`, is the sum of its components,
each composed with `f` or `g i`. -/
theorem comp_prod_pi [DecidableEq ι] (ψ : W × (∀ i, U i) →ₗ[R] M) (f : V →ₗ[R] W)
    (g : ∀ i, V →ₗ[R] U i) :
    ψ ∘ₗ f.prod (pi g) = ψ ∘ₗ inl R _ _ ∘ₗ f + ∑ i, ψ ∘ₗ inr R _ _ ∘ₗ single R U i ∘ₗ g i := by
  have h : ψ ∘ₗ inr R _ _ = lsum R U ℕ fun i ↦ (ψ ∘ₗ inr R _ _) ∘ₗ single R U i := by
    simp only [← lsum_symm_apply R U ℕ, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [← coprod_comp_inl_inr ψ, coprod_comp_prod, h, lsum_apply]
  ext v
  simp

section BaseChange

open scoped TensorProduct

variable {R S V W M ι : Type*} {U : ι → Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [∀ i, AddCommMonoid (U i)]
  [∀ i, Module R (U i)] [AddCommMonoid M] [Module S M] [DecidableEq ι]

/-- A linear map on a base change of `W × ∀ i, U i`, composed with the base change of
`f.prod (pi g)`, is the sum of its components, each composed with the base change of `f` or `g i`.
-/
theorem comp_baseChange_prod_pi [Fintype ι] (ψ : S ⊗[R] (W × ∀ i, U i) →ₗ[S] M) (f : V →ₗ[R] W)
    (g : ∀ i, V →ₗ[R] U i) :
    ψ ∘ₗ (f.prod (pi g)).baseChange S =
      (ψ ∘ₗ (inl R W (∀ i, U i)).baseChange S) ∘ₗ f.baseChange S +
        ∑ i, (ψ ∘ₗ (inr R W (∀ i, U i) ∘ₗ single R U i).baseChange S) ∘ₗ (g i).baseChange S := by
  have h : f.prod (pi g) = inl R W (∀ i, U i) ∘ₗ f +
      ∑ i, (inr R W (∀ i, U i) ∘ₗ single R U i) ∘ₗ g i := by
    simpa only [id_comp, comp_assoc] using comp_prod_pi id f g
  ext v
  simp [h, baseChange_comp, baseChange_sum]

/-- Linear maps on a base change of `W × ∀ i, U i` are equal if their components are. -/
theorem ext_baseChange_prod_pi [Finite ι] {φ ψ : S ⊗[R] (W × ∀ i, U i) →ₗ[S] M}
    (h₁ : φ ∘ₗ (inl R W (∀ i, U i)).baseChange S = ψ ∘ₗ (inl R W (∀ i, U i)).baseChange S)
    (h₂ : ∀ i, φ ∘ₗ (inr R W (∀ i, U i) ∘ₗ single R U i).baseChange S =
      ψ ∘ₗ (inr R W (∀ i, U i) ∘ₗ single R U i).baseChange S) : φ = ψ := by
  let := Module.compHom M (algebraMap R S)
  have := IsScalarTower.of_compHom R S M
  refine TensorProduct.AlgebraTensorModule.curry_injective
    (ext_ring (prod_ext (LinearMap.ext fun w ↦ ?_) (pi_ext' fun i ↦ LinearMap.ext fun w ↦ ?_)))
  · simpa using congr($h₁ (1 ⊗ₜ w))
  · simpa using congr($(h₂ i) (1 ⊗ₜ w))

end BaseChange

/-- For a family of linear maps over a commutative semiring, the ranges of the duals of `f` and of
the `g i` lie in the range of the dual of `f.prod (pi g)`. The family can be infinite. -/
theorem range_dualMap_sup_iSup_le_range_dualMap_prod_pi {R V W ι : Type*} {U : ι → Type*}
    [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [∀ i, AddCommMonoid (U i)] [∀ i, Module R (U i)] (f : V →ₗ[R] W) (g : ∀ i, V →ₗ[R] U i) :
    range f.dualMap ⊔ ⨆ i, range (g i).dualMap ≤ range (f.prod (pi g)).dualMap := by
  refine sup_le ?_ (iSup_le fun i ↦ ?_)
  · simpa only [dualMap_comp_dualMap, LinearMap.fst_comp_prod] using
      range_comp_le_range (fst R W (∀ i, U i)).dualMap (f.prod (pi g)).dualMap
  · simpa only [dualMap_comp_dualMap, comp_assoc, LinearMap.snd_comp_prod, proj_pi] using
      range_comp_le_range (proj i ∘ₗ snd R W (∀ i, U i)).dualMap (f.prod (pi g)).dualMap

/-- For a finite family of linear maps over a commutative semiring, the range of the dual of
`f.prod (pi g)` is the sum of the ranges of the duals of `f` and of the `g i`. -/
theorem range_dualMap_prod_pi {R V W ι : Type*} {U : ι → Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [∀ i, AddCommMonoid (U i)]
    [∀ i, Module R (U i)] [Finite ι] (f : V →ₗ[R] W) (g : ∀ i, V →ₗ[R] U i) :
    range (f.prod (pi g)).dualMap = range f.dualMap ⊔ ⨆ i, range (g i).dualMap := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm ?_ (range_dualMap_sup_iSup_le_range_dualMap_prod_pi f g)
  rintro _ ⟨ψ, rfl⟩
  rw [dualMap_apply', comp_prod_pi]
  simp only [← comp_assoc]
  exact Submodule.add_mem_sup ⟨_, dualMap_apply' _ _⟩
    (Submodule.sum_mem_iSup fun i ↦ ⟨_, dualMap_apply' _ _⟩)

/-- Let a monoid `S` act on the additive group `M` by commuting `R`-linear maps. If linear maps
from `W` and the `U i` to `M` are determined by the sum of their compositions with `f` and the
`g i`, taken with scalars `n i` in `S`, then they are also determined by the sum without scalars. No
regularity assumption on the scalars is needed. -/
theorem injective_comp_add_sum_comp_of_smul {S M : Type*} [Monoid S] [AddCommGroup M]
    [Module R M] [DistribMulAction S M] [SMulCommClass S S M] [SMulCommClass R S M] (n : ι → S)
    (h : Function.Injective fun p : (W →ₗ[R] M) × (∀ i, U i →ₗ[R] M) ↦
      p.1 ∘ₗ f + ∑ i, n i • p.2 i ∘ₗ g i) :
    Function.Injective fun p : (W →ₗ[R] M) × (∀ i, U i →ₗ[R] M) ↦
      p.1 ∘ₗ f + ∑ i, p.2 i ∘ₗ g i := by
  classical
  -- Remove the scalars one index at a time, on the kernel. Let `s` be the set of indices done. This
  -- strategy, and the multiplication by `n j` in the induction step, are those of the proof of
  -- `LinearIndependent.of_smul` in `TauCeti/LinearAlgebra/LinearIndependent/Smul.lean`.
  have key (s : Finset ι) (φ : W →ₗ[R] M) (ψ : ∀ i, U i →ₗ[R] M)
      (hp : φ ∘ₗ f + ∑ i, (if i ∈ s then ψ i else n i • ψ i) ∘ₗ g i = 0) : φ = 0 ∧ ψ = 0 := by
    induction s using Finset.induction_on generalizing φ ψ with
    | empty => exact Prod.mk_eq_zero.1 (@h (φ, ψ) 0 (by simpa [smul_comp] using hp))
    | insert j s hj ih =>
      -- `n j` times the relation is one for `s` whose component at `j` is `ψ j`. So `ψ j = 0`.
      have hψ : ψ j = 0 := by
        have := (ih (n j • φ) (fun i ↦ if i = j then ψ i else n j • ψ i) (by
          rw [← smul_zero (n j), ← hp, smul_add, Finset.smul_sum, smul_comp]
          refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          rcases eq_or_ne i j with rfl | hij
          · simp [hj, smul_comp]
          · simp only [Finset.mem_insert, hij, false_or, ite_false, ← smul_comp]
            split_ifs <;> simp only [smul_comm (n i)])).2
        simpa using congrFun this j
      refine ih φ ψ (hp ▸ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rintro ⟨φ, ψ⟩ ⟨φ', ψ'⟩ hp
  obtain ⟨hφ, hψ⟩ := key Finset.univ (φ - φ') (ψ - ψ') (by
    simpa [sub_comp, Finset.sum_sub_distrib, add_sub_add_comm] using sub_eq_zero.2 hp)
  exact Prod.ext (sub_eq_zero.1 hφ) (sub_eq_zero.1 hψ)

/-- Let a monoid `S` act on the additive group `M` by commuting `R`-linear maps. Suppose that
linear maps from `W` and the `U i` to `M` are determined by the sum of their compositions with `f`
and the `g i`, taken with scalars `n i` in `S`. Then a linear map from `W × ∀ i, U i` to `M` is
determined by its composition with `f.prod (pi g)`. -/
theorem injective_comp_prod_pi_of_injective {S M : Type*} [Monoid S] [AddCommGroup M]
    [Module R M] [DistribMulAction S M] [SMulCommClass S S M] [SMulCommClass R S M] (n : ι → S)
    (h : Function.Injective fun p : (W →ₗ[R] M) × (∀ i, U i →ₗ[R] M) ↦
      p.1 ∘ₗ f + ∑ i, n i • p.2 i ∘ₗ g i) :
    Function.Injective fun ψ : W × (∀ i, U i) →ₗ[R] M ↦ ψ ∘ₗ f.prod (pi g) := by
  classical
  intro ψ ψ' hψ
  have hcomp := injective_comp_add_sum_comp_of_smul n h
    (a₁ := (ψ ∘ₗ inl R _ _, fun i ↦ ψ ∘ₗ inr R _ _ ∘ₗ single R U i))
    (a₂ := (ψ' ∘ₗ inl R _ _, fun i ↦ ψ' ∘ₗ inr R _ _ ∘ₗ single R U i))
    (by simpa only [comp_prod_pi, comp_assoc] using hψ)
  obtain ⟨hinl, hinr⟩ := Prod.mk.inj hcomp
  exact prod_ext hinl (pi_ext' fun i ↦ congrFun hinr i)

end LinearMap
