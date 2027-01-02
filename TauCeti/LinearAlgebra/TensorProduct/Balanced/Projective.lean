/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis

/-!
# Finitely generated and projective balanced tensor products

Let `M` be a right `A`-module and `N` a left `A`-module on which a semiring `T` acts by `A`-linear
maps, so that `T` acts on `M ⊗[A] N`. If `M` is finitely generated over `A` and `N` over `T`, then
`M ⊗[A] N` is finitely generated over `T`. The same holds for projective modules: if `M` is free,
the coordinates in a basis identify `M ⊗[A] N` with a direct sum of copies of `N`, and a projective
module is a retract of a free one. Right modules over `A` are left modules over `Aᵐᵒᵖ`, and for an
`(A, B)`-bimodule `N` one takes `T = Bᵐᵒᵖ`.

## Main definitions

* `Module.Basis.balancedTensorProductEquivRight`: the coordinates of `M ⊗[A] N` in a basis of `M`,
  as a `T`-linear equivalence.

## Main results

* `TauCeti.BalancedTensorProduct.finite_right`, `TauCeti.BalancedTensorProduct.projective_right`:
  the balanced tensor product is finitely generated, respectively projective, over `T`.
-/

public noncomputable section

open MulOpposite

namespace Module.Basis

open TauCeti TauCeti.BalancedTensorProduct

variable {k A M N ι : Type*} [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] (b : Basis ι Aᵐᵒᵖ M)

attribute [local instance 100] rightModule

variable (T : Type*) [Semiring T] [Module T N] [SMulCommClass T k N] [SMulCommClass A T N]

/-- The coordinates `balancedTensorProductEquiv` as a `T`-linear equivalence, for a semiring `T`
acting on `N` by `A`-linear maps. -/
def balancedTensorProductEquivRight : BalancedTensorProduct k A M N ≃ₗ[T] (ι →₀ N) where
  __ := (b.balancedTensorProductEquiv (k := k)).toAddEquiv
  map_smul' t z := by
    induction z using induction_on with
    | ht m n => ext i; simp [smul_comm]
    | ha x y hx hy => simp_all [smul_add]

/-- The `T`-linear equivalence has the same values as the `k`-linear one. -/
@[simp]
theorem balancedTensorProductEquivRight_apply (z : BalancedTensorProduct k A M N) :
    b.balancedTensorProductEquivRight T z = b.balancedTensorProductEquiv z := (rfl)

@[simp]
theorem balancedTensorProductEquivRight_symm_apply (f : ι →₀ N) :
    (b.balancedTensorProductEquivRight (k := k) T).symm f =
      b.balancedTensorProductEquiv.symm f := (rfl)

end Module.Basis

namespace TauCeti.BalancedTensorProduct

attribute [local instance 100] rightModule

variable (k : Type*) {A : Type*} (M N T : Type*) [CommRing k] [Semiring A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module A N]
  [Semiring T] [Module T N] [SMulCommClass T k N] [SMulCommClass A T N]

/-- If `M` is a finitely generated right `A`-module and the `A`-module `N` is finitely generated
over a semiring `T` acting `A`-linearly, then `M ⊗[A] N` is finitely generated over `T`. -/
theorem finite_right [Module.Finite Aᵐᵒᵖ M] [Module.Finite T N] :
    Module.Finite T (BalancedTensorProduct k A M N) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := Aᵐᵒᵖ) (M := M)
  let g : (Fin n → N) →ₗ[T] BalancedTensorProduct k A M N :=
    { toFun y := ∑ i, tmul k A (v i) (y i)
      map_add' y y' := by simp [tmul_add, Finset.sum_add_distrib]
      map_smul' t y := by simp [Finset.smul_sum] }
  refine .of_surjective g fun z ↦ ?_
  induction z using induction_on with
  | ht m y =>
    obtain ⟨c, rfl⟩ :=
      (Submodule.mem_span_range_iff_exists_fun _).1 (hv ▸ Submodule.mem_top : m ∈ _)
    exact ⟨fun i ↦ unop (c i) • y, by simp [g, ← balance, sum_tmul]⟩
  | ha x y hx hy =>
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro hx hy
    exact ⟨x + y, map_add g x y⟩

/-- If `M` is a projective right `A`-module and the `A`-module `N` is projective over a semiring `T`
acting `A`-linearly, then `M ⊗[A] N` is projective over `T`. -/
theorem projective_right [Algebra k A] [IsScalarTower k Aᵐᵒᵖ M] [IsScalarTower k A N]
    [Module.Projective Aᵐᵒᵖ M] [Module.Projective T N] :
    Module.Projective T (BalancedTensorProduct k A M N) := by
  -- The semiring `A` has negatives, as an algebra over the ring `k`.
  let _ : AddCommGroup (M →₀ Aᵐᵒᵖ) := Module.addCommMonoidToAddCommGroup k
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective Aᵐᵒᵖ M›
  have := Module.Projective.of_equiv
    ((Finsupp.basisSingleOne (ι := M) (R := Aᵐᵒᵖ)).balancedTensorProductEquivRight
      (k := k) (N := N) T).symm
  refine .of_split (rTensorRight k N T s) (rTensorRight k N T (Finsupp.linearCombination Aᵐᵒᵖ id))
    (LinearMap.ext fun z ↦ ?_)
  simp only [LinearMap.comp_apply, rTensorRight_apply]
  rw [← LinearMap.comp_apply, ← rTensor_comp, hs, rTensor_id, LinearMap.id_apply,
    LinearMap.id_apply]

end TauCeti.BalancedTensorProduct
