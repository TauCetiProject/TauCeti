/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Data.DFinsupp.Sigma

/-!
# Regrouping and refining direct sums

If a module `M` is identified with an external direct sum `⨁ i, N i`, and each summand `N i` is
in turn the internal direct sum of a family of submodules `B i j`, then `M` is the internal direct
sum of the images of all the `B i j`, indexed by the pairs `⟨i, j⟩` of the sigma type. This is the
step that iterates a decomposition, as in building a basis adapted to a chain of subgroups one
link at a time.

## Main results

* `DirectSum.sigmaFiberLinearEquiv`: regroup a direct sum by the fibres of an index map.
* `DirectSum.sigmaLcurryEquiv_apply` and its inverse counterpart evaluate
  `DirectSum.sigmaLcurryEquiv`.
* `LinearEquiv.isInternal_sigma_map`: the images of the `B i j` form an internal direct sum.
-/

public section

open scoped DirectSum

/-- Componentwise evaluation of the linear currying equivalence. -/
@[simp]
theorem DirectSum.sigmaLcurryEquiv_apply (A : Type*) {ι : Type*} {α : ι → Type*}
    {δ : ∀ i, α i → Type*} [Semiring A] [DecidableEq ι]
    [∀ i j, AddCommMonoid (δ i j)] [∀ i j, Module A (δ i j)]
    (f : ⨁ p : Σ i, α i, δ p.1 p.2) (i : ι) (j : α i) :
    DirectSum.sigmaLcurryEquiv A (δ := δ) f i j = f ⟨i, j⟩ := by
  rw [sigmaLcurryEquiv, DFinsupp.sigmaCurryLEquiv_apply, DFinsupp.sigmaCurryEquiv_apply,
    DFinsupp.sigmaCurry_apply]

/-- Componentwise evaluation of the inverse of `DirectSum.sigmaLcurryEquiv`. -/
@[simp]
theorem DirectSum.sigmaLcurryEquiv_symm_apply (A : Type*) {ι : Type*} {α : ι → Type*}
    {δ : ∀ i, α i → Type*} [Semiring A] [DecidableEq ι]
    [∀ i j, AddCommMonoid (δ i j)] [∀ i j, Module A (δ i j)]
    (f : ⨁ (i : ι) (j : α i), δ i j) (p : Σ i, α i) :
    (DirectSum.sigmaLcurryEquiv A (δ := δ)).symm f p = f p.fst p.snd := by
  rcases p with ⟨i, j⟩
  rw [sigmaLcurryEquiv, DFinsupp.sigmaCurryLEquiv_symm_apply, DFinsupp.sigmaCurryEquiv_symm_apply,
    DFinsupp.sigmaUncurry_apply]

namespace DirectSum

variable (R : Type*) [Semiring R] {ι κ : Type*} [DecidableEq κ] {β : ι → Type*}
  [∀ i, AddCommMonoid (β i)] [∀ i, Module R (β i)] (f : ι → κ)

/-- Regroup a direct sum into the fibres of an arbitrary index map. This is the linear
analogue of Mathlib’s `DirectSum.sigmaFiberAddEquiv`, allowing distinct index universes. -/
noncomputable def sigmaFiberLinearEquiv :
    (⨁ i, β i) ≃ₗ[R] ⨁ (k : κ) (i : {i // f i = k}), β i :=
  (lequivCongrLeft R (Equiv.sigmaFiberEquiv f).symm).trans
    (sigmaLcurryEquiv R (δ := fun k (i : {i // f i = k}) ↦ β i))

/-- Regrouping preserves each component at its index in the fibre. -/
@[simp]
theorem sigmaFiberLinearEquiv_apply_apply (x : ⨁ i, β i) (k : κ) (i : {i // f i = k}) :
    sigmaFiberLinearEquiv R f x k i = x i := by
  -- At a pair p, reindexing uses (sigmaFiberEquiv f).symm.symm p and currying uses p.2.val.
  erw [sigmaFiberLinearEquiv, LinearEquiv.trans_apply, sigmaLcurryEquiv_apply,
    lequivCongrLeft_apply]

/-- Regrouping sends a summand inclusion to the two successive inclusions. -/
@[simp]
theorem sigmaFiberLinearEquiv_lof [DecidableEq ι] (i : ι) (x : β i) :
    sigmaFiberLinearEquiv R f (lof R ι β i x) =
      lof R _ _ (f i) (lof R _ (fun j : {j // f j = f i} ↦ β j) ⟨i, rfl⟩ x) := by
  -- At a pair p, reindexing uses (sigmaFiberEquiv f).symm.symm p and currying uses p.2.val.
  erw [sigmaFiberLinearEquiv, LinearEquiv.trans_apply]
  let k : Σ k, {j // f j = k} := ⟨f i, ⟨i, rfl⟩⟩
  -- Reduce the same index projection in the argument of the inclusion.
  erw [lequivCongrLeft_lof R (M := β) (e := (Equiv.sigmaFiberEquiv f).symm) (k := k) rfl x x rfl]
  -- The underlying additive map of the linear currying equivalence is sigmaCurry.
  exact sigmaCurry_of (δ := fun k (j : {j // f j = k}) ↦ β j) k x

end DirectSum

/-- **Refining a decomposition by decompositions of its summands.** If `E` identifies the
external direct sum `⨁ i, N i` with `M`, and each `N i` is the internal direct sum of a family
`B i`, then `M` is the internal direct sum of the images of all the `B i j` in `M`, indexed by the
pairs `⟨i, j⟩`. -/
theorem LinearEquiv.isInternal_sigma_map {R ι M : Type*} [Semiring R] [DecidableEq ι]
    [AddCommMonoid M] [Module R M] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] {κ : ι → Type*} [∀ i, DecidableEq (κ i)]
    (E : (⨁ i, N i) ≃ₗ[R] M) {B : ∀ i, κ i → Submodule R (N i)}
    (hB : ∀ i, DirectSum.IsInternal (B i)) :
    DirectSum.IsInternal fun x : Σ i, κ i ↦
      (B x.1 x.2).map (E.toLinearMap ∘ₗ DirectSum.lof R ι N x.1) := by
  refine TauCeti.DirectSum.isInternal_of_lof (N := fun x : Σ i, κ i ↦ B x.1 x.2)
    (fun x ↦ Submodule.equivMapOfInjective (E.toLinearMap ∘ₗ DirectSum.lof R ι N x.1)
      (E.injective.comp (DirectSum.of_injective x.1)) _)
    ((DirectSum.sigmaLcurryEquiv R).trans ((DirectSum.congrLinearEquiv fun i ↦
      LinearEquiv.ofBijective (DirectSum.coeLinearMap (B i)) (hB i)).trans E)) fun x y ↦ ?_
  rw [Submodule.coe_equivMapOfInjective_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have h : DirectSum.sigmaLcurryEquiv R (δ := fun i j ↦ B i j)
        (DirectSum.lof R (Σ i, κ i) (fun x ↦ B x.1 x.2) x y) =
      DirectSum.lof R ι _ x.1 (DirectSum.lof R (κ x.1) (fun j ↦ B x.1 j) x.2 y) :=
    DirectSum.sigmaCurry_of (δ := fun i j ↦ B i j) x y
  rw [h, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  exact congrArg (fun z ↦ E (DirectSum.lof R ι N x.1 z))
    (DirectSum.coeLinearMap_lof (B x.1) x.2 y)
