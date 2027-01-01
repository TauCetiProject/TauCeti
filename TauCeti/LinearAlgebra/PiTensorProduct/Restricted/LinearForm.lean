/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Update
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.LinearCombination

/-!
# Linear forms on a restricted tensor product

Let `W i` be modules over a commutative semiring `R` with reference vectors `w i`, and let
`⨂'ᵢ W i` be their restricted tensor product (`TauCeti.RestrictedTensor`). Linear forms `l i` on
the `W i` with `l i (w i) = 1` for almost all `i` have a product, the linear form

`⨂ₜ f ↦ ∏ᶠ i, l i (f i)`

on `⨂'ᵢ W i` (`RestrictedTensor.dualProd`). This file gives a criterion for a linear form `ℓ` on
`⨂'ᵢ W i` to be a multiple of such a product. If all entries of a pure tensor but the one at `j` are
held fixed, `ℓ` becomes a linear form on `W j`. Suppose that for each `j` the forms on `W j`
obtained in this way are all multiples of one form. Then `ℓ` is a multiple of a product.

This is how multiplicity one passes from local groups to a restricted product of them. If `ℓ`
transforms by a character under a subgroup of the product, then the forms on `W j` transform by a
character under a subgroup of the `j`th group, and for irreducible representations such forms are
often unique up to a scalar. Whittaker functionals of `GLₙ` are an example.

## Main definitions

* `TauCeti.RestrictedTensor.dualProd`: the product of linear forms on the factors.

## Main results

* `TauCeti.RestrictedTensor.eq_smul_dualProd`: if the forms obtained from `ℓ` on each `W j` are
  multiples of `l j`, and `l i (f₀ i) = 1` for all `i`, then `ℓ` is `ℓ (⨂ₜ f₀)` times the product of
  the `l i`.
* `TauCeti.RestrictedTensor.exists_mem_and_apply_eq_one`: over a field, a nonzero `ℓ` gives such
  `l` and `f₀`.
* `TauCeti.RestrictedTensor.rank_le_one`: local spaces of rank at most one give a global space of
  rank at most one.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2, for
  restricted tensor products.
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace TauCeti.RestrictedTensor

variable {ι : Type*} [DecidableEq ι]

section Product

variable {R : Type*} [CommSemiring R] {W : ι → Type*} [∀ i, AddCommMonoid (W i)]
  [∀ i, Module R (W i)] {w : ∀ i, W i}

/-- The multiplication map `⨂'ᵢ R → R` for the references `1`. -/
private def mulForm : Dual R (RestrictedTensor R (fun _ : ι ↦ R) fun _ ↦ 1) :=
  lift (fun S ↦ PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R S R)) fun S T h x ↦ by
    refine LinearMap.congr_fun (f := PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R T R) ∘ₗ
      stageMap R (fun _ ↦ (1 : R)) h) (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_) x
    have h1 : ∀ i ∈ T, i ∉ S → Function.updateFinset (fun _ ↦ (1 : R)) S f i = 1 :=
      fun i _ hi ↦ Function.updateFinset_apply_of_notMem hi
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, stageMap_tprod,
      PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, Finset.restrict_def]
    rw [Finset.prod_coe_sort T (Function.updateFinset (fun _ ↦ (1 : R)) S f),
      ← Finset.prod_subset h h1, ← Finset.prod_coe_sort S]
    simp

private theorem mulForm_tprod (a : ι → R) (ha : {i | a i ≠ 1}.Finite) :
    mulForm (tprod R (fun _ ↦ (1 : R)) a ha) = ∏ᶠ i, a i := by
  rw [tprod_eq_ofFinite a ha ha.toFinset fun i hi ↦ by simpa using hi, mulForm, lift_ofFinite,
    PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, Finset.prod_coe_sort _ a]
  exact (finprod_eq_prod_of_mulSupport_subset _ (by simp [Function.mulSupport])).symm

/-- **The product of linear forms on the factors**: for linear forms `l i` on `W i` with
`l i (w i) = 1` for almost all `i`, the linear form `⨂ₜ f ↦ ∏ᶠ i, l i (f i)` on the restricted
tensor product. -/
def dualProd (l : ∀ i, Dual R (W i)) (hl : {i | l i (w i) ≠ 1}.Finite) :
    Dual R (RestrictedTensor R W w) :=
  mulForm ∘ₗ mapAlmost l hl

/-- The product of linear forms is computed factorwise on pure tensors. -/
@[simp]
theorem dualProd_tprod (l : ∀ i, Dual R (W i)) (hl : {i | l i (w i) ≠ 1}.Finite) (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) : dualProd l hl (tprod R w f hf) = ∏ᶠ i, l i (f i) := by
  rw [dualProd, LinearMap.comp_apply, mapAlmost_tprod, mulForm_tprod]

/-- **Induction on the number of entries in which a family differs from a fixed one**: if a property
of families `f` which differ from `w` in finitely many entries holds for `f₀`, and holds for `f`
whenever it holds after one entry of `f` is replaced by that of `f₀`, then it holds for all `f`. -/
private theorem update_induction {W : ι → Type*} {w f₀ : ∀ i, W i}
    {P : ∀ f : ∀ i, W i, {i | f i ≠ w i}.Finite → Prop} (hf₀ : {i | f₀ i ≠ w i}.Finite)
    (base : P f₀ hf₀)
    (step : ∀ f hf j, P (Function.update f j (f₀ j)) (hf.setOf_update_ne j _) → P f hf)
    (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) : P f hf := by
  have hfin : {i | f i ≠ f₀ i}.Finite := (hf.union hf₀).subset fun i hi ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (h.1.trans h.2.symm)
  generalize hS : hfin.toFinset = S
  replace hS (i : ι) : f i ≠ f₀ i ↔ i ∈ S := by simp [← hS]
  clear hfin
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain rfl : f = f₀ := funext fun i ↦ by simpa using hS i
    exact base
  | insert j S hj ih =>
    refine step f hf j (ih _ _ fun i ↦ ?_)
    obtain rfl | hij := eq_or_ne i j
    · simp [hj]
    · simpa [hij] using hS i

/-- A nonzero linear form on a restricted tensor product is nonzero at some pure tensor. -/
theorem exists_apply_tprod_ne_zero {ℓ : Dual R (RestrictedTensor R W w)} (h0 : ℓ ≠ 0) :
    ∃ f hf, ℓ (tprod R w f hf) ≠ 0 := by
  by_contra! h
  exact h0 (hom_ext_tprod h)

/-- **A linear form on a restricted tensor product which is a multiple of `l j` in the `j`th
variable, for every `j`, is a multiple of the product of the `l i`.** The factor is its value at a
pure tensor `⨂ₜ f₀` with `l i (f₀ i) = 1` for all `i`. -/
theorem eq_smul_dualProd {ℓ : Dual R (RestrictedTensor R W w)} {l : ∀ i, Dual R (W i)}
    (hℓ : ∀ f hf j, ∃ a : R, ℓ ∘ₗ tprodUpdate R f hf j = a • l j) {f₀ : ∀ i, W i}
    (hf₀ : {i | f₀ i ≠ w i}.Finite) (h₀ : ∀ i, l i (f₀ i) = 1) :
    ℓ = ℓ (tprod R w f₀ hf₀) •
      dualProd l (hf₀.subset fun i hi h ↦ hi (by rw [← h, h₀])) := by
  have hsupp {f : ∀ i, W i} (hf : {i | f i ≠ w i}.Finite) :
      Function.HasFiniteMulSupport fun i ↦ l i (f i) :=
    (hf.union hf₀).subset fun i hi ↦ by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hi (by simp only [h.1, ← h.2, h₀])
  refine hom_ext_tprod (update_induction hf₀ (by simp [h₀]) fun f hf j ih ↦ ?_)
  -- Changing one entry of a pure tensor from `f₀ j` to `f j` multiplies the value of `ℓ` by
  -- `l j (f j)`.
  have hstep : ℓ (tprod R w f hf) = l j (f j) * ℓ (tprodUpdate R f hf j (f₀ j)) := by
    obtain ⟨a, ha⟩ := hℓ f hf j
    have h (x : W j) : ℓ (tprodUpdate R f hf j x) = a * l j x := LinearMap.congr_fun ha x
    rw [← tprodUpdate_self f hf j, h, h, h₀, mul_one, mul_comm]
  rw [hstep, tprodUpdate_apply, ih]
  simp only [LinearMap.smul_apply, dualProd_tprod, smul_eq_mul]
  rw [mul_left_comm, ← mul_finprod_cond_ne j (hsupp hf),
    ← mul_finprod_cond_ne j (hsupp (hf.setOf_update_ne j _)), Function.update_self, h₀, one_mul]
  congr 2
  exact finprod_congr fun i ↦ finprod_congr fun hi ↦ by rw [Function.update_of_ne hi]

/-- A product of nonzero linear forms on the factors is nonzero. -/
theorem dualProd_ne_zero [Nontrivial R] [NoZeroDivisors R] {l : ∀ i, Dual R (W i)}
    (hl : {i | l i (w i) ≠ 1}.Finite) (h0 : ∀ i, l i ≠ 0) : dualProd l hl ≠ 0 := by
  classical
  choose x hx using fun i ↦ DFunLike.ne_iff.1 (h0 i)
  -- The product is nonzero on the references, changed at the places where they are not normalised.
  have hf : {i | (if l i (w i) = 1 then w i else x i) ≠ w i}.Finite :=
    hl.subset fun i hi h ↦ hi (ite_eq_left h)
  refine fun h ↦ absurd (LinearMap.congr_fun h (tprod R w _ hf)) ?_
  rw [dualProd_tprod]
  refine finprod_induction (· ≠ (0 : R)) one_ne_zero (fun _ _ ↦ mul_ne_zero) fun i ↦ ?_
  split_ifs with hi
  · simp [hi]
  · simpa using hx i

end Product

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module R (W i)] {w : ∀ i, W i} {E : ∀ i, Submodule R (Dual R (W i))}

/-- Two linear forms in a space of rank at most one are proportional, with the values at a vector
as factors. -/
private theorem apply_smul_eq_of_rank_le_one {V : Type*} [AddCommGroup V] [Module R V]
    {E : Submodule R (Dual R V)} (hE : Module.rank R E ≤ 1) {l l' : Dual R V} (hl : l ∈ E)
    (hl' : l' ∈ E) {v : V} (hv : l v ≠ 0) : l v • l' = l' v • l := by
  have h : ¬ LinearIndependent R ![(⟨l, hl⟩ : E), ⟨l', hl'⟩] := fun h ↦ by
    simpa using h.cardinal_lift_le_rank.trans (Cardinal.lift_le_one_iff.2 hE)
  rw [LinearIndependent.pair_iff (R := R) (M := E)] at h
  push Not at h
  obtain ⟨s, t, hst, h0⟩ := h
  replace hst : s • l + t • l' = 0 := congrArg Subtype.val hst
  have hst' (x : V) : s * l x + t * l' x = 0 := LinearMap.congr_fun hst x
  have ht : t ≠ 0 := fun ht ↦ h0 (by simpa [ht, hv] using hst' v) ht
  refine LinearMap.ext fun x ↦ mul_left_cancel₀ ht ?_
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linear_combination l v * hst' x - l x * hst' v

/-- **A linear form on a restricted tensor product is a product, up to a scalar, if the forms it
gives in one variable lie in spaces `E j` of rank at most one.** -/
theorem eq_smul_dualProd_of_rank_le_one (hE : ∀ i, Module.rank R (E i) ≤ 1)
    {ℓ : Dual R (RestrictedTensor R W w)} (hℓ : ∀ f hf j, ℓ ∘ₗ tprodUpdate R f hf j ∈ E j)
    {l : ∀ i, Dual R (W i)} (hl : ∀ i, l i ∈ E i) {f₀ : ∀ i, W i}
    (hf₀ : {i | f₀ i ≠ w i}.Finite) (h₀ : ∀ i, l i (f₀ i) = 1) :
    ℓ = ℓ (tprod R w f₀ hf₀) •
      dualProd l (hf₀.subset fun i hi h ↦ hi (by rw [← h, h₀])) :=
  eq_smul_dualProd (fun f hf j ↦ ⟨_, by
    simpa [h₀] using apply_smul_eq_of_rank_le_one (hE j) (hl j) (hℓ f hf j) (v := f₀ j)
      (by simp [h₀])⟩) hf₀ h₀

/-- **Multiplicity one for a restricted tensor product.** Let `L` be a space of linear forms on the
restricted tensor product such that the forms in the `j`th variable obtained from the elements of
`L` lie in a space of rank at most one, for every `j`. Then `L` has rank at most one. -/
theorem rank_le_one (hE : ∀ i, Module.rank R (E i) ≤ 1)
    {L : Submodule R (Dual R (RestrictedTensor R W w))}
    (hL : ∀ ℓ ∈ L, ∀ f hf j, ℓ ∘ₗ tprodUpdate R f hf j ∈ E j) : Module.rank R L ≤ 1 := by
  by_contra! h
  obtain ⟨ℓ, hℓ0⟩ : ∃ ℓ : L, ℓ ≠ 0 := by
    have := (rank_pos_iff_nontrivial (R := R) (M := L)).1 (zero_lt_one.trans h)
    exact exists_ne 0
  obtain ⟨ℓ', hℓ'⟩ := exists_linearIndependent_pair_of_one_lt_rank (R := R) (M := L) h hℓ0
  obtain ⟨f₀, hf₀, h₀⟩ := exists_apply_tprod_ne_zero fun h ↦ hℓ0 (Subtype.ext h)
  -- It is enough that `ℓ (⨂ₜ f₀) • ℓ' = ℓ' (⨂ₜ f₀) • ℓ`. Both sides are multiples of the same form
  -- in every variable.
  refine h₀ (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hℓ' (ℓ'.val (tprod R w f₀ hf₀)) _
    (Subtype.ext ?_)).2)
  suffices ℓ.val (tprod R w f₀ hf₀) • ℓ'.val = ℓ'.val (tprod R w f₀ hf₀) • ℓ.val by
    simp [this]
  refine hom_ext_tprod (update_induction hf₀ (by simp [mul_comm]) fun f hf j ih ↦ ?_)
  have hstep (m : L) : ℓ.val (tprod R w f₀ hf₀) * m.val (tprod R w f hf) =
      m.val (tprodUpdate R f hf j (f₀ j)) * ℓ.val (tprodUpdate R f₀ hf₀ j (f j)) := by
    simpa using LinearMap.congr_fun (apply_smul_eq_of_rank_le_one (hE j)
      (hL ℓ ℓ.property f₀ hf₀ j) (hL m m.property f hf j) (v := f₀ j) (by simpa using h₀)) (f j)
  have h1 := hstep ℓ
  have h2 := hstep ℓ'
  simp only [LinearMap.smul_apply, smul_eq_mul, tprodUpdate_apply] at ih h1 h2 ⊢
  refine mul_left_cancel₀ h₀ ?_
  linear_combination ℓ.val (tprod R w f₀ hf₀) * h2 - ℓ'.val (tprod R w f₀ hf₀) * h1 +
    ℓ.val (tprod R w (Function.update f₀ j (f j)) (hf₀.setOf_update_ne j _)) * ih

end Domain

/-- **A nonzero linear form on a restricted tensor product over a field gives linear forms on the
factors.** If the form is `ℓ`, they are the forms in one variable obtained from a pure tensor
`⨂ₜ f₀` with `ℓ (⨂ₜ f₀) ≠ 0`, normalised to take the value `1` at `f₀ i`. So they lie in any given
subspaces which contain all the forms in one variable obtained from `ℓ`. -/
theorem exists_mem_and_apply_eq_one {k : Type*} [Field k] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] {w : ∀ i, W i}
    {E : ∀ i, Submodule k (Dual k (W i))} {ℓ : Dual k (RestrictedTensor k W w)} (h0 : ℓ ≠ 0)
    (hℓ : ∀ f hf j, ℓ ∘ₗ tprodUpdate k f hf j ∈ E j) :
    ∃ (l : ∀ i, Dual k (W i)) (f₀ : ∀ i, W i), {i | f₀ i ≠ w i}.Finite ∧
      ∀ i, l i ∈ E i ∧ l i (f₀ i) = 1 := by
  obtain ⟨f₀, hf₀, h⟩ := exists_apply_tprod_ne_zero h0
  exact ⟨fun i ↦ (ℓ (tprod k w f₀ hf₀))⁻¹ • ℓ ∘ₗ tprodUpdate k f₀ hf₀ i, f₀, hf₀, fun i ↦
    ⟨(E i).smul_mem _ (hℓ f₀ hf₀ i), by simp [h]⟩⟩

end TauCeti.RestrictedTensor
