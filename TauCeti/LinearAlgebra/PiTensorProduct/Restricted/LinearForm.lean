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
import TauCeti.LinearAlgebra.Dual.LinearIndependent

/-!
# Linear forms on a restricted tensor product

Let `W i` be modules over a commutative semiring `R` with reference vectors `w i`, and let
`⨂'ᵢ W i` be their restricted tensor product (`TauCeti.RestrictedTensor`). Linear forms `l i` on
the `W i` with `l i (w i) = 1` for almost all `i` have a product, the linear form

`⨂ₜ f ↦ ∏ᶠ i, l i (f i)`

on `⨂'ᵢ W i` (`RestrictedTensor.dualTprod`). This file gives a criterion for a linear form `ℓ` on
`⨂'ᵢ W i` to be a multiple of such a product. If all entries of a pure tensor but the one at `j` are
held fixed, `ℓ` becomes a linear form on `W j`. Suppose that for each `j` the forms on `W j`
obtained in this way are all multiples of one form `l j`, and that `l i (f₀ i) = 1` for all `i`, for
some pure tensor `⨂ₜ f₀`. Then `ℓ` is a multiple of the product of the `l i`. Over a field such a
normalization exists if `ℓ ≠ 0`.

This is how multiplicity one passes from local groups to a restricted product of them. If `ℓ`
transforms by a character under a subgroup of the product, then the forms on `W j` transform by a
character under a subgroup of the `j`th group, and for irreducible representations such forms are
often unique up to a scalar. Whittaker functionals of `GLₙ` are an example.

## Main definitions

* `TauCeti.RestrictedTensor.dualTprod`: the product of linear forms on the factors.

## Main results

* `TauCeti.RestrictedTensor.eq_smul_dualTprod`: if the forms obtained from `ℓ` on each `W j` are
  multiples of `l j`, and `l i (f₀ i) = 1` for all `i`, then `ℓ` is `ℓ (⨂ₜ f₀)` times the product of
  the `l i`.
* `TauCeti.RestrictedTensor.exists_mem_and_apply_eq_one`: over a field, if the forms obtained from a
  nonzero `ℓ` on each `W j` lie in a subspace `E j`, there are `l i` in `E i` and a pure tensor
  `⨂ₜ f₀` with `l i (f₀ i) = 1` for all `i`.
* `TauCeti.RestrictedTensor.rank_submodule_dual_le_one_of_forall_comp_tprodUpdate_mem`: a space of
  linear forms has rank at most one if its forms in each variable lie in a space of rank at most
  one.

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
def dualTprod (l : ∀ i, Dual R (W i)) (hl : {i | l i (w i) ≠ 1}.Finite) :
    Dual R (RestrictedTensor R W w) :=
  mulForm ∘ₗ mapAlmost l hl

/-- The product of linear forms is computed factorwise on pure tensors. -/
@[simp]
theorem dualTprod_tprod (l : ∀ i, Dual R (W i)) (hl : {i | l i (w i) ≠ 1}.Finite) (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) : dualTprod l hl (tprod R w f hf) = ∏ᶠ i, l i (f i) := by
  rw [dualTprod, LinearMap.comp_apply, mapAlmost_tprod, mulForm_tprod]

/-- A nonzero linear form on a restricted tensor product is nonzero at some pure tensor. -/
theorem exists_apply_tprod_ne_zero {ℓ : Dual R (RestrictedTensor R W w)} (h0 : ℓ ≠ 0) :
    ∃ f hf, ℓ (tprod R w f hf) ≠ 0 := by
  by_contra! h
  exact h0 (hom_ext_tprod h)

/-- **A linear form on a restricted tensor product which is a multiple of `l j` in the `j`th
variable, for every `j`, is a multiple of the product of the `l i`**, provided that there is a pure
tensor `⨂ₜ f₀` with `l i (f₀ i) = 1` for all `i`. The factor is the value of the form at `⨂ₜ f₀`. -/
theorem eq_smul_dualTprod {ℓ : Dual R (RestrictedTensor R W w)} {l : ∀ i, Dual R (W i)}
    (hℓ : ∀ f hf j, ∃ a : R, ℓ ∘ₗ tprodUpdate R f hf j = a • l j) {f₀ : ∀ i, W i}
    (hf₀ : {i | f₀ i ≠ w i}.Finite) (h₀ : ∀ i, l i (f₀ i) = 1) :
    ℓ = ℓ (tprod R w f₀ hf₀) •
      dualTprod l (hf₀.subset fun i hi h ↦ hi (by rw [← h, h₀])) := by
  have hsupp {f : ∀ i, W i} (hf : {i | f i ≠ w i}.Finite) :
      Function.HasFiniteMulSupport fun i ↦ l i (f i) :=
    finite_setOf_map_ne l (hf₀.subset fun i hi h ↦ hi (by rw [← h, h₀])) hf
  refine hom_ext_tprod (hf₀.induction_update (by simp [h₀]) fun f hf j ih ↦ ?_)
  -- Changing one entry of a pure tensor from `f₀ j` to `f j` multiplies the value of `ℓ` by
  -- `l j (f j)`.
  have hstep : ℓ (tprod R w f hf) = l j (f j) * ℓ (tprodUpdate R f hf j (f₀ j)) := by
    obtain ⟨a, ha⟩ := hℓ f hf j
    have h (x : W j) : ℓ (tprodUpdate R f hf j x) = a * l j x := LinearMap.congr_fun ha x
    rw [← tprodUpdate_self f hf j, h, h, h₀, mul_one, mul_comm]
  rw [hstep, tprodUpdate_apply, ih]
  simp only [LinearMap.smul_apply, dualTprod_tprod, smul_eq_mul]
  rw [mul_left_comm, ← mul_finprod_cond_ne j (hsupp hf),
    ← mul_finprod_cond_ne j (hsupp (hf.setOf_update_ne j _)), Function.update_self, h₀, one_mul]
  congr 2
  exact finprod_congr fun i ↦ finprod_congr fun hi ↦ by rw [Function.update_of_ne hi]

/-- A product of nonzero linear forms on the factors is nonzero. -/
theorem dualTprod_ne_zero [Nontrivial R] [NoZeroDivisors R] {l : ∀ i, Dual R (W i)}
    (hl : {i | l i (w i) ≠ 1}.Finite) (h0 : ∀ i, l i ≠ 0) : dualTprod l hl ≠ 0 := by
  classical
  choose x hx using fun i ↦ DFunLike.ne_iff.1 (h0 i)
  -- The product is nonzero on the references, changed at the places where they are not normalised.
  have hf : {i | (if l i (w i) = 1 then w i else x i) ≠ w i}.Finite :=
    hl.subset fun i hi h ↦ hi (ite_eq_left h)
  refine fun h ↦ absurd (LinearMap.congr_fun h (tprod R w _ hf)) ?_
  rw [dualTprod_tprod]
  refine finprod_ne_zero fun i ↦ ?_
  split_ifs with hi
  · simp [hi]
  · simpa using hx i

end Product

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module R (W i)] {w : ∀ i, W i} {E : ∀ i, Submodule R (Dual R (W i))}

/-- **Factorization of a linear form from multiplicity one in each variable.** Suppose that the
forms which `ℓ` gives in the `j`th variable lie in a space `E j` of rank at most one, for every `j`.
If `l i` in `E i` and a pure tensor `⨂ₜ f₀` satisfy `l i (f₀ i) = 1` for all `i`, then `ℓ` is
`ℓ (⨂ₜ f₀)` times the product of the `l i`. -/
theorem eq_smul_dualTprod_of_rank_le_one (hE : ∀ i, Module.rank R (E i) ≤ 1)
    {ℓ : Dual R (RestrictedTensor R W w)} (hℓ : ∀ f hf j, ℓ ∘ₗ tprodUpdate R f hf j ∈ E j)
    {l : ∀ i, Dual R (W i)} (hl : ∀ i, l i ∈ E i) {f₀ : ∀ i, W i}
    (hf₀ : {i | f₀ i ≠ w i}.Finite) (h₀ : ∀ i, l i (f₀ i) = 1) :
    ℓ = ℓ (tprod R w f₀ hf₀) •
      dualTprod l (hf₀.subset fun i hi h ↦ hi (by rw [← h, h₀])) :=
  eq_smul_dualTprod (fun f hf j ↦ ⟨_, by
    simpa [h₀] using
      Module.Dual.apply_smul_eq_apply_smul_of_rank_le_one (hE j) (hl j) (hℓ f hf j) (f₀ j)⟩) hf₀ h₀

/-- **Multiplicity one for a restricted tensor product.** Let `L` be a space of linear forms on the
restricted tensor product such that the forms in the `j`th variable obtained from the elements of
`L` lie in a space of rank at most one, for every `j`. Then `L` has rank at most one. -/
theorem rank_submodule_dual_le_one_of_forall_comp_tprodUpdate_mem
    (hE : ∀ i, Module.rank R (E i) ≤ 1)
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
  refine hom_ext_tprod (hf₀.induction_update (by simp [mul_comm]) fun f hf j ih ↦ ?_)
  have hstep (m : L) : ℓ.val (tprod R w f₀ hf₀) * m.val (tprod R w f hf) =
      m.val (tprodUpdate R f hf j (f₀ j)) * ℓ.val (tprodUpdate R f₀ hf₀ j (f j)) := by
    simpa using LinearMap.congr_fun (Module.Dual.apply_smul_eq_apply_smul_of_rank_le_one (hE j)
      (hL ℓ ℓ.property f₀ hf₀ j) (hL m m.property f hf j) (f₀ j)) (f j)
  have h1 := hstep ℓ
  have h2 := hstep ℓ'
  simp only [LinearMap.smul_apply, smul_eq_mul, tprodUpdate_apply] at ih h1 h2 ⊢
  refine mul_left_cancel₀ h₀ ?_
  linear_combination ℓ.val (tprod R w f₀ hf₀) * h2 - ℓ'.val (tprod R w f₀ hf₀) * h1 +
    ℓ.val (tprod R w (Function.update f₀ j (f j)) (hf₀.setOf_update_ne j _)) * ih

end Domain

/-- **A nonzero linear form on a restricted tensor product over a field gives linear forms on the
factors.** If all the forms in the `j`th variable obtained from it lie in a subspace `E j`, for
every `j`, then there are forms `l i` in `E i` and a pure tensor `⨂ₜ f₀` with `l i (f₀ i) = 1` for
all `i`. -/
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
