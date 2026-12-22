/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Algebra.DirectSum.HomogeneousExtend

/-!
# Unipotent operators on tensor products of graded modules

Let `M` and `N` be modules graded by an abelian group `X`, let `a : S → X` be an injective map, and
let `T ν`, for `ν : S`, be operators on `M ⊗ N` which map `M_p ⊗ N_q` to
`M_(p - a ν) ⊗ N_(q + a ν)`. If `N` has only finitely many nonzero pieces, then only finitely many
`T ν` are nonzero (`InternalGrading.finite_support_of_shift`). If moreover `S = ι →₀ ℕ`, the map `a`
is additive and `T 0 = 1`, then the sum of the `T ν` is invertible
(`InternalGrading.isUnit_finsum_of_shift`).

This applies to the action of the components of the quasi-R-matrix of a quantum group on a tensor
product of weight modules.

## Main results

* `TauCeti.InternalGrading.tensorProduct_linearMap_ext`: linear maps on `M ⊗ N` agree if they agree
  on tensors of homogeneous elements.
* `TauCeti.InternalGrading.finite_support_of_shift`: only finitely many `T ν` are nonzero.
* `TauCeti.InternalGrading.isUnit_finsum_of_shift`: the sum of the `T ν` is invertible if `T 0 = 1`.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.InternalGrading

section Ext

variable {R M N P ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] [DecidableEq ι] [DecidableEq κ]

/-- Linear maps on a tensor product of graded modules agree if they agree on tensors of homogeneous
elements. -/
theorem tensorProduct_linearMap_ext (G : InternalGrading R M ι) (H : InternalGrading R N κ)
    {f g : M ⊗[R] N →ₗ[R] P}
    (h : ∀ p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, f (x ⊗ₜ y) = g (x ⊗ₜ y)) : f = g :=
  TensorProduct.ext (decompose_lhom_ext₂ G.piece H.piece h)

end Ext

section Finite

variable {R M N X S : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommGroup X] [DecidableEq X] (G : InternalGrading R M X)
  (H : InternalGrading R N X) {a : S → X}

/-- For injective `a`, only finitely many `ν` have `N_q ≠ 0` and `N_(q + a ν) ≠ 0` for some `q`. -/
private theorem finite_shift (ha : Function.Injective a) (hH : {q | H.piece q ≠ ⊥}.Finite) :
    {ν | ∃ q, H.piece q ≠ ⊥ ∧ H.piece (q + a ν) ≠ ⊥}.Finite := by
  refine ((hH.prod hH).image fun p => p.2 - p.1).preimage ha.injOn |>.subset ?_
  rintro ν ⟨q, h, h'⟩
  exact ⟨(q, q + a ν), ⟨h, h'⟩, add_sub_cancel_left _ _⟩

/-- Only finitely many operators `T ν` shifting the degree by `(-a ν, a ν)` are nonzero, if `a` is
injective and `N` has finitely many nonzero pieces. -/
theorem finite_support_of_shift {T : S → Module.End R (M ⊗[R] N)}
    (hT : ∀ ν p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, T ν (x ⊗ₜ y) ∈
      Submodule.map₂ (TensorProduct.mk R M N) (G.piece (p - a ν)) (H.piece (q + a ν)))
    (ha : Function.Injective a) (hH : {q | H.piece q ≠ ⊥}.Finite) :
    (Function.support T).Finite := by
  refine (H.finite_shift ha hH).subset fun ν hν => ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
  refine hν (G.tensorProduct_linearMap_ext H fun p q x hx y hy => ?_)
  by_cases hq : H.piece q = ⊥
  · rw [hq, Submodule.mem_bot] at hy
    simp [hy]
  · have := hT ν p q x hx y hy
    rw [h q hq, Submodule.map₂_bot_right, Submodule.mem_bot] at this
    simpa using this

end Finite

variable {R M N X ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup X] [DecidableEq X] (G : InternalGrading R M X)
  (H : InternalGrading R N X) {a : (ι →₀ ℕ) →+ X} {T : (ι →₀ ℕ) → Module.End R (M ⊗[R] N)}
  (hT : ∀ ν p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, T ν (x ⊗ₜ y) ∈
    Submodule.map₂ (TensorProduct.mk R M N) (G.piece (p - a ν)) (H.piece (q + a ν)))
include hT

/-- The sum of the operators `T ν` is invertible when `T 0 = 1`. -/
theorem isUnit_finsum_of_shift (ha : Function.Injective a) (hH : {q | H.piece q ≠ ⊥}.Finite)
    (h0 : T 0 = 1) : IsUnit (∑ᶠ ν, T ν) := by
  classical
  have hfin := G.finite_support_of_shift H (a := a) hT ha hH
  let s := hfin.toFinset.erase 0
  have hsum : ∑ᶠ ν, T ν = 1 + ∑ ν ∈ s, T ν := by
    rw [finsum_eq_sum_of_support_subset T (s := insert 0 hfin.toFinset) (by simp),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), h0, Finset.erase_insert_eq_erase]
  -- `W n p q` is the sum of the `M_(p - a ν) ⊗ N_(q + a ν)` with `ν` of degree at least `n`.
  let W (n : ℕ) (p q : X) : Submodule R (M ⊗[R] N) :=
    ⨆ (ν : ι →₀ ℕ) (_ : n ≤ ν.degree),
      Submodule.map₂ (TensorProduct.mk R M N) (G.piece (p - a ν)) (H.piece (q + a ν))
  have hpow (n : ℕ) : ∀ p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q,
      ((∑ ν ∈ s, T ν) ^ n) (x ⊗ₜ y) ∈ W n p q := by
    induction n with
    | zero =>
      intro p q x hx y hy
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Nat.zero_le _) ?_)
      simpa using Submodule.apply_mem_map₂ (TensorProduct.mk R M N) hx hy
    | succ n ih =>
      intro p q x hx y hy
      rw [pow_succ', mul_apply_eq_comp]
      refine (show W n p q ≤ (W (n + 1) p q).comap (∑ ν ∈ s, T ν) from ?_) (ih p q x hx y hy)
      refine iSup₂_le fun ν hν => Submodule.map₂_le.2 fun x hx y hy => ?_
      rw [Submodule.mem_comap, TensorProduct.mk_apply, LinearMap.sum_apply]
      refine sum_mem fun κ hκ => ?_
      refine Submodule.mem_iSup_of_mem (ν + κ) (Submodule.mem_iSup_of_mem ?_ ?_)
      · rw [map_add]
        have : κ.degree ≠ 0 := fun h =>
          Finset.ne_of_mem_erase hκ ((Finsupp.degree_eq_zero_iff κ).1 h)
        omega
      · have := hT κ _ _ x hx y hy
        simpa only [map_add, sub_sub, add_assoc] using this
  obtain ⟨B, hB⟩ := ((H.finite_shift (a := a) ha hH).image Finsupp.degree).bddAbove
  rw [hsum]
  refine IsNilpotent.isUnit_one_add ⟨B + 1, ?_⟩
  refine G.tensorProduct_linearMap_ext H fun p q x hx y hy => ?_
  by_cases hq : H.piece q = ⊥
  · rw [hq, Submodule.mem_bot] at hy
    simp [hy]
  · have hW : W (B + 1) p q = ⊥ := by
      refine iSup₂_eq_bot.2 fun ν hν => ?_
      have : H.piece (q + a ν) = ⊥ := by
        by_contra h
        have := hB (Set.mem_image_of_mem _ ⟨q, hq, h⟩)
        omega
      rw [this, Submodule.map₂_bot_right]
    have := hpow (B + 1) p q x hx y hy
    rw [hW, Submodule.mem_bot] at this
    rw [this, LinearMap.zero_apply]

end TauCeti.InternalGrading
