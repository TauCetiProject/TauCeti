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
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Unipotent operators on tensor products of graded modules

Let `M` and `N` be modules over a commutative semiring, graded by an abelian group `X`, let
`a : S → X` be a map with finite fibres, and let `T ν`, for `ν : S`, be operators on `M ⊗ N` which
map `M_p ⊗ N_q` to `M_(p - a ν) ⊗ N_(q + a ν)`. If `N` has only finitely many nonzero pieces, then
only finitely many `T ν` are nonzero (`InternalGrading.finite_support_of_shift`). If moreover `M` is
an additive commutative group, `S = ι →₀ ℕ`, the map `a` is additive and `T 0 = 1`, then the sum of
the `T ν` is invertible (`InternalGrading.isUnit_finsum_of_shift`).

This applies to the action of the components of the quasi-R-matrix of a quantum group on a tensor
product of weight modules.

## Main results

* `TauCeti.InternalGrading.finite_support_of_shift`: only finitely many `T ν` are nonzero, if `a`
  has finite fibres and `N` has finitely many nonzero pieces.
* `TauCeti.InternalGrading.isUnit_finsum_of_shift`: the sum of the `T ν` is invertible, if moreover
  `M` is an additive commutative group, `S = ι →₀ ℕ`, `a` is additive and `T 0 = 1`.
-/

public section

open scoped TensorProduct

namespace TauCeti.InternalGrading

section Finite

variable {R M N X S : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommGroup X] [DecidableEq X] (G : InternalGrading R M X)
  (H : InternalGrading R N X) {a : S → X}

/-- If `a` has finite fibres and `N` has finitely many nonzero pieces, then only finitely many `ν`
have `N_q ≠ 0` and `N_(q + a ν) ≠ 0` for some `q`. -/
private theorem finite_shift (ha : ∀ x, (a ⁻¹' {x}).Finite) (hH : {q | H.piece q ≠ ⊥}.Finite) :
    {ν | ∃ q, H.piece q ≠ ⊥ ∧ H.piece (q + a ν) ≠ ⊥}.Finite := by
  refine ((hH.image2 (· - ·) hH).preimage' fun x _ => ha x).subset ?_
  rintro ν ⟨q, h, h'⟩
  exact ⟨q + a ν, h', q, h, add_sub_cancel_left _ _⟩

/-- Only finitely many operators `T ν` shifting the degree by `(-a ν, a ν)` are nonzero, if `a` has
finite fibres and `N` has finitely many nonzero pieces. -/
theorem finite_support_of_shift {T : S → Module.End R (M ⊗[R] N)}
    (hT : ∀ ν p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, T ν (x ⊗ₜ y) ∈
      Submodule.map₂ (TensorProduct.mk R M N) (G.piece (p - a ν)) (H.piece (q + a ν)))
    (ha : ∀ x, (a ⁻¹' {x}).Finite) (hH : {q | H.piece q ≠ ⊥}.Finite) :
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

variable {R M N X ι : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommGroup X] [DecidableEq X] (G : InternalGrading R M X)
  (H : InternalGrading R N X) {a : (ι →₀ ℕ) →+ X} {T : (ι →₀ ℕ) → Module.End R (M ⊗[R] N)}
  (hT : ∀ ν p q, ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, T ν (x ⊗ₜ y) ∈
    Submodule.map₂ (TensorProduct.mk R M N) (G.piece (p - a ν)) (H.piece (q + a ν)))
include hT

/-- Let the operators `T ν`, for `ν : ι →₀ ℕ`, shift the degree by `(-a ν, a ν)`, where `a` is
additive and has finite fibres, let `N` have finitely many nonzero pieces, and let `M` be an
additive commutative group. If `T 0 = 1`, then the sum of the `T ν` is invertible. No additive
inverses are needed on `N` or on the scalars: those on `M` give them on `M ⊗ N`. -/
theorem isUnit_finsum_of_shift (ha : ∀ x, (a ⁻¹' {x}).Finite)
    (hH : {q | H.piece q ≠ ⊥}.Finite) (h0 : T 0 = 1) : IsUnit (∑ᶠ ν, T ν) := by
  classical
  have hfin := G.finite_support_of_shift H (a := a) hT ha hH
  let s := hfin.toFinset.erase 0
  have hsum : ∑ᶠ ν, T ν = 1 + ∑ ν ∈ s, T ν := by
    rw [← add_finsum_cond_ne 0 hfin, finsum_cond_ne T 0 hfin, h0]
  -- `W n p q` is the sum of the `M_(p - a ν) ⊗ N_(q + a ν)` with `ν` of degree at least `n`.
  let W (n : ℕ) (p q : X) : Submodule R (M ⊗[R] N) :=
    ⨆ (ν : ι →₀ ℕ) (_ : n ≤ ν.degree),
      Submodule.map₂ (TensorProduct.mk R M N) (G.piece (p - a ν)) (H.piece (q + a ν))
  have hstep (p q : X) (n : ℕ) : (W n p q).map (∑ ν ∈ s, T ν) ≤ W (n + 1) p q := by
    refine Submodule.map_le_iff_le_comap.2 (iSup₂_le fun ν hν => Submodule.map₂_le.2 ?_)
    intro x hx y hy
    rw [Submodule.mem_comap, TensorProduct.mk_apply, LinearMap.sum_apply]
    refine sum_mem fun κ hκ => Submodule.mem_iSup_of_mem (ν + κ) (Submodule.mem_iSup_of_mem ?_ ?_)
    · have : κ.degree ≠ 0 := fun h =>
        Finset.ne_of_mem_erase hκ ((Finsupp.degree_eq_zero_iff κ).1 h)
      rw [map_add]
      omega
    · simpa only [map_add, sub_sub, add_assoc] using hT κ _ _ x hx y hy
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
    have h : x ⊗ₜ[R] y ∈ W 0 p q := Submodule.mem_iSup_of_mem 0 <|
      Submodule.mem_iSup_of_mem (Nat.zero_le _) <| by
        simpa using Submodule.apply_mem_map₂ (TensorProduct.mk R M N) hx hy
    simpa only [zero_add, hW, Submodule.mem_bot, LinearMap.zero_apply] using
      Module.End.pow_apply_mem_of_map_le (F := fun n => W n p q) (hstep p q) h (B + 1)

end TauCeti.InternalGrading
