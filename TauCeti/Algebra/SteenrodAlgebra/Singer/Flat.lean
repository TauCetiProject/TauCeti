/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.Singer.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic

/-!
# Flatness of the Singer construction: reduction to free modules

Let a ring `A`, such as the Steenrod algebra at a prime, act on the Singer constructions `R₊(M)` of
all `A`-modules `M`, naturally in `M`. If `R₊(F)` is flat for all free modules `F`, then `R₊(M)` is
flat for all flat modules `M`. As `R₊` commutes with filtered colimits, this is a consequence of
Lazard's theorem; the proof given here uses the equational criterion instead.

A linear relation between elements of `R₊(M)` lifts to a linear combination of elements of `R₊(F)`,
for a free module `F` with a map `F → M`. If the coefficient of `t_r` in this combination is not
zero, then it lies in the kernel of `F → M`, and `F → M` factors through a map from `F` to another
free module that kills it. After finitely many replacements of `F`, the combination is zero, so that
it is a relation in `R₊(F)`.

## Main results

* `TauCeti.SingerModule.balancedFlat_of_finsupp`: the reduction to free modules.
-/

public section

open Finset

universe u v

namespace TauCeti.SingerModule

/-- Let `A` act on the Singer constructions of all `A`-modules, such that linear maps induce linear
maps. If the Singer constructions of free modules are flat, then so is the Singer construction of a
flat module. -/
theorem balancedFlat_of_finsupp {A : Type u} [Ring A]
    [act : ∀ (M : Type (max u v)) [AddCommGroup M] [Module A M], Module A (SingerModule M)]
    (hmap : ∀ {M N : Type (max u v)} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      (f : M →ₗ[A] N) (a : A) (v : SingerModule M),
      mapAddHom f.toAddMonoidHom (a • v) = a • mapAddHom f.toAddMonoidHom v)
    (hfree : ∀ ι : Type (max u v), Module.BalancedFlat A (SingerModule (ι →₀ A)))
    (M : Type (max u v)) [AddCommGroup M] [Module A M] [Module.BalancedFlat A M] :
    Module.BalancedFlat A (SingerModule M) := by
  let map {M N : Type (max u v)} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      (f : M →ₗ[A] N) : SingerModule M →ₗ[A] SingerModule N :=
    { mapAddHom f.toAddMonoidHom with map_smul' := hmap f }
  have coeff_map {M N : Type (max u v)} [AddCommGroup M] [Module A M] [AddCommGroup N]
      [Module A N] (f : M →ₗ[A] N) (r : ℤ) (v : SingerModule M) :
      coeff r (map f v) = f (coeff r v) := coeff_mapAddHom _ _ _
  refine (Module.balancedFlat_iff_equational_criterion _ _).2 fun {n a v} hv ↦ ?_
  -- Lift `v` to `R₊(F)` for a free module `F` over `M`, and argue by induction on the number of
  -- degrees in the support of the relation in `R₊(F)`.
  suffices h : ∀ (k : ℕ) {ι : Type (max u v)} (p : (ι →₀ A) →ₗ[A] M)
      (w : Fin n → SingerModule (ι →₀ A)), (∀ j, map p (w j) = v j) →
      (support (∑ j, a j • w j)).card ≤ k → ∃ (m : ℕ) (b : Fin n → Fin m → A)
        (z : Fin m → SingerModule M), (∀ j, v j = ∑ i, b j i • z i) ∧ ∀ i, ∑ j, a j * b j i = 0 by
    choose w hw using fun j ↦ mapAddHom_surjective
      (f := (Finsupp.linearCombination A (id : M → M)).toAddMonoidHom)
      (Finsupp.linearCombination_id_surjective A M) (v j)
    exact h _ _ w hw le_rfl
  intro k
  induction k with
  | zero =>
    intro ι p w hw hk
    have hw₀ : ∑ j, a j • w j = 0 := by
      rw [← sum_single_coeff (∑ j, a j • w j), Finset.card_eq_zero.1 (Nat.le_zero.1 hk),
        Finset.sum_empty]
    obtain ⟨m, b, z, hz, hb⟩ :=
      (Module.balancedFlat_iff_equational_criterion _ _).1 (hfree ι) hw₀
    exact ⟨m, b, fun i ↦ map p (z i), fun j ↦ by simp [← hw, hz j], hb⟩
  | succ k ih =>
    intro ι p w hw hk
    obtain h₀ | ⟨r, hr⟩ := (support (∑ j, a j • w j)).eq_empty_or_nonempty
    · exact ih p w hw (by simp [h₀])
    have hp : p (coeff r (∑ j, a j • w j)) = 0 := by
      rw [← coeff_map, map_sum]
      simp [hw, hv]
    -- Map `F` to another free module over `M`, such that the degree `r` disappears.
    obtain ⟨l, q, p', rfl, hq⟩ := Module.BalancedFlat.exists_factorization_of_apply_eq_zero hp
    refine ih p' (fun j ↦ map q (w j)) (fun j ↦ ?_) ?_
    · rw [← hw]
      ext r
      simp [coeff_map]
    have hc : ∑ j, a j • map q (w j) = map q (∑ j, a j • w j) := by simp
    have := Finset.card_le_card (support_mapAddHom_subset_erase (f := q.toAddMonoidHom) hq)
    rw [Finset.card_erase_of_mem hr] at this
    rw [hc]
    exact this.trans (by lia)

end TauCeti.SingerModule
