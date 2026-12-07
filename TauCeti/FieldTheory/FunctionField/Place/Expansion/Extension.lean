/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField

/-!
# Finite-order expansions in extensions of places

Let `F' / k'` be a field extension lying over `F / k`, with `F'` algebraic over `F`, and let `P'`
be a place of `F' / k'` lying over `P = P'.restrict k F` of `F / k`. Given elements
`u i ∈ 𝒪_{P'}` whose residues span `F'_{P'}` over `F_P` and a uniformizer `t` at `P'`, every
function regular at `P'` agrees modulo `P'.filtration n` with a finite combination
`∑_{m < n} ∑_i c_{m,i} u_i t ^ m` whose coefficients `c_{m,i}` are regular at `P`.

## Main results

* `TauCeti.Place.exists_sub_sum_mem_filtration`: finite-order expansion of a function regular at
  `P'` in terms of lifts of a spanning family of `F'_{P'} / F_P` and powers of a uniformizer at
  `P'`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.1.
-/

public section

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Algebra k F]
variable [Field k'] [Field F']
variable [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

variable (k F) (P' : Place k' F') [Algebra.IsIntegral F F']

/-- **Expansion to finite order.** If the residues of `u i ∈ 𝒪_{P'}` span the residue field of
`P'` over that of the place below, and `t` is a uniformizer at `P'`, then every function regular
at `P'` agrees to order `n` with a combination `∑_{m < n} ∑_i c_{m,i} u_i t ^ m` whose coefficients
are regular at the place below. -/
theorem exists_sub_sum_mem_filtration {ι : Type*} [Fintype ι] (u : ι → P'.integers)
    (hu : Submodule.span (P'.restrict k F).ResidueField
      (Set.range fun i ↦ IsLocalRing.residue P'.integers (u i)) = ⊤)
    {t : F'} (ht : P'.ord t = 1) (n : ℕ) {y : F'} (hy : y ∈ P'.integers) :
    ∃ c : ℕ → ι → (P'.restrict k F).integers,
      y - ∑ m ∈ Finset.range n, ∑ i, algebraMap F F' (c m i : F) * (u i : F') * t ^ m ∈
        P'.filtration n := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  induction n with
  | zero => exact ⟨0, by simpa [P'.mem_filtration_zero_iff] using hy⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    set z := y - ∑ m ∈ Finset.range n, ∑ i, algebraMap F F' (c m i : F) * (u i : F') * t ^ m
    have hw : z / t ^ n ∈ P'.integers := by
      rcases eq_or_ne z 0 with h | h
      · simp [h]
      · rw [P'.mem_integers_iff_ord_nonneg, P'.ord_div h (pow_ne_zero _ ht0), P'.ord_pow, ht]
        have := (P'.mem_filtration_iff_le_ord h).mp hc
        linarith
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
      (hu ▸ Submodule.mem_top : IsLocalRing.residue P'.integers ⟨_, hw⟩ ∈ Submodule.span _ _)
    choose d hd using fun i ↦ IsLocalRing.residue_surjective (r i)
    -- The residue of `z / t ^ n` is the residue of `∑ d_i u_i`.
    set W : P'.integers := ∑ i, algebraMap _ P'.integers (d i) * u i with hW
    have hWres : IsLocalRing.residue P'.integers ⟨_, hw⟩ = IsLocalRing.residue P'.integers W := by
      rw [← hr, hW, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, Algebra.smul_def, ← hd, IsLocalRing.ResidueField.algebraMap_residue]
    have hWcoe : (W : F') = ∑ i, algebraMap F F' (d i : F) * (u i : F') := by
      rw [hW]
      push_cast
      simp
    have h1 : (z / t ^ n - (W : F')) * t ^ n ∈ P'.filtration (1 + n) := by
      have := P'.mul_mem_filtration ((P'.residue_eq_iff_sub_mem_filtration_one).mp hWres)
        (P'.mem_filtration_ord (t ^ n))
      rwa [P'.ord_pow, ht, mul_one] at this
    refine ⟨Function.update c n d, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hm).ne]]
    convert h1 using 2
    · push_cast
      ring
    · rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ ht0), hWcoe, Finset.sum_mul]
      simp only [z]
      ring

end Place

end TauCeti
