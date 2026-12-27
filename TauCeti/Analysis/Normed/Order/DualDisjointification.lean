/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.ContinuousMap.DisjointNorming
public import TauCeti.Analysis.Normed.Order.Lattice.Dual
import TauCeti.Analysis.Normed.Order.PrincipalIdeal.ContinuousMap
import Mathlib.Tactic.Linarith

/-!
# Disjoint norming sequences in Banach lattices

Suppose positive functionals fₙ on a real Banach lattice admit arbitrarily large finite
pairwise disjoint subfamilies and satisfy δ ≤ fₙ(u₀) for one u₀ ≥ 0 and δ > 0. Then some
subsequence f_{ν(j)} admits pairwise disjoint tests vⱼ in [0,u₀] with f_{ν(j)}(vⱼ) ≥ δ/8.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 2.33.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, the original proof (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Prop233.lean>
-/

public section

open Set

namespace TauCeti

universe u

variable {E : Type u} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E]

private theorem exists_disjoint_norming_of_compact_interval_representation
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (T : C(K, ℝ) →L[ℝ] E)
    (hinf : ∀ x y, T (x ⊓ y) = T x ⊓ T y)
    (hsurj : ∀ w, SurjOn T (Icc 0 w) (Icc 0 (T w)))
    (f : ℕ → LatticeDual E) (hfpos : ∀ n, 0 ≤ f n) {δ : ℝ} (hδ : 0 < δ) (hf : ∀ n, δ ≤ f n (T 1))
    (hfd : ∀ N : ℕ, ∃ P : Finset ℕ, P.card = N ∧ Set.Pairwise (P : Set ℕ)
      (fun a b ↦ ∀ w : E, 0 ≤ w → ∀ r : ℝ, 0 < r →
        ∃ x ∈ Icc 0 w, f a x + f b (w - x) < r)) :
    ∃ (ν : ℕ → ℕ) (v : ℕ → E), StrictMono ν ∧
      (∀ j, v j ∈ Icc 0 (T 1)) ∧ Pairwise (fun i j ↦ v i ⊓ v j = 0) ∧
      ∀ j, δ / 8 ≤ f (ν j) (v j) := by
  have hmono : Monotone T := by
    intro a b hab
    rw [← inf_eq_left, ← hinf, inf_eq_left.2 hab]
  have hTpos {x : C(K, ℝ)} (hx : 0 ≤ x) : 0 ≤ T x := by
    simpa only [map_zero] using hmono hx
  have hpos (n : ℕ) : 0 < f n (T 1) := hδ.trans_le (hf n)
  let ψ (n : ℕ) : C(K, ℝ) →P[ℝ] ℝ :=
    PositiveContinuousLinearMap.mk₀ ((f n (T 1))⁻¹ • (LatticeDual.toStrongDual (f n)).comp T)
      (fun x hx ↦ mul_nonneg (inv_nonneg.2 (hpos n).le) (LatticeDual.apply_nonneg (hfpos n) (hTpos hx)))
  have hψ (n : ℕ) (x : C(K, ℝ)) : ψ n x = f n (T x) / f n (T 1) := by
    simp only [ψ, PositiveContinuousLinearMap.mk₀_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, LatticeDual.toStrongDual_apply, smul_eq_mul, inv_mul_eq_div]
  have hψone (n : ℕ) : ψ n 1 = 1 := by rw [hψ, div_self (hpos n).ne']
  obtain ⟨ν, v, hν, hv, hdis, hnorm⟩ :=
    exists_disjoint_norming_continuousMap ψ hψone (fun N ↦ by
      obtain ⟨P, hP, hpair⟩ := hfd N
      refine ⟨P, hP, fun a ha b hb hab w hw r hr ↦ ?_⟩
      obtain ⟨x, hx, hxlt⟩ := hpair ha hb hab (T w) (hTpos hw) (r * δ) (mul_pos hr hδ)
      obtain ⟨y, hy, rfl⟩ := hsurj w hx
      refine ⟨y, hy, ?_⟩
      rw [hψ, hψ, map_sub]
      calc f a (T y) / f a (T 1) + f b (T w - T y) / f b (T 1)
          ≤ f a (T y) / δ + f b (T w - T y) / δ :=
            add_le_add (div_le_div_of_nonneg_left (LatticeDual.apply_nonneg (hfpos a) hx.1) hδ (hf a))
              (div_le_div_of_nonneg_left (LatticeDual.apply_nonneg (hfpos b) (sub_nonneg.2 hx.2)) hδ (hf b))
        _ < r := by rwa [← add_div, div_lt_iff₀ hδ])
  refine ⟨ν, fun j ↦ T (v j), hν, fun j ↦ ⟨hTpos (hv j).1, hmono (hv j).2⟩, ?_, ?_⟩
  · intro i j hij
    rw [← hinf, hdis hij, map_zero]
  · intro j
    have h := hnorm j
    rw [hψ, le_div_iff₀ (hpos _)] at h
    linarith [hf (ν j)]

/-- **Proposition 2.33.** A sequence of positive functionals which contains arbitrarily large
pairwise disjoint subfamilies and satisfies `δ ≤ f n u₀` for every n, with `0 < δ` and `0 ≤ u₀`,
admits a subsequence indexed by a strictly increasing ν and pairwise disjoint vectors
`v j ∈ Icc 0 u₀` such that `δ / 8 ≤ f (ν j) (v j)` for every j. -/
theorem exists_disjoint_norming_subsequence [HasSolidNorm E] [PosSMulMono ℝ E] [CompleteSpace E]
    (f : ℕ → LatticeDual E) (hpos : ∀ n, 0 ≤ f n) {u₀ : E} (hu₀ : 0 ≤ u₀) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ n, δ ≤ f n u₀)
    (hfd : ∀ N : ℕ, ∃ P : Finset ℕ, P.card = N ∧ Set.Pairwise (P : Set ℕ)
      (fun a b ↦ f a ⊓ f b = 0)) :
    ∃ (ν : ℕ → ℕ) (v : ℕ → E), StrictMono ν ∧
      (∀ j, v j ∈ Icc 0 u₀) ∧ Pairwise (fun i j ↦ v i ⊓ v j = 0) ∧
      ∀ j, δ / 8 ≤ f (ν j) (v j) := by
  have hne : u₀ ≠ 0 := by
    intro h
    have h₀ := hf 0
    rw [h, map_zero] at h₀
    exact hδ.not_ge h₀
  obtain ⟨K, _, _, _, T, _, hone, hinf, hsurj⟩ := exists_compact_interval_representation hu₀ hne
  simp only [← hone] at hf ⊢
  refine exists_disjoint_norming_of_compact_interval_representation T hinf hsurj f hpos hδ hf
    fun N ↦ ?_
  obtain ⟨P, hP, hdis⟩ := hfd N
  refine ⟨P, hP, fun a ha b hb hab w hw r hr ↦ ?_⟩
  apply LatticeDual.exists_add_lt_of_inf_apply_lt hw
  rwa [hdis ha hb hab, LatticeDual.zero_apply]

end TauCeti
