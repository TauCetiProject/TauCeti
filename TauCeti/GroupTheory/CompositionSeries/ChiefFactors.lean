/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.Prod
public import TauCeti.GroupTheory.NormalSubgroup.ChiefSeries

/-!
# Composition factors through chief factors

The composition factors of a finite group are the composition factors of its chief factors, taken
together: composition factors are additive along each step `s i ≤ s (i + 1)` of a chief series
from `⊥` to `⊤`. Every chief factor is a power `S^k` of a simple group `S`
(`TauCeti.ChiefSeries.exists_mulEquiv_pi`), whose composition length is `k`. Hence the composition
length `ℓ(G)` is the sum of the exponents `k` of the chief factors `S^k`. For instance `S₄` has the
chief factors `V₄ = C₂²`, `C₃` and `C₂`, so `ℓ(S₄) = 2 + 1 + 1 = 4`.

## Main results

* `TauCeti.ChiefSeries.compositionFactors_eq_sum`: the composition factors of `G` are the sum of
  those of the chief factors of a chief series from `⊥` to `⊤`.
* `TauCeti.ChiefSeries.compositionLength_eq_sum`: if the chief factors are the powers
  `S i ^ k i` of simple groups, then `ℓ(G) = ∑ i, k i`.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [Finite G]

/-- Along a monotone sequence of normal subgroups, the composition factors of the last term are
those of the first together with those of the successive quotients. -/
private theorem compositionFactors_last_eq_add_sum :
    ∀ {n : ℕ} (f : Fin (n + 1) → NormalSubgroup G), Monotone f →
      compositionFactors (f (Fin.last n) : Subgroup G) = compositionFactors (f 0 : Subgroup G) +
        ∑ i : Fin n, compositionFactors
          ((f i.succ : Subgroup G) ⧸ (f i.castSucc : Subgroup G).subgroupOf (f i.succ))
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    have ih := compositionFactors_last_eq_add_sum (fun i : Fin (n + 1) ↦ f i.castSucc)
      (hf.comp Fin.strictMono_castSucc.monotone)
    have step := compositionFactors_quotient_subgroupOf_add
      (Subtype.coe_le_coe.mpr (hf (Fin.castSucc_le_succ (Fin.last n))))
    rw [Fin.sum_univ_castSucc]
    -- The restricted sequence has the same terms and subquotients, up to the definitional
    -- equalities `(Fin.last n).succ = Fin.last (n + 1)` and `i.succ.castSucc = i.castSucc.succ`.
    exact step.symm.trans (by rw [ih, add_comm, add_assoc]; rfl)

namespace ChiefSeries

/-- The composition factors of a finite group are those of the chief factors
`s (i + 1) ⧸ s i` of a chief series `s` from `⊥` to `⊤`, taken together. -/
theorem compositionFactors_eq_sum (s : ChiefSeries G) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) :
    compositionFactors G = ∑ i : Fin s.length, compositionFactors
      ((s i.succ : Subgroup G) ⧸ (s i.castSucc : Subgroup G).subgroupOf (s i.succ)) := by
  -- The sequence runs from `⊥`, which has no composition factors, to `⊤ ≅ G`.
  simp only [RelSeries.head, RelSeries.last] at h₀ h₁
  have hbot : (s 0 : Subgroup G) = ⊥ := by simp [h₀]
  have htop : (s (Fin.last s.length) : Subgroup G) = ⊤ := by simp [h₁]
  have h := compositionFactors_last_eq_add_sum s s.strictMono.monotone
  rwa [compositionFactors_congr ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv),
    compositionFactors_congr (MulEquiv.subgroupCongr hbot),
    compositionFactors_eq_zero_iff (G := (⊥ : Subgroup G)).2 inferInstance, zero_add] at h

/-- The composition length of a finite group is the sum of the exponents of its chief factors:
if the chief factors `s (i + 1) ⧸ s i` of a chief series from `⊥` to `⊤` are the powers
`S i ^ k i` of simple groups, then `ℓ(G) = ∑ i, k i`. Such powers exist by
`TauCeti.ChiefSeries.exists_mulEquiv_pi`. -/
theorem compositionLength_eq_sum (s : ChiefSeries G) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤)
    {S : Fin s.length → Type*} [∀ i, Group (S i)] [∀ i, IsSimpleGroup (S i)]
    {k : Fin s.length → ℕ}
    (e : ∀ i, (s i.succ : Subgroup G) ⧸ (s i.castSucc : Subgroup G).subgroupOf (s i.succ) ≃*
      (Fin (k i) → S i)) :
    compositionLength G = ∑ i, k i := by
  rw [← card_compositionFactors, s.compositionFactors_eq_sum h₀ h₁, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [card_compositionFactors, compositionLength_eq_of_mulEquiv_fun (e i), Nat.card_fin]

end ChiefSeries

end TauCeti
