/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Domain

/-!
# Ordering generators by domains positive on the old regions

A Heegaard move such as a finger move or a handle slide produces a diagram whose regions are the
old regions, possibly cut up, together with some new ones, indexed as `Region ⊕ S`. To cancel the
new generators of such a diagram in pairs, one orders them by declaring that `g` precedes `g'`
(`TauCeti.HeegaardRegionSystem.InlPrecedes`) when some domain from `g` to `g'` avoiding the
basepoints is nonnegative and nonzero on the old regions `Sum.inl r`.

This relation is transitive (`TauCeti.HeegaardRegionSystem.InlPrecedes.trans`), since such
domains add. It is irreflexive when every periodic domain of the new diagram which is nonnegative
on the old regions vanishes there
(`TauCeti.HeegaardRegionSystem.not_inlPrecedes_self`), for a domain from `g` to itself avoiding the
basepoints is periodic. In particular it is irreflexive when the periodic domains of the new
diagram restrict to periodic domains of a weakly admissible diagram on the old regions
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.not_inlPrecedes_self`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.InlPrecedes`: the order on generators given by domains which are
  nonnegative and nonzero on the old regions.

## Main results

* `TauCeti.HeegaardRegionSystem.InlPrecedes.trans`: the relation is transitive.
* `TauCeti.HeegaardRegionSystem.not_inlPrecedes_self`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.not_inlPrecedes_self`: the relation is
  irreflexive.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §7.1 (Lemmas 7.3–7.5: the order used to cancel a unitriangular block).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w u' v' w'

variable {n : ℕ} {Point : Type u} {Region : Type v} {S : Type w} {Basepoint : Type u'}
  {K : HeegaardRegionSystem n Point (Region ⊕ S) Basepoint}

variable (K) in
/-- `g` precedes `g'` when some domain from `g` to `g'` avoiding the basepoints is nonnegative and
nonzero on the old regions `Sum.inl r`. -/
def InlPrecedes (g g' : K.Generator) : Prop :=
  ∃ D, K.IsDomainBetween g g' D ∧ (∀ z, D (K.basepoint z) = 0) ∧ 0 ≤ D ∘ Sum.inl ∧
    D ∘ Sum.inl ≠ 0

/-- Unfolding `TauCeti.HeegaardRegionSystem.InlPrecedes`. -/
theorem inlPrecedes_iff {g g' : K.Generator} :
    K.InlPrecedes g g' ↔ ∃ D, K.IsDomainBetween g g' D ∧ (∀ z, D (K.basepoint z) = 0) ∧
      0 ≤ D ∘ Sum.inl ∧ D ∘ Sum.inl ≠ 0 :=
  Iff.rfl

/-- The relation is transitive: domains which are nonnegative on the old regions add, and the sum
is nonzero there when the first one is. -/
theorem InlPrecedes.trans {g g' g'' : K.Generator} (h₁ : K.InlPrecedes g g')
    (h₂ : K.InlPrecedes g' g'') : K.InlPrecedes g g'' := by
  obtain ⟨D, hD, hz, h0, hne⟩ := h₁
  obtain ⟨E, hE, hz', h0', -⟩ := h₂
  refine ⟨D + E, hD.add hE, fun z => by rw [Pi.add_apply, hz z, hz' z, add_zero], ?_,
    fun h => hne ?_⟩
  · rw [Pi.add_comp]
    exact add_nonneg h0 h0'
  · rw [Pi.add_comp] at h
    exact ((add_eq_zero_iff_of_nonneg_left h0 h0').mp h).1

/-- The relation is irreflexive when every periodic domain which is nonnegative on the old regions
vanishes there. -/
theorem not_inlPrecedes_self
    (hK : ∀ Q ∈ K.periodicDomains, 0 ≤ Q ∘ Sum.inl → Q ∘ Sum.inl = 0) (g : K.Generator) :
    ¬K.InlPrecedes g g := by
  rintro ⟨D, hD, hz, h0, hne⟩
  exact hne (hK D (isDomainBetween_self_iff.mp ⟨hD, hz⟩) h0)

/-- The relation is irreflexive when the periodic domains restrict to periodic domains of a weakly
admissible diagram `H` on the old regions. -/
theorem WeaklyAdmissible.not_inlPrecedes_self {Point' : Type v'} {Basepoint' : Type w'}
    {H : HeegaardRegionSystem n Point' Region Basepoint'} (hW : H.WeaklyAdmissible)
    (hK : ∀ Q ∈ K.periodicDomains, Q ∘ Sum.inl ∈ H.periodicDomains) (g : K.Generator) :
    ¬K.InlPrecedes g g :=
  HeegaardRegionSystem.not_inlPrecedes_self (fun Q hQ => weaklyAdmissible_iff.mp hW _ (hK Q hQ)) g

end HeegaardRegionSystem

end TauCeti
