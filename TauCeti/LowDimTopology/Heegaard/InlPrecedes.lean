/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.BlockElimination
public import TauCeti.LowDimTopology.Heegaard.HatDifferential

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
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.not_inlPrecedes_self`), and is then a strict order
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.isStrictOrder_inlPrecedes`).

This is how the new generators are cancelled. A domain counted by the hat differential from `g` to
the partner of `g'`, minus a domain from `g'` to its partner vanishing on the old regions, makes `g`
precede `g'`, as long as only `g` itself is joined to `g` by a domain vanishing on the old regions
(`TauCeti.HeegaardRegionSystem.inlPrecedes_of_mem_hatDomains`). When the hat differential has
coefficient one from every generator of one family to its partner, the pivot block between the two
families is then unitriangular for this order, hence bijective
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_of_inlPrecedes`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.InlPrecedes`: the order on generators given by domains which are
  nonnegative and nonzero on the old regions.

## Main results

* `TauCeti.HeegaardRegionSystem.InlPrecedes.trans`: the relation is transitive.
* `TauCeti.HeegaardRegionSystem.not_inlPrecedes_self`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.not_inlPrecedes_self`: the relation is
  irreflexive.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.isStrictOrder_inlPrecedes`: the relation is a
  strict order.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_of_inlPrecedes`:
  a pivot block of the hat differential which is unitriangular for this order is bijective.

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

/-- The relation is a strict order when the periodic domains restrict to periodic domains of a
weakly admissible diagram `H` on the old regions. -/
theorem WeaklyAdmissible.isStrictOrder_inlPrecedes {Point' : Type v'} {Basepoint' : Type w'}
    {H : HeegaardRegionSystem n Point' Region Basepoint'} (hW : H.WeaklyAdmissible)
    (hK : ∀ Q ∈ K.periodicDomains, Q ∘ Sum.inl ∈ H.periodicDomains) :
    IsStrictOrder K.Generator K.InlPrecedes where
  irrefl := hW.not_inlPrecedes_self hK
  trans _ _ _ := InlPrecedes.trans

section HatDifferential

variable [Fintype Point] [DecidableEq Region] [DecidableEq S] [Fintype Region] [Fintype S]

/-- A domain `D` counted by the hat differential from `g` to `g''`, minus a domain `T` from `g'` to
`g''` which vanishes on the old regions and at the basepoints, makes `g` precede `g'`, provided that
a domain from `g` to `g'` vanishing on the old regions forces `g = g'`. -/
theorem inlPrecedes_of_mem_hatDomains {χ : Region ⊕ S → ℤ} {g g' g'' : K.Generator}
    {D T : Region ⊕ S → ℤ} (hD : D ∈ K.hatDomains χ g g'') (hT : K.IsDomainBetween g' g'' T)
    (hT0 : T ∘ Sum.inl = 0) (hTz : ∀ z, T (K.basepoint z) = 0)
    (hsep : ∀ E, K.IsDomainBetween g g' E → E ∘ Sum.inl = 0 → g = g') (hgg' : g ≠ g') :
    K.InlPrecedes g g' := by
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  have hinl : (D + -T) ∘ Sum.inl = D ∘ Sum.inl := by
    ext r
    simpa using congrFun hT0 r
  refine ⟨D + -T, hD.add hT.neg, fun z => by simp [hz z, hTz z], ?_,
    fun h0 => hgg' (hsep _ (hD.add hT.neg) h0)⟩
  rw [hinl]
  exact fun r => hD0 (Sum.inl r)

/-- **A pivot block which is unitriangular for `TauCeti.HeegaardRegionSystem.InlPrecedes` is
bijective.** Let the periodic domains of `K` restrict to periodic domains of a weakly admissible
diagram `H` on the old regions, and pair two sets `A` and `B` of generators of `K` by `e`. If the
hat differential has coefficient one from each `g ∈ A` to `e g`, and its coefficient from `g` to
`e g'` for `g' ≠ g` vanishes unless `g` precedes `g'`, then the block of the hat differential from
the chains on `A` to the coefficients on `B` is bijective. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_of_inlPrecedes {Point' : Type v'}
    {Basepoint' : Type w'} {H : HeegaardRegionSystem n Point' Region Basepoint'}
    (hW : H.WeaklyAdmissible) (hK : ∀ Q ∈ K.periodicDomains, Q ∘ Sum.inl ∈ H.periodicDomains)
    {χ : Region ⊕ S → ℤ} {A B : Set K.Generator} (e : A ≃ B)
    (he : ∀ g : A, K.hatCoefficient χ g (e g) = 1)
    (hlt : ∀ g g' : A, g ≠ g' → K.hatCoefficient χ g (e g') ≠ 0 → K.InlPrecedes g g') :
    Function.Bijective ((K.hatDifferential χ).blockEliminationPivot A B) := by
  have := hW.isStrictOrder_inlPrecedes hK
  refine LinearMap.bijective_blockEliminationPivot_of_isUnit_of_lt
    (r := Subtype.val ⁻¹'o K.InlPrecedes) e (fun g => ?_) (fun g g' hgg' h => ?_)
  · rw [hatDifferential_single_apply, one_mul, he g]
    exact isUnit_one
  · rw [hatDifferential_single_apply, one_mul] at h
    exact hlt g g' hgg' h

end HatDifferential

end HeegaardRegionSystem

end TauCeti
