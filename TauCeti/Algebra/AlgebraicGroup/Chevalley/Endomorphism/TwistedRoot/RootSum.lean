/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.TwistedRoot.Basic
import TauCeti.Algebra.Group.Hom.TwistedNorm.Commute

/-!
# Commutators of twisted root elements whose roots sum to a root

Let `D` be a Chevalley datum, `A` a commutative ring and `F` an endomorphism of `D.points A`
carrying each root subgroup `X_γ` into `X_{ρ γ}`, for a permutation `ρ` of the roots. Write
`N_n(g) = g * F g * ⋯ * F^(n - 1) g` for the twisted norm `MonoidHom.twistedNorm F n g`; for `n`
the length of the `ρ`-orbit of `α`, the elements `N_n(x_α(u))` fixed by `F` are the twisted root
elements of the orbit.

Let `γ = α + β` be a sum of two roots to which the one-factor Chevalley commutator formula
`⁅x_α(u), x_β(v)⁆ = x_γ(N_{α,β} u v)` applies. Suppose that the root subgroups of `ρ^i α` and
`ρ^j β` commute for all distinct `i, j < n`, and that the root subgroup of `ρ^i γ` commutes with
those of `ρ^j α` and `ρ^j β` for `j < i < n`. Then the commutator of two twisted norms is the
twisted norm of the commutator:

`⁅N_n(x_α(u)), N_n(x_β(v))⁆ = N_n(x_γ(N_{α,β} u v))`.

When `F` maps the root subgroup `X_γ` to itself by `F (x_γ(u)) = x_γ(φ(u))`, the twisted norm on
`X_γ` is `N_n(x_γ(u)) = x_γ(u + φ(u) + ⋯ + φ^(n - 1)(u))`, the root element of the trace of `u`.
So for a root `γ` fixed by `ρ` the commutator of two twisted root elements is the root element
`x_γ(Tr(N_{α,β} u v))`. This is how the elements of a root subgroup of a fixed root that are fixed
by a graph–Frobenius endomorphism arise as commutators of fixed points over every finite field,
the fields with two and three elements included: the trace of a finite field is surjective.

## Main results

* `commutatorElement_twistedNorm_rootSubgroupPoints_of_root_eq_add`: the commutator of the
  twisted norms of `x_α(u)` and `x_β(v)` is the twisted norm of `x_γ(N_{α,β} u v)`.
* `twistedNorm_rootSubgroupPoints_eq_sum_range_iterate`: on a root subgroup with
  `F (x_γ(u)) = x_γ(φ(u))`, the twisted norm of `x_γ(u)` is the root element of
  `u + φ(u) + ⋯ + φ^(n - 1)(u)`.

Both are in the namespace `TauCeti.DynkinType.ChevalleyDatum`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 11, Lemmas 62 and 63.
* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), Proposition 13.6.3.
-/

public section

open Function Multiplicative
open scoped commutatorElement

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
  {F : D.points A →* D.points A} {ρ : Equiv.Perm (Fin t.numRoots)} {α β γ : Fin t.numRoots}

/-- **The commutator of two twisted norms of root elements.** Let `F` carry each root subgroup
`X_δ` into `X_{ρ δ}`, and let `γ = α + β` be a sum of roots such that `2α + β` and `α + 2β` are
not roots. Suppose that the root subgroups of `ρ^i α` and `ρ^j β` commute for all distinct
`i, j < n`, and that the root subgroup of `ρ^i γ` commutes with those of `ρ^j α` and `ρ^j β` for
all `j < i < n`. Then the commutator of the twisted norms
`x_α(u) * F (x_α(u)) * ⋯ * F^(n - 1) (x_α(u))` and `x_β(v) * F (x_β(v)) * ⋯ * F^(n - 1) (x_β(v))`
is the twisted norm of `⁅x_α(u), x_β(v)⁆ = x_γ(N_{α,β} u v)`. -/
theorem commutatorElement_twistedNorm_rootSubgroupPoints_of_root_eq_add
    (hF : ∀ δ, (D.rootSubgroupPoints δ A).range.map F ≤ (D.rootSubgroupPoints (ρ δ) A).range)
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hα : 2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβ : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    {n : ℕ}
    (hαβ : ∀ i < n, ∀ j < n, i ≠ j → ∀ u v : Multiplicative A,
      Commute (D.rootSubgroupPoints ((⇑ρ)^[i] α) A u) (D.rootSubgroupPoints ((⇑ρ)^[j] β) A v))
    (hγα : ∀ i < n, ∀ j < i, ∀ u v : Multiplicative A,
      Commute (D.rootSubgroupPoints ((⇑ρ)^[i] γ) A u) (D.rootSubgroupPoints ((⇑ρ)^[j] α) A v))
    (hγβ : ∀ i < n, ∀ j < i, ∀ u v : Multiplicative A,
      Commute (D.rootSubgroupPoints ((⇑ρ)^[i] γ) A u) (D.rootSubgroupPoints ((⇑ρ)^[j] β) A v))
    (u v : A) :
    ⁅F.twistedNorm n (D.rootSubgroupPoints α A (ofAdd u)),
        F.twistedNorm n (D.rootSubgroupPoints β A (ofAdd v))⁆ =
      F.twistedNorm n (D.rootSubgroupPoints γ A
        (ofAdd ((t.structureConstant ht α β : A) * (u * v)))) := by
  have hc := D.commutatorElement_rootSubgroup_of_root_eq_add hγ hα hβ A u v
  rw [← hc]
  refine F.commutatorElement_twistedNorm (fun i hi j hj hij => ?_) (fun i hi j hj => ?_)
    fun i hi j hj => ?_
  · obtain ⟨a, ha⟩ := D.iterate_rootSubgroupPoints_mem_range hF i α (ofAdd u)
    obtain ⟨b, hb⟩ := D.iterate_rootSubgroupPoints_mem_range hF j β (ofAdd v)
    rw [← ha, ← hb]
    exact hαβ i hi j hj hij a b
  · obtain ⟨c, hc'⟩ := D.iterate_rootSubgroupPoints_mem_range hF i γ
      (ofAdd ((t.structureConstant ht α β : A) * (u * v)))
    obtain ⟨a, ha⟩ := D.iterate_rootSubgroupPoints_mem_range hF j α (ofAdd u)
    rw [hc, ← hc', ← ha]
    exact hγα i hi j hj c a
  · obtain ⟨c, hc'⟩ := D.iterate_rootSubgroupPoints_mem_range hF i γ
      (ofAdd ((t.structureConstant ht α β : A) * (u * v)))
    obtain ⟨b, hb⟩ := D.iterate_rootSubgroupPoints_mem_range hF j β (ofAdd v)
    rw [hc, ← hc', ← hb]
    exact hγβ i hi j hj c b

/-- **The twisted norm on a root subgroup mapped to itself.** If `F (x_γ(u)) = x_γ(φ(u))` for all
`u`, then the twisted norm `x_γ(u) * F (x_γ(u)) * ⋯ * F^(n - 1) (x_γ(u))` is the root element
`x_γ(u + φ(u) + ⋯ + φ^(n - 1)(u))`. -/
theorem twistedNorm_rootSubgroupPoints_eq_sum_range_iterate {φ : A → A}
    (hF : ∀ u : A, F (D.rootSubgroupPoints γ A (ofAdd u)) =
      D.rootSubgroupPoints γ A (ofAdd (φ u)))
    (n : ℕ) (u : A) :
    F.twistedNorm n (D.rootSubgroupPoints γ A (ofAdd u)) =
      D.rootSubgroupPoints γ A (ofAdd (∑ i ∈ Finset.range n, φ^[i] u)) := by
  have hiter (i : ℕ) : (⇑F)^[i] (D.rootSubgroupPoints γ A (ofAdd u)) =
      D.rootSubgroupPoints γ A (ofAdd (φ^[i] u)) := by
    induction i with
    | zero => simp only [iterate_zero, id_eq]
    | succ i ih => rw [iterate_succ_apply', ih, hF, iterate_succ_apply']
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ', ih, hiter]
    rw [Finset.sum_range_succ, ofAdd_add, map_mul]

end TauCeti.DynkinType.ChevalleyDatum
