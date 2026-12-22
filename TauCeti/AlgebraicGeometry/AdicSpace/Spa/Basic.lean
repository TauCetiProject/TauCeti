/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Basic
import TauCeti.RingTheory.Valuation.Integral.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The underlying set of the adic spectrum `Spa (A, A⁺)`

**The set-level construction beneath Wedhorn, *Adic Spaces* (arXiv:1910.05934v1),
Definition 7.23.**

For a subring `A⁺` of a commutative ring `A` with a topology, `spa A⁺` is the set of continuous
points of `Spv A` that are sub-unit on `A⁺`:

```text
spa A⁺ = {v ∈ cont A | v(a) ≤ 1 for every a ∈ A⁺}.
```

This is stated for arbitrary data — the file assumes `[TopologicalSpace A]` and nothing
relating the topology to the ring operations, and asks nothing of the subring. It **is**
Wedhorn's adic spectrum `Spa (A, A⁺)` under the hypotheses his Definition 7.23 carries: `A` a
Huber ring (so in particular a topological ring, which is also what makes membership in
`cont A` Wedhorn's Definition 7.7) and `A⁺` a ring of integral elements. Those hypotheses
enter only where theorems need them — spectrality (Wedhorn Theorem 7.35) is the first such
theorem, and it lives with the `Spv (A, I)` machinery it consumes, not in this file. This
mirrors how `cont` itself is defined below its Wedhorn hypotheses.

The plus ring is an explicit `Subring A` argument and the spectrum is a `Set (Spv A)`, so a point
is a valuation up to equivalence with no chosen value group, and the subspace topology is the one
the coercion `↥(spa Aplus)` carries. (The `SpaPoint` of mathlib4#42315 instead bundles a
representative valuation with a chosen value group; the subspace form here needs no choice of
representative.)

## Main definitions

* `TauCeti.ValuationSpectrum.spa` : the adic spectrum of `(A, A⁺)`, as a `Set (Spv A)`.

## Main results

* `TauCeti.ValuationSpectrum.spa_def` and `TauCeti.ValuationSpectrum.mem_spa_iff` : the
  set-level and membership-level characterizations — the definition is not exposed across the
  module boundary, so these two are the exported interface.
* `TauCeti.ValuationSpectrum.valuation_le_one_of_mem_spa` : a point of `Spa (A, A⁺)` has
  valuation at most `1` on `A⁺`.
* `TauCeti.ValuationSpectrum.valuation_units_eq_one_of_mem_spa` : a point of `Spa (A, A⁺)` has
  valuation `1` on every unit `u` with `u, u⁻¹ ∈ A⁺`.
* `TauCeti.ValuationSpectrum.spa_subset_cont` : every point of `Spa (A, A⁺)` is continuous
  (`Spa (A, A⁺) ⊆ Cont A`).
* `TauCeti.ValuationSpectrum.spa_antitone` : the spectrum shrinks as the plus ring grows.
* `TauCeti.ValuationSpectrum.spa_integralClosure` : replacing the plus ring by its integral
  closure leaves `Spa` unchanged.
* `TauCeti.ValuationSpectrum.spa_topologicalClosure` : over a semitopological ring, replacing the
  plus ring by its topological closure leaves `Spa` unchanged.
* `TauCeti.ValuationSpectrum.spa_bot` : with the smallest plus ring, the image of `ℤ`, the adic
  spectrum is all of `Cont A`.
* `TauCeti.ValuationSpectrum.spa_eq_cont_of_denseRange_intCast` : when `ℤ` has dense image in a
  semitopological ring `A`, `Spa (A, A⁺) = Cont A` for every plus ring `A⁺`.
* `TauCeti.ValuationSpectrum.spa_eq_empty_of_one_mem_closure_zero` : if `1 ∈ closure {0}` in a
  commutative ring `A` with separately continuous addition, then `Spa(A, A⁺) = ∅` for any plus
  ring `A⁺` (the `1 ∈ closure {0} → Spa(A, A⁺) = ∅` half of Wedhorn Proposition 7.49(1)).
* `TauCeti.ValuationSpectrum.mem_spa_iff_of_discreteTopology` : over a discrete ring, `Spa(A, A⁺)`
  consists of the points bounded by `1` on `A⁺`, and
  `TauCeti.ValuationSpectrum.mem_spa_top_iff_of_discreteTopology` is the case `A⁺ = A`.
* `TauCeti.ValuationSpectrum.trivialSection_mem_spa_iff` : the trivial valuation of a prime is a
  point of the adic spectrum exactly when the prime is open, for any plus ring.
* `TauCeti.ValuationSpectrum.isOpen_setOf_notMem_supp` : the points of `Spa (A, A⁺)` off the
  support of an element form an open subset.
* `TauCeti.ValuationSpectrum.eq_top_of_spa_eq_empty` : an empty adic spectrum forces every open
  ideal to be the unit ideal.
The converse and the full separated-quotient criterion of Wedhorn Proposition 7.49(1) require
the Huber-pair hypotheses and are proved in
`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness`.

## Provenance

`trivialSection_mem_spa_iff` is the trivial-valuation witness of AINTLIB
(`github.com/CBirkbeck/AINTLIB`, Apache-2.0), branch `dev/adic-spaces` at commit
`37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c`, project `projects/AdicSpaces/`, file
`Adic spaces/AdicSpectrum.lean`, section `Prop752`, with the valuation-spectrum vocabulary adapted
to this repository's `Spv`/`ValuativeRel` interface and the introduction direction strengthened to
an equivalence. It reached this file by being factored out of
`TauCeti/AlgebraicGeometry/AdicSpace/Spa/Points.lean`, which had used it inline.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.23 and Proposition 7.49.
* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb`, `projects/AdicSpaces/Adic spaces/AdicSpectrum.lean`.
-/

public section

namespace TauCeti.ValuationSpectrum

open Valuation

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- The continuous points of `Spv A` that are sub-unit on the subring `A⁺`, as a
`Set (Spv A)` — the subspace topology is the one the coercion `↥(spa Aplus)` carries.

For a Huber ring `A` and a ring of integral elements `A⁺` this is **Wedhorn's adic spectrum
`Spa (A, A⁺)`** (Definition 7.23); the definition itself asks for neither — an arbitrary
subring of an arbitrary commutative ring with a topology — and the Wedhorn hypotheses enter
only in later theorems. -/
def spa (Aplus : Subring A) : Set (Spv A) :=
  cont A ∩ {v : Spv A | ∀ a ∈ Aplus, v.toValuativeRel.vle a 1}

/-- The set-level characterization of the adic spectrum: `spa` is the intersection of the
continuous locus with the sub-unit locus of the plus ring. The definition is not exposed
across the module boundary, so this equation is how consumers apply set-level results to
`spa` — for instance `rw [spa_def, Set.preimage_inter]`. -/
theorem spa_def (Aplus : Subring A) :
    spa Aplus = cont A ∩ {v : Spv A | ∀ a ∈ Aplus, v.toValuativeRel.vle a 1} := (rfl)

/-- Membership in the adic spectrum is continuity together with the sub-unit condition on the
plus ring: `v ∈ Spa (A, A⁺)` iff `v` is continuous and `v(a) ≤ 1` for every `a ∈ A⁺`. -/
@[simp]
theorem mem_spa_iff (Aplus : Subring A) (v : Spv A) :
    v ∈ spa Aplus ↔ v.IsContinuous ∧ ∀ a ∈ Aplus, v.toValuativeRel.vle a 1 := by
  rw [spa_def, Set.mem_inter_iff, mem_cont_iff, Set.mem_ofPred_eq]

/-- Every point of `Spa (A, A⁺)` is continuous: `Spa (A, A⁺) ⊆ Cont A`. -/
theorem spa_subset_cont (Aplus : Subring A) : spa Aplus ⊆ cont A :=
  fun v hv ↦ (mem_cont_iff v).mpr ((mem_spa_iff Aplus v).mp hv).1

/-- At a point of `Spa (A, A⁺)`, every element of the plus ring has valuation at most `1`: the
sub-unit condition of `mem_spa_iff`, read through the valuation `v.valuation`. -/
theorem valuation_le_one_of_mem_spa {Aplus : Subring A} {v : Spv A} (hv : v ∈ spa Aplus) {a : A}
    (ha : a ∈ Aplus) : v.valuation a ≤ 1 := by
  rw [← map_one v.valuation, valuation_le_iff]
  exact ((mem_spa_iff Aplus v).mp hv).2 a ha

/-- At a point of `Spa (A, A⁺)`, a unit `u` of `A` with `u, u⁻¹ ∈ A⁺` has valuation `1`. -/
theorem valuation_units_eq_one_of_mem_spa {Aplus : Subring A} {v : Spv A} (hv : v ∈ spa Aplus)
    (u : Aˣ) (hu : (u : A) ∈ Aplus) (hu' : ((u⁻¹ : Aˣ) : A) ∈ Aplus) :
    v.valuation (u : A) = 1 :=
  Valuation.Integers.one_of_isUnit' (O := Aplus) (x := ⟨u, hu⟩)
    ⟨⟨⟨u, hu⟩, ⟨_, hu'⟩, by ext; simp, by ext; simp⟩, rfl⟩
    fun x ↦ valuation_le_one_of_mem_spa hv x.property

/-- Enlarging the plus ring shrinks the adic spectrum. -/
theorem spa_antitone : Antitone (spa (A := A)) := fun _ _ hle ↦ by
  rw [spa_def, spa_def]
  exact Set.inter_subset_inter_right _ fun _ hv a ha ↦ hv a (hle ha)

/-- Being bounded by one on the subring generated by two subrings is equivalent to being
bounded by one on each of them. -/
@[simp]
theorem spa_sup (S T : Subring A) : spa (S ⊔ T) = spa S ∩ spa T := by
  ext v
  have key (a : A) : v.toValuativeRel.vle a 1 ↔ a ∈ v.valuation.integer := by
    rw [Valuation.mem_integer_iff, ← map_one v.valuation, valuation_le_iff]
  simp only [Set.mem_inter_iff, mem_spa_iff, key, ← IsMemLE.le_iff_mem_imp_mem, sup_le_iff]
  tauto

/-- Replacing a subring by its integral closure does not change the sub-unit valuation locus. -/
@[simp]
theorem spa_integralClosure (R : Subring A) : spa (integralClosure R A).toSubring = spa R := by
  ext v
  -- being sub-unit at `v` is membership of the valuation ring, which
  -- `Valuation.integer.isIntegrallyClosedIn` makes integrally closed in `A`
  have key (y : A) : v.toValuativeRel.vle y 1 ↔ y ∈ v.valuation.integer := by
    rw [Valuation.mem_integer_iff, ← map_one v.valuation, valuation_le_iff]
  simp only [mem_spa_iff, key, ← IsMemLE.le_iff_mem_imp_mem]
  exact and_congr_right fun _ ↦ Subring.integralClosure_subring_le_iff

/-- Replacing a subring by its topological closure does not change the adic spectrum: every point
of `Spa (A, A⁺)` is already sub-unit on the closure of `A⁺`. This is the topological counterpart of
`spa_integralClosure`. -/
@[simp]
theorem spa_topologicalClosure [IsSemitopologicalRing A] (S : Subring A) :
    spa S.topologicalClosure = spa S := by
  refine (spa_antitone S.le_topologicalClosure).antisymm fun v hv ↦ ?_
  simp only [mem_spa_iff, isContinuous_def, ← valuation_le_iff, map_one] at hv ⊢
  -- the integer ring of a continuous valuation is an open additive subgroup, hence closed
  have hclosed : IsClosed (v.valuation.integer : Set A) :=
    AddSubgroup.isClosed_of_isOpen v.valuation.integer.toAddSubgroup <| by
      simpa [Valuation.integer] using hv.1.isOpen_le (b := 1)
  exact ⟨hv.1, S.topologicalClosure_minimal hv.2 hclosed⟩

/-- **With the smallest plus ring the adic spectrum is the continuous locus**: every valuation is
at most `1` on the image of `ℤ`, the smallest subring, since its integer ring is a subring. -/
@[simp]
theorem spa_bot : spa (⊥ : Subring A) = cont A := by
  refine Set.Subset.antisymm (spa_subset_cont ⊥)
    fun v hv ↦ (mem_spa_iff _ v).mpr ⟨(mem_cont_iff v).mp hv, fun a ha ↦ ?_⟩
  have := (bot_le : (⊥ : Subring A) ≤ v.valuation.integer) ha
  rwa [Valuation.mem_integer_iff, ← map_one v.valuation, valuation_le_iff] at this

/-- **If the integers are dense, the plus ring does not change the adic spectrum**: when `ℤ` has
dense image in `A`, `Spa (A, A⁺) = Cont A` for every subring `A⁺`. A continuous valuation is at
most `1` on the closure of the image of `ℤ`, which is all of `A`. -/
theorem spa_eq_cont_of_denseRange_intCast [IsSemitopologicalRing A]
    (h : DenseRange (Int.cast : ℤ → A)) (Aplus : Subring A) : spa Aplus = cont A := by
  have htop : (⊥ : Subring A).topologicalClosure = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ closure_mono ?_ (h x)
    rintro _ ⟨n, rfl⟩
    exact intCast_mem _ n
  refine Set.Subset.antisymm (spa_subset_cont Aplus) ?_
  rw [← spa_bot, ← spa_topologicalClosure, htop]
  exact spa_antitone le_top

/-- The trivial valuation of a prime `p` is a point of the adic spectrum exactly when `p` is open,
for any plus ring `A⁺`: the sub-unit condition holds at every element of `A`, since a trivial
valuation takes only the values `0` and `1` and `1` lies outside a prime. -/
theorem trivialSection_mem_spa_iff (Aplus : Subring A) (p : PrimeSpectrum A) :
    trivialSection p ∈ spa Aplus ↔ IsOpen (p.asIdeal : Set A) := by
  rw [mem_spa_iff]
  refine ⟨fun h ↦ (isContinuous_trivialSection_iff p).mp h.1,
    fun hp ↦ ⟨(isContinuous_trivialSection_iff p).mpr hp, fun a _ ↦ ?_⟩⟩
  exact (trivialSection_vle_iff p a 1).mpr
    (Or.inr ((Ideal.ne_top_iff_one _).mp p.isPrime.ne_top))

/-- Over a discrete ring every point is continuous, so a point lies in `Spa(A, A⁺)` exactly when it
is bounded by `1` on `A⁺`. -/
theorem mem_spa_iff_of_discreteTopology [DiscreteTopology A] (Aplus : Subring A) (v : Spv A) :
    v ∈ spa Aplus ↔ ∀ a ∈ Aplus, v.toValuativeRel.vle a 1 := by
  rw [mem_spa_iff, and_iff_right
    ((isContinuous_def v).mpr (Valuation.isContinuous_of_discreteTopology _))]

/-- Over a discrete ring, the points of `Spa(A, A)` are the points of `Spv A` bounded by `1`. -/
theorem mem_spa_top_iff_of_discreteTopology [DiscreteTopology A] (v : Spv A) :
    v ∈ spa (⊤ : Subring A) ↔ ∀ a, v.valuation a ≤ 1 := by
  simp only [mem_spa_iff_of_discreteTopology, Subring.mem_top, forall_const, ← valuation_le_iff,
    map_one]

/-- **Points off the support of an element.** The points of `Spa (A, A⁺)` at which `f` does not
vanish, that is `f ∉ supp v`, form an open subset. -/
theorem isOpen_setOf_notMem_supp {A : Type*} [CommRing A] [TopologicalSpace A]
    (Aplus : Subring A) (f : A) :
    IsOpen {v : spa Aplus | f ∉ supp v.val} := by
  have : {v : spa Aplus | f ∉ supp v.val} = Subtype.val ⁻¹' basicOpen f f := by
    ext v
    simp [ValuativeRel.vle_refl]
  rw [this]
  exact (isOpen_basicOpen f f).preimage continuous_subtypeVal

section SeparatelyContinuousAdd

variable [SeparatelyContinuousAdd A]

/-- **The `1 ∈ closure {0} → Spa(A, A⁺) = ∅` half of Wedhorn Proposition 7.49(1).** If
`1 ∈ closure {0}` in a commutative ring `A` with separately continuous addition, then
`Spa (A, A⁺) = ∅` for any plus ring `A⁺`. -/
theorem spa_eq_empty_of_one_mem_closure_zero (Aplus : Subring A)
    (h : (1 : A) ∈ closure ({0} : Set A)) : spa Aplus = ∅ := by
  rw [spa_def, cont_eq_empty_of_one_mem_closure_zero h, Set.empty_inter]

/-- **An empty adic spectrum forces every open ideal to be the unit ideal.** A proper open ideal
would lie in a maximal ideal, which is then open too, and the trivial valuation there would be a
point of `Spa (A, A⁺)`.

This is the content of the converse half of Wedhorn Proposition 7.49(1); nothing about
`closure {0}` is used, only that the ideal is open. -/
theorem eq_top_of_spa_eq_empty (Aplus : Subring A) {I : Ideal A}
    (hI : IsOpen (I : Set A)) (h : spa Aplus = ∅) : I = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hne
  have hopen : IsOpen ((m : Set A)) :=
    AddSubgroup.isOpen_mono (H₁ := I.toAddSubgroup) (H₂ := m.toAddSubgroup) hle hI
  have hmem : trivialSection ⟨m, hm.isPrime⟩ ∈ spa Aplus :=
    (trivialSection_mem_spa_iff Aplus _).mpr hopen
  rw [h] at hmem
  exact Set.notMem_empty _ hmem

end SeparatelyContinuousAdd

end TauCeti.ValuationSpectrum

end
