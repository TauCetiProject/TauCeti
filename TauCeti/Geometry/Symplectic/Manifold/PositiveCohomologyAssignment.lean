/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import TauCeti.Analysis.Complex.UnitDisc.Manifold
public import TauCeti.Analysis.Complex.UnitDisc.Subdisc
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Topology.Compactness.Compact
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Complex.UnitDisc.LocalIndex
import TauCeti.Topology.Baire.Perfect

/-!
# Positive cohomology assignments

Let `Y` be a manifold with an almost complex structure `J` and let `Z ⊆ Y`. Taubes reconstructs
a pseudoholomorphic curve with support `Z` from integer intersection numbers of `Z` with discs.
A **positive cohomology assignment** to `Z` (`TauCeti.PositiveCohomologyAssignment`) gives an
integer `I(σ)` to every continuous disc `σ : 𝔻 → Y` whose preimage `σ⁻¹(Z)` is compact, the
open-disc substitute for a disc whose boundary stays away from `Z`, subject to the following laws.

* **Vacuum.** `I(σ) = 0` when `σ` misses `Z`.
* **Homotopy.** `I` is constant along a homotopy whose total preimage of `Z` in `[0, 1] × 𝔻` is
  compact.
* **Degree.** `I(σ ∘ θ) = deg(θ) I(σ)` for every proper continuous `θ : 𝔻 → 𝔻`, with the
  homological degree `TauCeti.HomologicalOrientation.degree` of `θ`.
* **Additivity.** If finitely many disjoint round discs `B(cᵢ, rᵢ) ⊆ 𝔻` contain `σ⁻¹(Z)`, then
  `I(σ) = ∑ᵢ I(σ ∘ sᵢ)`, where `sᵢ = TauCeti.Complex.UnitDisc.subdisc cᵢ rᵢ` parametrizes
  `B(cᵢ, rᵢ)`. The family may be empty.
* **Positivity.** `I(σ) > 0` when `σ` is a nonconstant `J`-holomorphic disc meeting `Z`.

The disc `𝔻` is open; compactness of `σ⁻¹(Z)` replaces the condition that the boundary of a closed
disc misses `Z`. Additivity is required for round subdiscs, which is how it is used below and in
the reconstruction argument; it is implied by additivity over disjoint subdiscs parametrized by
arbitrary orientation-preserving embeddings, and implies it when `σ⁻¹(Z)` is finite
(`TauCeti.PositiveCohomologyAssignment.charge_eq_sum_of_isOpenEmbedding`).

The integers of a positive cohomology assignment are local. If `z` is an isolated point of
`σ⁻¹(Z)`, the integer of `σ` restricted to a small round disc about `z` does not depend on the
radius (`TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_eq_of_le`); this is the
**local charge** `TauCeti.PositiveCohomologyAssignment.localCharge` of `σ` at `z`, and, when
`σ⁻¹(Z)` is compact, it vanishes off `σ⁻¹(Z)`. When `σ⁻¹(Z)` is finite, `I(σ)` is the sum of
the local charges over `σ⁻¹(Z)`
(`TauCeti.PositiveCohomologyAssignment.charge_eq_sum_localCharge`).

Local charges obey a pointwise degree law. If `w` is isolated in its fibre under a self-map `θ`
of `𝔻`, which need not be proper, and `θ w` is isolated in `σ⁻¹(Z)`, then the local charge of
`σ ∘ θ` at `w` is the local index of `θ` at `w` (`TauCeti.HomologicalOrientation.localIndex`)
times the local charge of `σ` at `θ w`
(`TauCeti.PositiveCohomologyAssignment.localCharge_comp`). The degree law of the structure only
speaks of proper self-maps of the whole disc; near `w` the map `θ`, read in round discs about `w`
and `θ w`, agrees with such a proper map, whose degree is its local index
(`TauCeti.Complex.UnitDisc.exists_isProperMap_eventuallyEq_preimage_eq`,
`TauCeti.PositiveCohomologyAssignment.charge_comp_eq_localIndex_mul`). So a branched
reparametrization multiplies local charges by its local multiplicity, and an
orientation-preserving open embedding `e : 𝔻 → 𝔻` keeps them. Hence, for finite `σ⁻¹(Z)`, the
integer of `σ ∘ e` is the sum of the local charges of `σ` at the points of `σ⁻¹(Z)` in the image
of `e` (`TauCeti.PositiveCohomologyAssignment.charge_comp_eq_sum_localCharge_of_isOpenEmbedding`),
in particular for a round disc `B(c, r)`
(`TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_eq_sum_localCharge`,
`TauCeti.PositiveCohomologyAssignment.localCharge_comp_subdisc`). For a `J`-holomorphic disc
with finite `σ⁻¹(Z)`, every local charge at a point of `σ⁻¹(Z)` is positive
(`TauCeti.PositiveCohomologyAssignment.localCharge_pos`), so `I(σ)` bounds the number of points of
`σ⁻¹(Z)` (`TauCeti.PositiveCohomologyAssignment.card_le_charge`). It vanishes only when `σ` misses
`Z` (`TauCeti.PositiveCohomologyAssignment.charge_eq_zero_iff`). These are the multiplicities that
the reconstruction attaches to the components of the curve.

For a `J`-holomorphic disc, finiteness of the compact set `σ⁻¹(Z)` follows from countability
(`TauCeti.PositiveCohomologyAssignment.finite_preimage_of_countable`). If finitely many disjoint
round discs contain `σ⁻¹(Z)` and each of them meets it, additivity and positivity bound their number
by `I(σ)` (`TauCeti.PositiveCohomologyAssignment.card_le_charge_of_disjoint_ball`). If `σ⁻¹(Z)` were
infinite and countable, its accumulation points would form a countable compact set, with an isolated
point `p`. About `p` there are arbitrarily small circles missing `σ⁻¹(Z)`, with finitely many points
of `σ⁻¹(Z)` between two of them, and the number of these points would be unbounded as the inner
circle shrinks to `p`.

Positive cohomology assignments to closed sets can be added. A `J`-holomorphic disc has
nonnegative integer (`TauCeti.PositiveCohomologyAssignment.charge_nonneg`). So the integers
of assignments `A₁` and `A₂` to closed sets `Z₁` and `Z₂` add up to an assignment to `Z₁ ∪ Z₂`
(`TauCeti.PositiveCohomologyAssignment.add`), and more generally those of finitely many
assignments `A i` to closed sets `Zs i` to an assignment to `⋃ i, Zs i`
(`TauCeti.PositiveCohomologyAssignment.sum`); closedness makes the preimage of each set compact
when that of the union is. Multiplying the integers by a positive integer `m` gives an assignment
`m • A` to the same set, an action of the monoid `ℕ+` that distributes over sums
(`TauCeti.PositiveCohomologyAssignment.smul_add'`,
`TauCeti.PositiveCohomologyAssignment.smul_sum`). These operations are intended to model the sum
of two cycles of curves and the weighted cycle `∑ i, m i C i`. At isolated points, local charges
add under sums and scale under positive multiples
(`TauCeti.PositiveCohomologyAssignment.localCharge_add`,
`TauCeti.PositiveCohomologyAssignment.localCharge_sum`,
`TauCeti.PositiveCohomologyAssignment.localCharge_smul`).

Positive cohomology assignments are natural. An injective pseudoholomorphic map
`f : (Y', J') → (Y, J)` pulls a positive cohomology assignment to `Z` back to one to `f⁻¹(Z)`,
giving a disc `σ` in `Y'` the integer of `f ∘ σ`
(`TauCeti.PositiveCohomologyAssignment.comap`); pseudoholomorphicity of `f` preserves positivity,
and injectivity preserves nonconstancy. In particular a positive cohomology assignment restricts
to every open subset `U ⊆ Y` with the restricted almost complex structure
(`TauCeti.PositiveCohomologyAssignment.restrictOpen`), and is transported by every diffeomorphism
`h : Y' → Y` to `h⁻¹(Z)` with the pulled-back structure `h^* J`
(`TauCeti.PositiveCohomologyAssignment.pullback`). The integers and local charges are unchanged.
This is how the reconstruction, which is local, moves to a chart, where the curve near a point is
built.

## Main definitions

* `TauCeti.PositiveCohomologyAssignment J Z`: a positive cohomology assignment to `Z`.
* `TauCeti.PositiveCohomologyAssignment.localCharge`: the local charge of a disc at a point.
* `TauCeti.PositiveCohomologyAssignment.add`, `TauCeti.PositiveCohomologyAssignment.sum`: the sum
  of assignments to closed sets, an assignment to their union.
* `m • A`: the positive multiple of an assignment by `m : ℕ+`, an action of the monoid `ℕ+`.
* `TauCeti.PositiveCohomologyAssignment.comap`: pullback along an injective pseudoholomorphic map.
* `TauCeti.PositiveCohomologyAssignment.restrictOpen`: restriction to an open subset.
* `TauCeti.PositiveCohomologyAssignment.pullback`: transport by a diffeomorphism.

## Main results

* `TauCeti.PositiveCohomologyAssignment.localCharge_eq_charge_comp_subdisc`: if `σ⁻¹(Z)` meets
  the disc `B(z, R)` only in `z`, the local charge of `σ` at `z` is the integer
  of `σ` on every round disc `B(z, r) ⊆ 𝔻` with `0 < r < R`.
* `TauCeti.PositiveCohomologyAssignment.exists_forall_localCharge_eq_charge`: at an isolated
  point of `σ⁻¹(Z)`, the local charge of `σ` is the integer of a small subdisc of `σ` meeting `Z`
  at most at its centre, the same subdisc for every assignment.
* `TauCeti.PositiveCohomologyAssignment.charge_eq_sum_localCharge`: for finite `σ⁻¹(Z)`, `I(σ)` is
  the sum of the local charges.
* `TauCeti.PositiveCohomologyAssignment.localCharge_comp`: the local charge of `σ ∘ θ` at `w` is
  the local index of `θ` at `w` times the local charge of `σ` at `θ w`.
* `TauCeti.PositiveCohomologyAssignment.charge_comp_eq_sum_localCharge_of_isOpenEmbedding`: for
  finite `σ⁻¹(Z)`, the integer of `σ` on an orientation-preserving embedded subdisc is the sum of
  the local charges at the points of `σ⁻¹(Z)` in it, in particular on a round disc `B(c, r)`
  (`TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_eq_sum_localCharge`).
* `TauCeti.PositiveCohomologyAssignment.charge_eq_sum_of_isOpenEmbedding`: for finite `σ⁻¹(Z)`,
  additivity over disjoint orientation-preserving embedded subdiscs containing `σ⁻¹(Z)`.
* `TauCeti.PositiveCohomologyAssignment.card_le_charge`,
  `TauCeti.PositiveCohomologyAssignment.charge_eq_zero_iff`: for a `J`-holomorphic disc, `I(σ)` is
  at least the number of points of a finite `σ⁻¹(Z)`, and is zero exactly when `σ` misses `Z`.
* `TauCeti.PositiveCohomologyAssignment.localCharge_pos_of_finite`: a `J`-holomorphic disc meeting
  `Z` in a finite set has positive local charge at each point of `σ⁻¹(Z)`.
* `TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_lt_charge`: for a `J`-holomorphic disc
  meeting `Z` in a finite set, the integer of its restriction to a round disc `B(c, r)` which leaves
  out a point of `σ⁻¹(Z)` is smaller than `I(σ)`.
* `TauCeti.PositiveCohomologyAssignment.card_le_charge_of_disjoint_ball`: for a `J`-holomorphic
  disc, `I(σ)` is at least the number of discs in a finite disjoint family of round discs that
  contains `σ⁻¹(Z)` and each member of which meets it.
* `TauCeti.PositiveCohomologyAssignment.finite_preimage_of_countable`: a `J`-holomorphic disc with
  compact and countable `σ⁻¹(Z)` meets `Z` in finitely many points.
* `TauCeti.PositiveCohomologyAssignment.charge_pos_of_mem`,
  `TauCeti.PositiveCohomologyAssignment.charge_nonneg`: a `J`-holomorphic disc meeting `Z` has
  positive integer, and every `J`-holomorphic disc has nonnegative integer.
* `TauCeti.PositiveCohomologyAssignment.localCharge_add`,
  `TauCeti.PositiveCohomologyAssignment.localCharge_sum`,
  `TauCeti.PositiveCohomologyAssignment.localCharge_smul`: local charges at isolated points add
  under sums and scale under positive multiples.
* `TauCeti.PositiveCohomologyAssignment.smul_add'`,
  `TauCeti.PositiveCohomologyAssignment.smul_sum`: positive multiples distribute over sums.
* `TauCeti.PositiveCohomologyAssignment.charge_restrictOpen`,
  `TauCeti.PositiveCohomologyAssignment.localCharge_restrictOpen`: a disc in an open subset `U` has
  the same integer and the same local charges for the restricted assignment as in `Y`.
* `TauCeti.PositiveCohomologyAssignment.charge_pullback`,
  `TauCeti.PositiveCohomologyAssignment.localCharge_pullback`: the same for transport by a
  diffeomorphism.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* L. Bonthrone and W. Zhang, *J-holomorphic curves from closed J-anti-invariant forms*,
  arXiv:1808.09356, Definition 3.1 (a restatement of the axioms of Taubes).
-/

public section

noncomputable section

open Filter Metric Set Topology
open Complex.UnitDisc TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y]

/-- A **positive cohomology assignment** to a subset `Z` of an almost complex manifold `(Y, J)`:
an integer `charge σ h` for every continuous disc `σ : 𝔻 → Y` with compact preimage `σ⁻¹(Z)`,
which vanishes on discs missing `Z`, is invariant under homotopies with compact total preimage of
`Z`, multiplies by the degree under proper reparametrizations, is additive over disjoint round
subdiscs containing `σ⁻¹(Z)`, and is positive on nonconstant `J`-holomorphic discs meeting `Z`.

The positivity axiom is formally stronger than the one of Taubes (Section 6.1(a), as restated in
Bonthrone and Zhang, Definition 3.1), which asks for it only when the `J`-holomorphic disc is an
embedding. That the axioms of Taubes imply positivity on all nonconstant `J`-holomorphic discs
meeting `Z` is not proved here. -/
structure PositiveCohomologyAssignment (J : SmoothAlmostComplexStructure I Y) (Z : Set Y) where
  /-- The integer assigned to a disc whose preimage of `Z` is compact. -/
  charge (σ : C(𝔻, Y)) : IsCompact (σ ⁻¹' Z) → ℤ
  /-- A disc missing `Z` has integer zero. -/
  charge_eq_zero (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (hZ : ∀ z, σ z ∉ Z) : charge σ h = 0
  /-- The integer is invariant under homotopies with compact total preimage of `Z`. -/
  charge_eq_of_homotopy {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁)
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' Z)) (h₀ : IsCompact (σ₀ ⁻¹' Z))
    (h₁ : IsCompact (σ₁ ⁻¹' Z)) : charge σ₀ h₀ = charge σ₁ h₁
  /-- The integer multiplies by the degree under a proper reparametrization of the disc. -/
  charge_comp (o : HomologicalOrientation 𝔻 ℂ 2) (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z))
    (θ : C(𝔻, 𝔻)) (hθ : IsProperMap θ) (h' : IsCompact ((σ.comp θ) ⁻¹' Z)) :
    charge (σ.comp θ) h' = o.degree o Complex.finrank_real_complex θ * charge σ h
  /-- The integer is additive over finitely many disjoint round subdiscs containing `σ⁻¹(Z)`. -/
  charge_eq_sum {ι : Type} [Fintype ι] (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (c : ι → ℂ)
    (r : ι → ℝ) (hc : ∀ i, ‖c i‖ + r i ≤ 1) (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, (z : ℂ) ∈ ball (c i) (r i))
    (h' : ∀ i, IsCompact ((σ.comp (subdisc (c i) (r i) (hc i) (hr i))) ⁻¹' Z)) :
    charge σ h = ∑ i, charge _ (h' i)
  /-- A nonconstant `J`-holomorphic disc meeting `Z` has positive integer. -/
  charge_pos (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (hnc : ∃ z w, σ z ≠ σ w) (hZ : ∃ z, σ z ∈ Z) : 0 < charge σ h

namespace PositiveCohomologyAssignment

variable {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} (A : PositiveCohomologyAssignment J Z)

/-- A positive cohomology assignment is determined by its integers. -/
@[ext]
theorem ext {A B : PositiveCohomologyAssignment J Z}
    (h : ∀ σ hσ, A.charge σ hσ = B.charge σ hσ) : A = B := by
  cases A
  cases B
  congr
  funext σ hσ
  exact h σ hσ

/-- The integer of a disc depends only on the disc. -/
theorem charge_congr {σ σ' : C(𝔻, Y)} (hσ : σ = σ') (h : IsCompact (σ ⁻¹' Z))
    (h' : IsCompact (σ' ⁻¹' Z)) : A.charge σ h = A.charge σ' h' := by
  subst hσ
  rfl

/-! ### Restriction to round subdiscs -/

/-- **Additivity over one subdisc.** If `σ⁻¹(Z)` lies in one round disc `B(c, r) ⊆ 𝔻`, the
integer of `σ` is that of its restriction to `B(c, r)`. -/
theorem charge_eq_charge_comp_subdisc {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) {c : ℂ} {r : ℝ}
    (hc : ‖c‖ + r ≤ 1) (hr : 0 < r) (hcov : ∀ z, σ z ∈ Z → (z : ℂ) ∈ ball c r)
    (h' : IsCompact ((σ.comp (subdisc c r hc hr)) ⁻¹' Z)) :
    A.charge σ h = A.charge _ h' := by
  rw [A.charge_eq_sum σ h (fun _ : Unit ↦ c) (fun _ ↦ r) (fun _ ↦ hc) (fun _ ↦ hr)
    Subsingleton.pairwise (fun z hz ↦ ⟨(), hcov z hz⟩) (fun _ ↦ h'), Fintype.sum_unique]

/-- If every point of `σ⁻¹(Z)` in the disc `B(c, r')` lies in the smaller disc `B(c, r)`, the
integers of `σ` on the round subdiscs `B(c, r)` and `B(c, r')` agree for `0 < r ≤ r'`. -/
theorem charge_comp_subdisc_eq_of_le {σ : C(𝔻, Y)} {c : ℂ} {r r' : ℝ} (hc : ‖c‖ + r ≤ 1)
    (hc' : ‖c‖ + r' ≤ 1) (hr : 0 < r) (hrr' : r ≤ r')
    (hsub : ∀ z, σ z ∈ Z → (z : ℂ) ∈ ball c r' → (z : ℂ) ∈ ball c r)
    (h : IsCompact ((σ.comp (subdisc c r hc hr)) ⁻¹' Z))
    (h' : IsCompact ((σ.comp (subdisc c r' hc' (hr.trans_le hrr'))) ⁻¹' Z)) :
    A.charge _ h = A.charge _ h' := by
  have hr' : 0 < r' := hr.trans_le hrr'
  set τ := σ.comp (subdisc c r' hc' hr')
  have h0 : ‖(0 : ℂ)‖ + r / r' ≤ 1 := by
    rw [norm_zero, zero_add]
    exact (div_le_one hr').2 hrr'
  have hpos : 0 < r / r' := div_pos hr hr'
  have hr0 : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
  have heq : τ.comp (subdisc 0 (r / r') h0 hpos) = σ.comp (subdisc c r hc hr) := by
    ext z
    simp only [τ, ContinuousMap.comp_apply]
    congr 1
    apply coe_injective
    simp only [coe_subdisc_apply, Complex.ofReal_div]
    field_simp
    ring
  have hcov : ∀ z, τ z ∈ Z → (z : ℂ) ∈ ball 0 (r / r') := by
    intro z hz
    have hmem := hsub _ hz (mem_range_subdisc.1 ⟨z, rfl⟩)
    rw [mem_ball_zero_iff, lt_div_iff₀ hr']
    simpa [dist_eq_norm, abs_of_pos hr', mul_comm] using hmem
  have h'' : IsCompact ((τ.comp (subdisc 0 (r / r') h0 hpos)) ⁻¹' Z) := heq ▸ h
  rw [A.charge_eq_charge_comp_subdisc h' h0 hpos hcov h'']
  exact (A.charge_congr heq _ _).symm

/-- If `σ⁻¹(Z)` meets the disc `B(z, R)` only in `z`, then for `0 < r < R` the only point that the
restriction of `σ` to the round subdisc `B(z, r)` can send into `Z` is the centre `0`. -/
theorem eq_zero_of_comp_subdisc_mem_of_isolated {σ : C(𝔻, Y)} {z : 𝔻} {r R : ℝ}
    (hc : ‖(z : ℂ)‖ + r ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) {v : 𝔻}
    (hv : (σ.comp (subdisc z r hc hr)) v ∈ Z) : v = 0 :=
  subdisc_injective ((hiso _ hv (ball_subset_ball hrR.le
    (mem_range_subdisc.1 ⟨v, rfl⟩))).trans subdisc_zero.symm)

/-- If `σ⁻¹(Z)` meets the disc `B(z, R)` only in `z`, then the restriction of `σ` to the round
subdisc `B(z, r)` has compact preimage of `Z` for every `0 < r < R`: that preimage contains at most
the centre `0`. -/
theorem isCompact_preimage_comp_subdisc_of_isolated {σ : C(𝔻, Y)} {z : 𝔻} {r R : ℝ}
    (hc : ‖(z : ℂ)‖ + r ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    IsCompact ((σ.comp (subdisc z r hc hr)) ⁻¹' Z) :=
  (subsingleton_singleton (a := (0 : 𝔻))).anti
    (fun _ hw ↦ eq_zero_of_comp_subdisc_mem_of_isolated hc hr hrR hiso hw) |>.isCompact

/-! ### Local charges -/

open Classical in
/-- The **local charge** of a disc `σ` at `z ∈ 𝔻`: the limit, as the radius `r` tends to `0`, of
the integer of `σ` on the round disc `B(z, r)`, with value `0` for a radius at which that disc is
not defined or the restriction of `σ` does not have compact preimage of `Z`. It is meaningful when
these integers are eventually constant, which holds at an isolated point of `σ⁻¹(Z)`:
there it is the integer of `σ` on every small enough round disc about `z`
(`TauCeti.PositiveCohomologyAssignment.localCharge_eq_charge_comp_subdisc`). Otherwise, for
instance at a non-isolated point of `σ⁻¹(Z)`, it is an unspecified junk value. -/
def localCharge (σ : C(𝔻, Y)) (z : 𝔻) : ℤ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r ↦
    if h : ∃ (hc : ‖(z : ℂ)‖ + r ≤ 1) (hr : 0 < r),
        IsCompact ((σ.comp (subdisc z r hc hr)) ⁻¹' Z) then
      A.charge _ h.choose_spec.choose_spec
    else 0

/-- **The local charge at an isolated point.** If `σ⁻¹(Z)` meets the disc `B(z, R)` only in `z`,
then the local charge of `σ` at `z` is the integer of `σ` on the round disc `B(z, r)` for every
`0 < r < R` with `B(z, r) ⊆ 𝔻`. -/
theorem localCharge_eq_charge_comp_subdisc {σ : C(𝔻, Y)} {z : 𝔻} {r R : ℝ}
    (hc : ‖(z : ℂ)‖ + r ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    A.localCharge σ z =
      A.charge _ (isCompact_preimage_comp_subdisc_of_isolated hc hr hrR hiso) := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hr] with r' ⟨hr', hr'r⟩
  have hc' : ‖(z : ℂ)‖ + r' ≤ 1 := by linarith
  have h' := isCompact_preimage_comp_subdisc_of_isolated hc' hr' (hr'r.trans_lt hrR) hiso
  rw [dite_eq_left ⟨hc', hr', h'⟩]
  refine (A.charge_comp_subdisc_eq_of_le hc' hc hr' hr'r (fun w hw hwb ↦ ?_) _ _).symm
  rw [hiso w hw (ball_subset_ball hrR.le hwb)]
  exact mem_ball_self hr'

/-- **A local charge is the charge of a small disc.** Let `σ⁻¹(Z)` meet the disc `B(z, R)` only in
`z`. For every neighbourhood `O` of `σ z`, some round subdisc of `σ` about `z` lies in `O`, meets
`Z` at most at its centre, and has as charge the local charge of `σ` at `z`, for every positive
cohomology assignment to `Z`. -/
theorem exists_forall_localCharge_eq_charge {σ : C(𝔻, Y)} {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) {O : Set Y} (hO : O ∈ 𝓝 (σ z)) :
    ∃ (τ : C(𝔻, Y)) (h : IsCompact (τ ⁻¹' Z)), τ 0 = σ z ∧ range τ ⊆ O ∧
      (∀ w, τ w ∈ Z → w = 0) ∧
      ∀ (J : SmoothAlmostComplexStructure I Y) (A : PositiveCohomologyAssignment J Z),
        A.localCharge σ z = A.charge τ h := by
  have hmem := σ.continuous.continuousAt.preimage_mem_nhds hO
  rw [isEmbedding_coe.isInducing.nhds_eq_comap, mem_comap] at hmem
  obtain ⟨T, hT, hTO⟩ := hmem
  obtain ⟨R', hR', hball⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z (lt_min hR hR')
  have hrR₁ : r < R := hrR.trans_le (min_le_left _ _)
  refine ⟨σ.comp (subdisc z r hc hr),
    isCompact_preimage_comp_subdisc_of_isolated hc hr hrR₁ hiso, by simp,
    range_subset_iff.2 fun w ↦ hTO (hball ?_),
    fun w hw ↦ eq_zero_of_comp_subdisc_mem_of_isolated hc hr hrR₁ hiso hw,
    fun J A ↦ A.localCharge_eq_charge_comp_subdisc hc hr hrR₁ hiso⟩
  exact ball_subset_ball (hrR.le.trans (min_le_right _ _)) (mem_range_subdisc.1 ⟨w, rfl⟩)

/-- The local charge vanishes at points that `σ` does not send into `Z`. -/
theorem localCharge_eq_zero {σ : C(𝔻, Y)} (hσ : IsCompact (σ ⁻¹' Z)) {z : 𝔻} (hz : σ z ∉ Z) :
    A.localCharge σ z = 0 := by
  -- The compact set `σ⁻¹(Z)` stays a positive distance `ε` away from `z`.
  obtain ⟨ε, hε, hmiss⟩ := exists_pos_forall_notMem_ball (hσ.image continuous_coe).isClosed hz
  obtain ⟨r, hr, hrε, hc⟩ := exists_pos_lt_and_norm_add_le_one z hε
  have hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) ε → w = z :=
    fun w hw hwb ↦ (hmiss w hw hwb).elim
  rw [A.localCharge_eq_charge_comp_subdisc hc hr hrε hiso]
  refine A.charge_eq_zero _ _ fun w hw ↦ hmiss _ hw ?_
  exact ball_subset_ball hrε.le (mem_range_subdisc.1 ⟨w, rfl⟩)

/-- If `σ⁻¹(Z)` is the finite set `s`, the local charge of `σ` vanishes off `s`. -/
theorem localCharge_eq_zero_of_notMem {σ : C(𝔻, Y)} (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s)
    {z : 𝔻} (hz : z ∉ s) : A.localCharge σ z = 0 :=
  A.localCharge_eq_zero (s.finite_toSet.subset fun w hw ↦ (hs w).1 hw).isCompact
    fun hσ ↦ hz ((hs z).1 hσ)

/-- **Additivity of local charges.** If `σ⁻¹(Z)` is the finite set `s`, the integer of `σ` is the
sum of its local charges at the points of `s`. -/
theorem charge_eq_sum_localCharge {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (s : Finset 𝔻)
    (hs : ∀ z, σ z ∈ Z ↔ z ∈ s) : A.charge σ h = ∑ z ∈ s, A.localCharge σ z := by
  -- Choose one radius `r` small enough that the discs `B(z, r)`, `z ∈ s`, lie in `𝔻` and are
  -- pairwise at distance more than `r`.
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0 ∧ (∀ z ∈ s, r < 1 - ‖(z : ℂ)‖) ∧
      ∀ z ∈ s, ∀ w ∈ s, w ≠ z → 2 * r < dist (w : ℂ) z := by
    refine eventually_mem_nhdsWithin.and (((Finset.eventually_all s).2 fun z _ ↦ ?_).and
      ((Finset.eventually_all s).2 fun z _ ↦ (Finset.eventually_all s).2 fun w _ ↦ ?_))
    · exact (eventually_lt_nhds (by linarith [z.norm_lt_one])).filter_mono nhdsWithin_le_nhds
    · by_cases hwz : w = z
      · exact Eventually.of_forall fun _ h ↦ (h hwz).elim
      · have hd : 0 < dist (w : ℂ) z / 2 := half_pos (dist_pos.2 fun h ↦ hwz (coe_injective h))
        exact ((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds).mono
          fun r hr _ ↦ by linarith
  obtain ⟨r, hr, hrs, hsep⟩ := hev.exists
  replace hr : 0 < r := mem_Ioi.1 hr
  have hc : ∀ z : s, ‖((z : 𝔻) : ℂ)‖ + r ≤ 1 := fun z ↦ by linarith [hrs z z.property]
  have hdisj : Pairwise fun z w : s ↦
      Disjoint (ball ((z : 𝔻) : ℂ) r) (ball ((w : 𝔻) : ℂ) r) := by
    intro z w hzw
    refine ball_disjoint_ball ?_
    have := hsep z z.property w w.property fun h ↦ hzw (Subtype.ext h.symm)
    rw [dist_comm] at this
    linarith
  have hcov : ∀ z, σ z ∈ Z → ∃ w : s, (z : ℂ) ∈ ball ((w : 𝔻) : ℂ) r :=
    fun z hz ↦ ⟨⟨z, (hs z).1 hz⟩, mem_ball_self hr⟩
  have hadm : ∀ z : s, IsCompact ((σ.comp (subdisc _ r (hc z) hr)) ⁻¹' Z) := fun z ↦ by
    rw [ContinuousMap.coe_comp, preimage_comp]
    exact isCompact_subdisc_preimage_of_subset_iUnion hc (fun _ ↦ hr) hdisj h hcov z
  rw [A.charge_eq_sum σ h (fun z : s ↦ ((z : 𝔻) : ℂ)) (fun _ ↦ r) hc (fun _ ↦ hr) hdisj hcov hadm,
    ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun z _ ↦ (A.localCharge_eq_charge_comp_subdisc (hc z) hr
    (by linarith : r < 2 * r) (fun w hw hwb ↦ ?_)).symm
  by_contra hwz
  have := hsep z z.property w ((hs w).1 hw) hwz
  rw [mem_ball] at hwb
  linarith

/-! ### Reparametrizations -/

/-- **The degree law for a reparametrization with one point over `Z`.** Let `σ⁻¹(Z)` lie in
`{φ x}` for a self-map `φ` of `𝔻` whose fibre over `φ x` is `{x}`. Then the integer of `σ ∘ φ` is
the local index of `φ` at `x` times the integer of `σ`, for any orientation of `𝔻` used on both
sides. Unlike the degree law of the structure, this does not ask `φ` to be proper. -/
theorem charge_comp_eq_localIndex_mul (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' Z)) {φ : C(𝔻, 𝔻)} {x : 𝔻} (hσ : ∀ v, σ v ∈ Z → v = φ x)
    (hφ : φ ⁻¹' {φ x} = {x}) (h' : IsCompact ((σ.comp φ) ⁻¹' Z)) :
    A.charge (σ.comp φ) h' = o.localIndex o φ x * A.charge σ h := by
  -- Near `x` the map `φ` agrees with a proper self-map `θ` of `𝔻` whose degree is its local index
  -- at `x`, and the two reparametrized discs have the same integer on a small round disc about
  -- `x`, which contains all their points over `Z`.
  have hx : ∀ᶠ z in 𝓝[≠] x, φ z ≠ φ x := eventually_nhdsWithin_of_forall fun _ hz hφz ↦
    hz ((eq_singleton_iff_unique_mem.1 hφ).2 _ hφz)
  obtain ⟨θ, hθp, hθφ, hθ, hdeg⟩ := exists_isProperMap_eventuallyEq_preimage_eq hx
  -- Both `σ ∘ φ` and `σ ∘ θ` send only `x` into `Z`.
  have hpre {ψ : C(𝔻, 𝔻)} (hψ : ψ ⁻¹' {φ x} = {x}) (v : 𝔻) (hv : (σ.comp ψ) v ∈ Z) : v = x :=
    (eq_singleton_iff_unique_mem.1 hψ).2 _ (hσ _ hv)
  have hθZ : IsCompact ((σ.comp θ) ⁻¹' Z) :=
    (subsingleton_singleton.anti fun v hv ↦ hpre hθ v hv).isCompact
  -- A round disc `B(x, r)` on which `θ = φ`, carrying the integers of both discs.
  rw [EventuallyEq, isEmbedding_coe.isInducing.nhds_eq_comap, eventually_comap] at hθφ
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 hθφ
  obtain ⟨r, hr, hrρ, hc⟩ := exists_pos_lt_and_norm_add_le_one x hρ
  have hloc {ψ : C(𝔻, 𝔻)} (hψ : ψ ⁻¹' {φ x} = {x}) (hψc : IsCompact ((σ.comp ψ) ⁻¹' Z)) :
      A.charge (σ.comp ψ) hψc = A.charge ((σ.comp ψ).comp (subdisc x r hc hr))
        (isCompact_preimage_comp_subdisc_of_isolated hc hr hrρ fun v hv _ ↦ hpre hψ v hv) :=
    A.charge_eq_charge_comp_subdisc hψc hc hr
      (fun v hv ↦ by rw [hpre hψ v hv]; exact mem_ball_self hr) _
  rw [hloc hφ h', ← hdeg o, ← A.charge_comp o σ h θ hθp hθZ, hloc hθ hθZ]
  refine A.charge_congr (ContinuousMap.ext fun v ↦ ?_) _ _
  simp only [ContinuousMap.comp_apply]
  rw [hb (mem_ball.1 (ball_subset_ball hrρ.le (mem_range_subdisc.1 ⟨v, rfl⟩))) _ rfl]

/-- **The degree law for local charges.** Let `θ` be a self-map of `𝔻` for which `w` is isolated
in its fibre `θ⁻¹(θ w)`, and let `θ w` be isolated in `σ⁻¹(Z)`. Then the local charge of `σ ∘ θ`
at `w` is the local index of `θ` at `w` times the local charge of `σ` at `θ w`, for any orientation
of `𝔻` used on both sides. So a branched
reparametrization `z ↦ zᵏ` multiplies the local charge at its branch point by `k`, and an
orientation-preserving embedding keeps it. -/
theorem localCharge_comp (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)} {θ : C(𝔻, 𝔻)} {w : 𝔻}
    (hσ : ∀ᶠ v in 𝓝[≠] θ w, σ v ∉ Z) (hθ : ∀ᶠ u in 𝓝[≠] w, θ u ≠ θ w) :
    A.localCharge (σ.comp θ) w = o.localIndex o θ w * A.localCharge σ (θ w) := by
  obtain ⟨R₁, hR₁, hiso₁⟩ := exists_pos_forall_eq_of_eventually_nhdsNE hσ
  obtain ⟨R₂, hR₂, hiso₂⟩ :=
    exists_pos_forall_eq_of_eventually_nhdsNE (p := fun u ↦ θ u = θ w) (by simpa)
  -- A round disc `s = B(θ w, r)` isolating `θ w` in `σ⁻¹(Z)`, and a round disc `t = B(w, ρ)`
  -- isolating `w` in its fibre, which `θ` maps into `B(θ w, r)` even after enlarging it to
  -- `B(w, ρ₀)`. Read in these discs, `θ` is a self-map `φ` of `𝔻` with `s ∘ φ = θ ∘ t`.
  obtain ⟨r, hr, hrR₁, hc⟩ := exists_pos_lt_and_norm_add_le_one (θ w) hR₁
  obtain ⟨ρ₀, hρ₀, hθρ₀⟩ := exists_pos_forall_dist_lt
    (g := fun u ↦ (θ u : ℂ)) (continuous_coe.comp θ.continuous).continuousAt hr
  obtain ⟨ρ, hρ, hρlt, hcw⟩ := exists_pos_lt_and_norm_add_le_one w (lt_min hρ₀ hR₂)
  set s := subdisc (θ w) r hc hr
  set t := subdisc w ρ hcw hρ
  have ht0 : t 0 = w := subdisc_zero
  obtain ⟨φ, hsφ⟩ := exists_subdisc_comp_eq (hc := hc) (hr := hr) (θ.comp t) fun u ↦
    hθρ₀ _ (ball_subset_ball ((hρlt.trans_le (min_le_left _ _)).le) (mem_range_subdisc.1 ⟨u, rfl⟩))
  have hφ0 : φ 0 = 0 := subdisc_injective (by
    rw [← ContinuousMap.comp_apply, hsφ, ContinuousMap.comp_apply, ht0]
    exact subdisc_zero.symm)
  have hσs (v : 𝔻) (hv : (σ.comp s) v ∈ Z) : v = φ 0 := by
    rw [hφ0]
    exact eq_zero_of_comp_subdisc_mem_of_isolated hc hr hrR₁ hiso₁ hv
  have hφfib : φ ⁻¹' {φ 0} = {0} := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, hφ0]
    refine ⟨fun hu ↦ subdisc_injective ((hiso₂ _ ?_ (ball_subset_ball ((hρlt.trans_le
      (min_le_right _ _)).le) (mem_range_subdisc.1 ⟨u, rfl⟩))).trans ht0.symm), fun hu ↦ hu ▸ hφ0⟩
    rw [← ContinuousMap.comp_apply θ t, ← hsφ, ContinuousMap.comp_apply, hu]
    exact subdisc_zero
  have hσsφc : IsCompact (((σ.comp s).comp φ) ⁻¹' Z) :=
    (subsingleton_singleton (a := (0 : 𝔻))).anti
      (fun u hu ↦ (eq_singleton_iff_unique_mem.1 hφfib).2 _ (hσs _ hu)) |>.isCompact
  -- `w` is isolated in `(σ ∘ θ)⁻¹(Z)` by the disc `B(w, min ρ₀ R₂)`.
  have hiso (u : 𝔻) (hu : (σ.comp θ) u ∈ Z) (hub : (u : ℂ) ∈ ball (w : ℂ) (min ρ₀ R₂)) :
      u = w :=
    hiso₂ u (hiso₁ _ hu (ball_subset_ball hrR₁.le (hθρ₀ u (ball_subset_ball (min_le_left _ _)
      hub)))) (ball_subset_ball (min_le_right _ _) hub)
  rw [A.localCharge_eq_charge_comp_subdisc hcw hρ hρlt hiso,
    A.localCharge_eq_charge_comp_subdisc hc hr hrR₁ hiso₁,
    A.charge_congr (show (σ.comp θ).comp t = (σ.comp s).comp φ by
      rw [ContinuousMap.comp_assoc, ← hsφ, ContinuousMap.comp_assoc]) _ hσsφc,
    A.charge_comp_eq_localIndex_mul o (isCompact_preimage_comp_subdisc_of_isolated hc hr hrR₁ hiso₁)
      hσs hφfib hσsφc]
  -- The local index of `φ` at `0` is that of `θ` at `w`, the round discs having local index `1`.
  congr 1
  have hs : o.localIndex o (s.comp φ) 0 = o.localIndex o φ 0 := by
    rw [o.localIndex_comp o o Complex.finrank_real_complex
      (eventually_nhdsWithin_of_forall fun _ hz ↦ subdisc_injective.ne hz),
      HomologicalOrientation.localIndex_subdisc, one_mul]
  rw [← hs, hsφ, o.localIndex_comp_of_isOpenEmbedding o o Complex.finrank_real_complex
    isOpenEmbedding_subdisc, HomologicalOrientation.localIndex_subdisc, mul_one, ht0]

open Classical in
/-- **The integer of an embedded subdisc.** Let `e : 𝔻 → 𝔻` be an open embedding preserving the
orientation, in the sense that `e` read in `ℂ` pulls the canonical orientation of `ℂ` back to its
restriction to `𝔻`. If `σ⁻¹(Z)` is the finite set `s`, the integer of `σ ∘ e` is the sum of the
local charges of `σ` at the points of `s` in the image of `e`. -/
theorem charge_comp_eq_sum_localCharge_of_isOpenEmbedding {σ : C(𝔻, Y)} (s : Finset 𝔻)
    (hs : ∀ z, σ z ∈ Z ↔ z ∈ s) {e : C(𝔻, 𝔻)} (he : IsOpenEmbedding e)
    (ho : (complexHomologicalOrientation ℂ).comap (isOpenEmbedding_coe.comp he) =
      (complexHomologicalOrientation ℂ).comap isOpenEmbedding_coe)
    (h' : IsCompact ((σ.comp e) ⁻¹' Z)) :
    A.charge _ h' = ∑ z ∈ s.filter (· ∈ range e), A.localCharge σ z := by
  set O := (complexHomologicalOrientation ℂ).comap isOpenEmbedding_coe
  have hO : O.comap he = O := by
    rw [HomologicalOrientation.comap_comap]
    exact ho
  have hfin : ((σ.comp e) ⁻¹' Z).Finite :=
    (s.finite_toSet.preimage he.injective.injOn).subset fun w hw ↦ (hs _).1 hw
  rw [A.charge_eq_sum_localCharge h' hfin.toFinset fun w ↦ by simp]
  refine Finset.sum_nbij e (fun w hw ↦ ?_) he.injective.injOn (fun z hz ↦ ?_) fun w _ ↦ ?_
  · rw [Set.Finite.mem_toFinset] at hw
    exact Finset.mem_filter.2 ⟨(hs _).1 hw, mem_range_self w⟩
  · obtain ⟨hzs, w, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    exact ⟨w, by simpa using (hs _).2 hzs, rfl⟩
  · -- The points of the finite `σ⁻¹(Z)` are isolated, and `e` is injective.
    have hσ : ∀ᶠ v in 𝓝[≠] e w, σ v ∉ Z := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [(s.erase (e w)).finite_toSet.isClosed.isOpen_compl.mem_nhds
        (by simp)] with v hv hne hvZ
      exact hv (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, (hs v).1 hvZ⟩))
    rw [A.localCharge_comp O hσ (eventually_nhdsWithin_of_forall fun _ hu ↦
      he.injective.ne hu), O.localIndex_eq_one_of_comap_eq Complex.finrank_real_complex he hO,
      one_mul]

/-- **Additivity over embedded subdiscs.** Let `eᵢ : 𝔻 → 𝔻` be finitely many open embeddings that
preserve the orientation, in the sense that `eᵢ` read in `ℂ` pulls the canonical orientation of `ℂ`
back to its restriction to `𝔻`, with pairwise disjoint images containing the finite set
`σ⁻¹(Z)`. Then the integer of `σ` is the sum of the integers of its restrictions `σ ∘ eᵢ`. The
family may be empty. For round subdiscs this is the additivity law of the structure, with no
finiteness hypothesis. -/
theorem charge_eq_sum_of_isOpenEmbedding {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' Z)) (hfin : (σ ⁻¹' Z).Finite) (e : ι → C(𝔻, 𝔻))
    (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap (isOpenEmbedding_coe.comp (he i)) =
      (complexHomologicalOrientation ℂ).comap isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, z ∈ range (e i))
    (h' : ∀ i, IsCompact ((σ.comp (e i)) ⁻¹' Z)) :
    A.charge σ h = ∑ i, A.charge _ (h' i) := by
  classical
  have hs (z : 𝔻) : σ z ∈ Z ↔ z ∈ hfin.toFinset := by simp
  simp_rw [A.charge_comp_eq_sum_localCharge_of_isOpenEmbedding _ hs (he _) (ho _),
    Finset.sum_filter]
  rw [Finset.sum_comm, A.charge_eq_sum_localCharge h _ hs]
  -- Each point of `σ⁻¹(Z)` lies in the image of exactly one embedding.
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨i, hi⟩ := hcov z ((hs z).2 hz)
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right_iff.2 fun hj ↦
    ((hdisj hji).ne_of_mem hj hi rfl).elim) (by simp)]
  simp [hi]

/-- **Local charges on a round subdisc.** If the point `c + r z` is alone in its disc
`B(c + r z, R)` among the points of `σ⁻¹(Z)`, then the local charge of `σ ∘ subdisc c r` at `z` is
the local charge of `σ` at `c + r z`. -/
theorem localCharge_comp_subdisc {σ : C(𝔻, Y)} {c : ℂ} {r : ℝ} (hc : ‖c‖ + r ≤ 1) (hr : 0 < r)
    {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (subdisc c r hc hr z : ℂ) R →
      w = subdisc c r hc hr z) :
    A.localCharge (σ.comp (subdisc c r hc hr)) z = A.localCharge σ (subdisc c r hc hr z) := by
  have hσ : ∀ᶠ v in 𝓝[≠] subdisc c r hc hr z, σ v ∉ Z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(isOpen_ball.preimage continuous_coe).mem_nhds (mem_ball_self hR)]
      with v hv hne hvZ
    exact hne (hiso v hvZ hv)
  rw [A.localCharge_comp ((complexHomologicalOrientation ℂ).comap isOpenEmbedding_coe) hσ
    (eventually_nhdsWithin_of_forall fun _ hu ↦ subdisc_injective.ne hu),
    HomologicalOrientation.localIndex_subdisc, one_mul]

open Classical in
/-- **The integer of a round subdisc.** If `σ⁻¹(Z)` is the finite set `s`, the integer of the
restriction `σ ∘ subdisc c r` of `σ` to the round disc `B(c, r)` is the sum of the local charges
of `σ` at the points of `s` inside `B(c, r)`. -/
theorem charge_comp_subdisc_eq_sum_localCharge {σ : C(𝔻, Y)} (s : Finset 𝔻)
    (hs : ∀ z, σ z ∈ Z ↔ z ∈ s) {c : ℂ} {r : ℝ} (hc : ‖c‖ + r ≤ 1) (hr : 0 < r)
    (h' : IsCompact ((σ.comp (subdisc c r hc hr)) ⁻¹' Z)) :
    A.charge _ h' = ∑ z ∈ s.filter fun z : 𝔻 ↦ (z : ℂ) ∈ ball c r, A.localCharge σ z := by
  rw [A.charge_comp_eq_sum_localCharge_of_isOpenEmbedding s hs isOpenEmbedding_subdisc
    comap_coe_comp_subdisc_complexHomologicalOrientation h']
  exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ mem_range_subdisc) fun _ _ ↦ rfl

/-! ### Positivity -/

/-- **Positivity.** A `J`-holomorphic disc meeting `Z`, with compact preimage of `Z`, has positive
integer; no nonconstancy hypothesis is needed. -/
theorem charge_pos_of_mem {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) {z : 𝔻} (hz : σ z ∈ Z) : 0 < A.charge σ h := by
  refine A.charge_pos σ h u hu hhol ?_ ⟨z, hz⟩
  -- The preimage of `Z` under a constant disc is empty or the whole noncompact disc.
  by_contra! hc
  have huniv : σ ⁻¹' Z = univ := eq_univ_of_forall fun w ↦ mem_preimage.2 (hc z w ▸ hz)
  exact noncompact_univ 𝔻 (huniv ▸ h)

/-- **Positivity of local charges.** Let `σ` be the restriction to `𝔻` of a map `u` that is
`J`-holomorphic on the unit disc. At an isolated point `z` of `σ⁻¹(Z)` the local charge of `σ` is
positive. -/
theorem localCharge_pos {σ : C(𝔻, Y)} (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    {z : 𝔻} (hz : σ z ∈ Z) {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) : 0 < A.localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  rw [A.localCharge_eq_charge_comp_subdisc hc hr hrR hiso]
  refine A.charge_pos_of_mem _ (fun w ↦ u (z + r * w)) (fun w ↦ ?_)
    (hhol.comp_add_mul hr (ball_subset_ball' (by simpa [add_comm] using hc))) (z := 0) ?_
  · rw [ContinuousMap.comp_apply, ← hu, coe_subdisc_apply]
  · rwa [ContinuousMap.comp_apply, subdisc_zero]

/-- **Positivity of local charges on a finite intersection.** Let `σ` be the restriction to `𝔻` of
a map `u` that is `J`-holomorphic on the unit disc, meeting `Z` in a finite set `s`. Then the local
charge of `σ` at every point of `s` is positive. -/
theorem localCharge_pos_of_finite {σ : C(𝔻, Y)} (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s)
    (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    {z : 𝔻} (hz : σ z ∈ Z) : 0 < A.localCharge σ z := by
  obtain ⟨R, hR, hiso⟩ := z.exists_pos_forall_mem_ball_eq s
  exact A.localCharge_pos u hu hhol hz hR fun w hw ↦ hiso w ((hs w).1 hw)

/-- **Counting bound.** If `σ` is the restriction to `𝔻` of a map that is `J`-holomorphic on the
unit disc and `σ⁻¹(Z)` is the finite set `s`, then the integer of `σ` is at least the number of
points of `s`. -/
theorem card_le_charge {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s) : (s.card : ℤ) ≤ A.charge σ h := by
  rw [A.charge_eq_sum_localCharge h s hs, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_le_sum fun z hz ↦ A.localCharge_pos_of_finite s hs u hu hhol ((hs z).2 hz)

/-- **The charge drops when points of the support are left out.** If a `J`-holomorphic disc `σ`
meets `Z` in a finite set, with a point lying outside the round subdisc `B(c, r)`, then the integer
of the restriction of `σ` to `B(c, r)` is smaller than that of `σ`. -/
theorem charge_comp_subdisc_lt_charge {σ : C(𝔻, Y)} (hσ : (σ ⁻¹' Z).Finite) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) {c : ℂ} {r : ℝ} (hc : ‖c‖ + r ≤ 1) (hr : 0 < r)
    (h' : IsCompact ((σ.comp (subdisc c r hc hr)) ⁻¹' Z)) {z : 𝔻} (hz : σ z ∈ Z)
    (hzr : (z : ℂ) ∉ ball c r) : A.charge _ h' < A.charge σ hσ.isCompact := by
  classical
  have hs (z : 𝔻) : σ z ∈ Z ↔ z ∈ hσ.toFinset := by simp
  rw [A.charge_comp_subdisc_eq_sum_localCharge _ hs hc hr h', A.charge_eq_sum_localCharge _ _ hs]
  refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) ((hs z).1 hz)
    (fun h ↦ hzr (Finset.mem_filter.1 h).2) (A.localCharge_pos_of_finite _ hs u hu hhol hz)
    fun w hw _ ↦ (A.localCharge_pos_of_finite _ hs u hu hhol ((hs w).2 hw)).le

/-- The integer of a `J`-holomorphic disc vanishes exactly when the disc misses `Z`. -/
theorem charge_eq_zero_iff {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) : A.charge σ h = 0 ↔ ∀ z, σ z ∉ Z :=
  ⟨fun h0 _ hz ↦ (A.charge_pos_of_mem h u hu hhol hz).ne' h0, A.charge_eq_zero σ h⟩

/-- The local charges of a `J`-holomorphic disc meeting `Z` in a finite set are nonnegative. -/
theorem localCharge_nonneg_of_finite {σ : C(𝔻, Y)} (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s)
    (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (z : 𝔻) : 0 ≤ A.localCharge σ z := by
  by_cases hz : σ z ∈ Z
  · exact (A.localCharge_pos_of_finite s hs u hu hhol hz).le
  · exact (A.localCharge_eq_zero_of_notMem s hs fun hzs ↦ hz ((hs z).2 hzs)).ge

/-- A `J`-holomorphic disc has nonnegative integer. -/
theorem charge_nonneg (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) : 0 ≤ A.charge σ h := by
  by_cases hZ : ∃ z, σ z ∈ Z
  · exact (A.charge_pos_of_mem h u hu hhol hZ.choose_spec).le
  · exact (A.charge_eq_zero σ h fun z hz ↦ hZ ⟨z, hz⟩).ge

/-- **Counting discs.** If finitely many pairwise disjoint round discs `B(cᵢ, rᵢ) ⊆ 𝔻` contain
`σ⁻¹(Z)`, for a `J`-holomorphic disc `σ`, and each of them meets it, then the integer of `σ` is at
least the number of discs. -/
theorem card_le_charge_of_disjoint_ball {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) {c : ι → ℂ} {r : ι → ℝ} (hc : ∀ i, ‖c i‖ + r i ≤ 1)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, (z : ℂ) ∈ ball (c i) (r i))
    (hne : ∀ i, ∃ z, σ z ∈ Z ∧ (z : ℂ) ∈ ball (c i) (r i)) :
    (Fintype.card ι : ℤ) ≤ A.charge σ h := by
  have hr (i : ι) : 0 < r i := let ⟨_, _, hz⟩ := hne i; pos_of_mem_ball hz
  have h' (i : ι) : IsCompact ((σ.comp (subdisc (c i) (r i) (hc i) (hr i))) ⁻¹' Z) :=
    isCompact_subdisc_preimage_of_subset_iUnion hc hr hdisj h hcov i
  -- The additivity law is stated for index types in `Type`, so number the discs.
  let e := (Fintype.equivFin ι).symm
  have hsum : A.charge σ h = ∑ i, A.charge _ (h' i) :=
    (A.charge_eq_sum σ h (c ∘ e) (r ∘ e) (fun k ↦ hc (e k)) (fun k ↦ hr (e k))
      (hdisj.comp_of_injective e.injective) (fun z hz ↦ e.surjective.exists.1 (hcov z hz))
      fun k ↦ h' (e k)).trans (e.sum_comp fun i ↦ A.charge _ (h' i))
  rw [hsum, Fintype.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨z, hz, hzi⟩ := hne i
  obtain ⟨w, rfl⟩ := (mem_range_subdisc (hc := hc i) (hr := hr i)).2 hzi
  exact A.charge_pos_of_mem (h' i) (fun w ↦ u (c i + r i * w))
    (fun w ↦ by rw [ContinuousMap.comp_apply, ← hu, coe_subdisc_apply])
    (hhol.comp_add_mul (hr i) (ball_subset_ball' (by simpa [add_comm] using hc i))) (z := w) hz

/-- Let `σ` be a `J`-holomorphic disc whose compact preimage of `Z` meets a disc `B(0, r)`, and
let the points of `σ⁻¹(Z)` outside `B(0, r)` form a finite set `s`, none of them on the circle of
radius `r`. Then the integer of `σ` is greater than the number of points of `s`. -/
private theorem card_lt_charge_of_ball {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) {r : ℝ} (hr1 : r ≤ 1) (hr : ∃ z, σ z ∈ Z ∧ ‖(z : ℂ)‖ < r)
    (s : Finset 𝔻) (hs : ∀ z ∈ s, σ z ∈ Z ∧ r < ‖(z : ℂ)‖)
    (hs' : ∀ z, σ z ∈ Z → r ≤ ‖(z : ℂ)‖ → z ∈ s) : (s.card : ℤ) < A.charge σ h := by
  -- Small discs about the points of `s`, disjoint from each other and from the disc `B(0, r)`.
  obtain ⟨ρ, hρ, hρ1, -, -, huniq⟩ := exists_isolating_radius s (g := fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ continuousAt_const) one_pos
  set δ : 𝔻 → ℝ := fun z ↦ min (ρ z) (‖(z : ℂ)‖ - r)
  have hδ (z : s) : 0 < δ z := lt_min (hρ z) (sub_pos.2 (hs z z.property).2)
  have hδρ (z : 𝔻) : δ z ≤ ρ z := min_le_left _ _
  have hdisj₀ (z : s) : Disjoint (ball (0 : ℂ) r) (ball ((z : 𝔻) : ℂ) (δ z)) := by
    refine ball_disjoint_ball ?_
    rw [dist_zero_left]
    linarith [min_le_right (ρ z) (‖((z : 𝔻) : ℂ)‖ - r)]
  have hcard := A.card_le_charge_of_disjoint_ball (ι := Option s) h u hu hhol
    (c := fun i ↦ i.elim 0 fun z ↦ ((z : 𝔻) : ℂ)) (r := fun i ↦ i.elim r fun z ↦ δ z)
    (by rintro (_ | z)
        · simpa using hr1
        · exact (add_le_add_right (hδρ z) _).trans (hρ1 z))
    (by rintro (_ | z) (_ | w) hzw
        · exact (hzw rfl).elim
        · exact hdisj₀ w
        · exact (hdisj₀ z).symm
        · refine Set.disjoint_left.2 fun x hxz hxw ↦ hzw (congrArg some (Subtype.ext ?_))
          have hxz' := ball_subset_ball (hδρ z) hxz
          exact huniq (.mk x (mem_ball_zero_iff.1 (ball_subset_ball'
            (by simpa [add_comm] using hρ1 z) hxz'))) z z.property w w.property hxz'
            (ball_subset_ball (hδρ w) hxw))
    (fun z hz ↦ by
      by_cases hzr : ‖(z : ℂ)‖ < r
      · exact ⟨none, mem_ball_zero_iff.2 hzr⟩
      · exact ⟨some ⟨z, hs' z hz (not_lt.1 hzr)⟩, mem_ball_self (hδ _)⟩)
    (by rintro (_ | z)
        · exact hr.imp fun z hz ↦ ⟨hz.1, mem_ball_zero_iff.2 hz.2⟩
        · exact ⟨z, (hs z z.property).1, mem_ball_self (hδ z)⟩)
  rw [Fintype.card_option, Fintype.card_coe] at hcard
  omega

include A in
/-- A `J`-holomorphic disc whose compact preimage of `Z` is countable and accumulates at most at
the centre `0` meets `Z` in finitely many points. -/
private theorem finite_preimage_of_derivedSet_subset {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z))
    (hc : (σ ⁻¹' Z).Countable) (hacc : derivedSet (σ ⁻¹' Z) ⊆ {0}) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) : (σ ⁻¹' Z).Finite := by
  -- The points outside a small circle about `0` missing `σ⁻¹(Z)` are finitely many, and the integer
  -- of `σ` bounds their number independently of the circle.
  by_contra hinf
  set K := σ ⁻¹' Z
  -- The centre is a point of `K`, being an accumulation point of the compact set `K`.
  have h0 : (0 : 𝔻) ∈ K := by
    obtain ⟨z, hz, hzK⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf h subset_rfl
    rwa [← hacc hzK]
  -- A circle of radius `r` missing `K`, with as many points of `K` outside it as the integer of
  -- `σ`.
  obtain ⟨t, htK, htc⟩ := (Set.Infinite.sdiff hinf (finite_singleton (0 : 𝔻))).exists_subset_card_eq
    (A.charge σ h).toNat
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 ∧ ∀ z ∈ t, r < ‖(z : ℂ)‖ :=
    ((eventually_lt_nhds one_pos).and ((Finset.eventually_all t).2 fun z hz ↦
      eventually_lt_nhds (norm_pos_iff.2 fun h ↦ (htK hz).2 (coe_injective h)))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨r, hrK, hr⟩ := ((hc.image fun z : 𝔻 ↦ ‖(z : ℂ)‖).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 hb)
  obtain ⟨hr1, hrt⟩ := hbs hr
  -- The points of `K` outside the circle are finitely many, since they do not accumulate.
  have hsfin : (K ∩ {z : 𝔻 | r ≤ ‖(z : ℂ)‖}).Finite := by
    by_contra hsinf
    obtain ⟨z, hz, hzK⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hsinf
      (h.inter_right (isClosed_le continuous_const continuous_coe.norm)) subset_rfl
    have hz0 : z = 0 := hacc (derivedSet_mono _ _ inter_subset_left hzK)
    exact absurd hz.2 (by simpa [hz0] using hr.1)
  have hlt := A.card_lt_charge_of_ball h u hu hhol hr1.le ⟨0, h0, by simpa using hr.1⟩
    hsfin.toFinset (fun z hz ↦ by
      obtain ⟨hzK, hzr⟩ := hsfin.mem_toFinset.1 hz
      exact ⟨hzK, lt_of_le_of_ne hzr fun h ↦ hrK ⟨z, hzK, h.symm⟩⟩)
    fun z hz hzr ↦ hsfin.mem_toFinset.2 ⟨hz, hzr⟩
  have hcard := Finset.card_le_card (s := t) (t := hsfin.toFinset) fun z hz ↦
    hsfin.mem_toFinset.2 ⟨(htK (Finset.mem_coe.2 hz)).1, (hrt z hz).le⟩
  omega

include A in
/-- **A countable intersection is finite.** Let `σ` be the restriction to `𝔻` of a map that is
`J`-holomorphic on the unit disc. If `σ⁻¹(Z)` is compact and countable, it is finite. So the
integer of `σ` is then the sum of its local charges
(`TauCeti.PositiveCohomologyAssignment.charge_eq_sum_localCharge`), all of them positive on
`σ⁻¹(Z)` (`TauCeti.PositiveCohomologyAssignment.localCharge_pos_of_finite`). -/
theorem finite_preimage_of_countable {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z))
    (hc : (σ ⁻¹' Z).Countable) (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) : (σ ⁻¹' Z).Finite := by
  by_contra hinf
  set K := σ ⁻¹' Z
  -- The accumulation points of `K` form a nonempty countable compact set. Let `p` be isolated in
  -- it.
  have hDK : derivedSet K ⊆ K := (isClosed_iff_derivedSet_subset K).1 h.isClosed
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf h subset_rfl
  obtain ⟨p, hpK, hp⟩ := (h.of_isClosed_subset (isClosed_derivedSet K) hDK).exists_not_accPt
    (hc.mono hDK) ⟨z, hz⟩
  obtain ⟨R, hR, hiso⟩ := exists_pos_forall_eq_of_eventually_nhdsNE (p := (· ∈ derivedSet K))
    (z := p) (by simpa [accPt_iff_frequently_nhdsNE] using hp)
  -- On a round disc `B(p, r)` with boundary missing `K`, the set `K` accumulates only at `p`.
  obtain ⟨r₀, hr₀, hr₀R, hr₀1⟩ := exists_pos_lt_and_norm_add_le_one p hR
  obtain ⟨r, hrK, hr, hrr₀⟩ := ((hc.image fun z : 𝔻 ↦ ‖(z : ℂ) - p‖).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.2 hr₀)
  have hpr : ‖(p : ℂ)‖ + r ≤ 1 := by linarith
  set e := subdisc (p : ℂ) r hpr hr
  have hfin : ((σ.comp e) ⁻¹' Z).Finite := by
    refine A.finite_preimage_of_derivedSet_subset
      (isCompact_subdisc_preimage h fun z hz hzr ↦ hrK ⟨z, hz, hzr⟩)
      (hc.preimage subdisc_injective) (fun w hw ↦ subdisc_injective (?_ : e w = e 0))
      (fun w ↦ u (p + r * w)) (fun w ↦ by rw [ContinuousMap.comp_apply, ← hu, coe_subdisc_apply])
      (hhol.comp_add_mul hr (ball_subset_ball' (by simpa [add_comm] using hpr)))
    rw [show e 0 = p from subdisc_zero]
    refine hiso _ (derivedSet_mono _ _ (image_preimage_subset e K)
      (e.continuous.image_derivedSet subdisc_injective ⟨w, hw, rfl⟩))
      (ball_subset_ball (hrr₀.trans hr₀R).le (mem_range_subdisc.1 ⟨w, rfl⟩))
  -- So `K` has finitely many points in the neighbourhood `B(p, r)` of its accumulation point `p`.
  have hnhds : range e ∈ 𝓝 p :=
    isOpenEmbedding_subdisc.isOpen_range.mem_nhds ⟨0, subdisc_zero⟩
  refine Set.Infinite.of_accPt (AccPt.nhds_inter hpK hnhds) ?_
  rw [inter_comm, ← image_preimage_eq_inter_range]
  exact hfin.image e

/-! ### Sums and positive multiples -/

/-- The **positive multiple** `m • A` of a positive cohomology assignment, giving a disc `m` times
its integer for `A`. -/
instance : SMul ℕ+ (PositiveCohomologyAssignment J Z) where
  smul m A :=
    { charge σ h := (m : ℕ) * A.charge σ h
      charge_eq_zero σ h hZ := by rw [A.charge_eq_zero σ h hZ, mul_zero]
      charge_eq_of_homotopy F hF h₀ h₁ := by rw [A.charge_eq_of_homotopy F hF h₀ h₁]
      charge_comp o σ h θ hθ h' := by rw [A.charge_comp o σ h θ hθ h', mul_left_comm]
      charge_eq_sum σ h c r hc hr hdisj hcov h' := by
        rw [A.charge_eq_sum σ h c r hc hr hdisj hcov h', Finset.mul_sum]
      charge_pos σ h u hu hhol hnc hZ :=
        mul_pos (by exact_mod_cast m.pos) (A.charge_pos σ h u hu hhol hnc hZ) }

/-- The integer of a disc for `m • A` is `m` times its integer for `A`. -/
@[simp]
theorem charge_smul (m : ℕ+) (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    (m • A).charge σ h = (m : ℕ) * A.charge σ h :=
  (rfl)

/-- Positive multiples of positive cohomology assignments form an action of the monoid `ℕ+`. -/
instance : MulAction ℕ+ (PositiveCohomologyAssignment J Z) where
  one_smul A := ext fun σ h ↦ by simp
  mul_smul m n A := ext fun σ h ↦ by simp [mul_assoc]

/-- At an isolated point `z` of `σ⁻¹(Z)`, the local charge of `σ` for `m • A` is `m`
times its local charge for `A`. -/
theorem localCharge_smul (m : ℕ+) {σ : C(𝔻, Y)} {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    (m • A).localCharge σ z = (m : ℕ) * A.localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  rw [(m • A).localCharge_eq_charge_comp_subdisc hc hr hrR hiso,
    A.localCharge_eq_charge_comp_subdisc hc hr hrR hiso, charge_smul]

/-- The **sum** of positive cohomology assignments `A₁` and `A₂` to closed sets `Z₁` and `Z₂`: the
assignment to `Z₁ ∪ Z₂` giving a disc the sum of its integers for `A₁` and for `A₂`. It is intended
to model the sum of two cycles of pseudoholomorphic curves. Since `Z₁` and `Z₂` are closed, a disc
with compact preimage of `Z₁ ∪ Z₂` has compact preimages of `Z₁` and of `Z₂`. -/
def add {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) :
    PositiveCohomologyAssignment J (Z₁ ∪ Z₂) where
  charge σ h :=
    A₁.charge σ (h.preimage_of_isClosed_subset σ.continuous h₁ subset_union_left) +
      A₂.charge σ (h.preimage_of_isClosed_subset σ.continuous h₂ subset_union_right)
  charge_eq_zero σ _ hZ := by
    rw [A₁.charge_eq_zero σ _ fun z hz ↦ hZ z (.inl hz),
      A₂.charge_eq_zero σ _ fun z hz ↦ hZ z (.inr hz), add_zero]
  charge_eq_of_homotopy F hF _ _ := by
    rw [A₁.charge_eq_of_homotopy F (hF.preimage_of_isClosed_subset
        F.continuous h₁ subset_union_left),
      A₂.charge_eq_of_homotopy F (hF.preimage_of_isClosed_subset
        F.continuous h₂ subset_union_right)]
  charge_comp o σ _ θ hθ _ := by rw [A₁.charge_comp o σ _ θ hθ, A₂.charge_comp o σ _ θ hθ, mul_add]
  charge_eq_sum σ _ c r hc hr hdisj hcov _ := by
    rw [A₁.charge_eq_sum σ _ c r hc hr hdisj fun z hz ↦ hcov z (.inl hz),
      A₂.charge_eq_sum σ _ c r hc hr hdisj fun z hz ↦ hcov z (.inr hz), Finset.sum_add_distrib]
  charge_pos σ _ u hu hhol hnc hZ := by
    obtain ⟨z, hz | hz⟩ := hZ
    · exact add_pos_of_pos_of_nonneg (A₁.charge_pos σ _ u hu hhol hnc ⟨z, hz⟩)
        (A₂.charge_nonneg σ _ u hu hhol)
    · exact add_pos_of_nonneg_of_pos (A₁.charge_nonneg σ _ u hu hhol)
        (A₂.charge_pos σ _ u hu hhol hnc ⟨z, hz⟩)

/-- The integer of a disc for `A₁.add A₂` is the sum of its integers for `A₁` and for `A₂`. -/
@[simp]
theorem charge_add {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) (σ : C(𝔻, Y))
    (h : IsCompact (σ ⁻¹' (Z₁ ∪ Z₂))) :
    (A₁.add A₂ h₁ h₂).charge σ h =
      A₁.charge σ (h.preimage_of_isClosed_subset σ.continuous h₁ subset_union_left) +
        A₂.charge σ (h.preimage_of_isClosed_subset σ.continuous h₂ subset_union_right) :=
  (rfl)

/-- The positive multiple of a sum of assignments is the sum of the positive multiples. The prime
keeps the root `smul_add` visible inside this namespace. -/
theorem smul_add' (m : ℕ+) {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) :
    m • A₁.add A₂ h₁ h₂ = (m • A₁).add (m • A₂) h₁ h₂ :=
  ext fun σ h ↦ by simp [mul_add]

/-- **Local charges add.** At an isolated point `z` of `σ⁻¹(Z₁ ∪ Z₂)`, the local charge
of `σ` for `A₁.add A₂` is the sum of its local charges for `A₁` and for `A₂`. -/
theorem localCharge_add {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) {σ : C(𝔻, Y)}
    {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z₁ ∪ Z₂ → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    (A₁.add A₂ h₁ h₂).localCharge σ z = A₁.localCharge σ z + A₂.localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  have hiso₁ (w : 𝔻) (hw : σ w ∈ Z₁) := hiso w (.inl hw)
  have hiso₂ (w : 𝔻) (hw : σ w ∈ Z₂) := hiso w (.inr hw)
  rw [(A₁.add A₂ h₁ h₂).localCharge_eq_charge_comp_subdisc hc hr hrR hiso,
    A₁.localCharge_eq_charge_comp_subdisc hc hr hrR hiso₁,
    A₂.localCharge_eq_charge_comp_subdisc hc hr hrR hiso₂]
  exact charge_add A₁ A₂ h₁ h₂ _ _

/-- The **sum** of positive cohomology assignments `A i` to finitely many closed sets `Zs i`: the
assignment to `⋃ i, Zs i` giving a disc the sum of its integers for the `A i`. With positive
multiples `m i • A i`, it is intended to model the weighted cycle `∑ i, m i C i` of
pseudoholomorphic curves. Since the `Zs i` are closed, a disc with compact preimage of their union
has compact preimage of each of them. -/
def sum {ι : Type*} [Fintype ι] {Zs : ι → Set Y} (A : ∀ i, PositiveCohomologyAssignment J (Zs i))
    (hZ : ∀ i, IsClosed (Zs i)) : PositiveCohomologyAssignment J (⋃ i, Zs i) where
  charge σ h :=
    ∑ i, (A i).charge σ (h.preimage_of_isClosed_subset σ.continuous (hZ i) (subset_iUnion Zs i))
  charge_eq_zero σ _ hZ' := Finset.sum_eq_zero fun i _ ↦
    (A i).charge_eq_zero σ _ fun z hz ↦ hZ' z (mem_iUnion.2 ⟨i, hz⟩)
  charge_eq_of_homotopy F hF _ _ := Finset.sum_congr rfl fun i _ ↦
    (A i).charge_eq_of_homotopy F (hF.preimage_of_isClosed_subset
      F.continuous (hZ i) (subset_iUnion Zs i)) _ _
  charge_comp o σ _ θ hθ _ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (A i).charge_comp o σ _ θ hθ _
  charge_eq_sum σ _ c r hc hr hdisj hcov _ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (A i).charge_eq_sum σ _ c r hc hr hdisj
      (fun z hz ↦ hcov z (mem_iUnion.2 ⟨i, hz⟩)) _
  charge_pos σ _ u hu hhol hnc hZ' := by
    obtain ⟨z, hz⟩ := hZ'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact Finset.sum_pos' (fun j _ ↦ (A j).charge_nonneg σ _ u hu hhol)
      ⟨i, Finset.mem_univ i, (A i).charge_pos σ _ u hu hhol hnc ⟨z, hi⟩⟩

/-- The integer of a disc for the sum of the `A i` is the sum of its integers for the `A i`. -/
@[simp]
theorem charge_sum {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    (A : ∀ i, PositiveCohomologyAssignment J (Zs i)) (hZ : ∀ i, IsClosed (Zs i)) (σ : C(𝔻, Y))
    (h : IsCompact (σ ⁻¹' ⋃ i, Zs i)) :
    (sum A hZ).charge σ h =
      ∑ i, (A i).charge σ
        (h.preimage_of_isClosed_subset σ.continuous (hZ i) (subset_iUnion Zs i)) :=
  (rfl)

/-- The positive multiple of a sum of assignments is the sum of the positive multiples. -/
theorem smul_sum (m : ℕ+) {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    (A : ∀ i, PositiveCohomologyAssignment J (Zs i)) (hZ : ∀ i, IsClosed (Zs i)) :
    m • sum A hZ = sum (fun i ↦ m • A i) hZ :=
  ext fun σ h ↦ by simp [Finset.mul_sum]

/-- **Local charges add.** At an isolated point `z` of `σ⁻¹(⋃ i, Zs i)`, the local charge
of `σ` for the sum of the `A i` is the sum of its local charges for the `A i`. -/
theorem localCharge_sum {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    (A : ∀ i, PositiveCohomologyAssignment J (Zs i)) (hZ : ∀ i, IsClosed (Zs i)) {σ : C(𝔻, Y)}
    {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ ⋃ i, Zs i → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    (sum A hZ).localCharge σ z = ∑ i, (A i).localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  have hisoi (i : ι) (w : 𝔻) (hw : σ w ∈ Zs i) := hiso w (mem_iUnion.2 ⟨i, hw⟩)
  rw [(sum A hZ).localCharge_eq_charge_comp_subdisc hc hr hrR hiso, charge_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    ((A i).localCharge_eq_charge_comp_subdisc hc hr hrR (hisoi i)).symm

/-! ### Naturality -/

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y' : Type*} [TopologicalSpace Y']
  [ChartedSpace H' Y'] [IsManifold I' ∞ Y'] {J' : SmoothAlmostComplexStructure I' Y'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {Y'' : Type*} [TopologicalSpace Y'']
  [ChartedSpace H'' Y''] [IsManifold I'' ∞ Y''] {J'' : SmoothAlmostComplexStructure I'' Y''}

/-- **Pullback of a positive cohomology assignment** along an injective pseudoholomorphic map
`f : (Y', J') → (Y, J)`: the integer of a disc `σ` in `Y'` whose preimage of `f⁻¹(Z)` is compact is
the integer of `f ∘ σ`. Injectivity keeps nonconstant discs nonconstant, and pseudoholomorphicity
keeps `J'`-holomorphic discs `J`-holomorphic. -/
def comap (f : C(Y', Y)) (hf : IsPseudoholomorphic J' J f) (hinj : Function.Injective f) :
    PositiveCohomologyAssignment J' (f ⁻¹' Z) where
  charge σ h := A.charge (f.comp σ) h
  charge_eq_zero σ h hZ := A.charge_eq_zero _ h hZ
  charge_eq_of_homotopy F hF h₀ h₁ :=
    A.charge_eq_of_homotopy ((ContinuousMap.Homotopy.refl f).comp F) hF h₀ h₁
  charge_comp o σ h θ hθ h' := A.charge_comp o (f.comp σ) h θ hθ h'
  charge_eq_sum σ h c r hc hr hdisj hcov h' := A.charge_eq_sum (f.comp σ) h c r hc hr hdisj hcov h'
  charge_pos σ h u hu hhol hnc hZ := by
    obtain ⟨z, w, hzw⟩ := hnc
    exact A.charge_pos (f.comp σ) h (f ∘ u) (fun z ↦ congrArg f (hu z))
      ((hf.isPseudoholomorphicOn univ).comp hhol (mapsTo_univ _ _)) ⟨z, w, hinj.ne hzw⟩ hZ

variable (f : C(Y', Y)) (hf : IsPseudoholomorphic J' J f) (hinj : Function.Injective f)

/-- The integer of a disc for the pulled-back assignment is the integer of its image. -/
@[simp]
theorem charge_comap (σ : C(𝔻, Y')) (h : IsCompact (σ ⁻¹' (f ⁻¹' Z))) :
    (A.comap f hf hinj).charge σ h = A.charge (f.comp σ) h :=
  (rfl)

/-- If `σ = f ∘ σ'`, the integer of `σ'` for the pulled-back assignment is the integer of `σ`. -/
theorem charge_comap_of_comp_eq {σ' : C(𝔻, Y')} {σ : C(𝔻, Y)} (hσ : f.comp σ' = σ)
    (h' : IsCompact (σ' ⁻¹' (f ⁻¹' Z))) (h : IsCompact (σ ⁻¹' Z)) :
    (A.comap f hf hinj).charge σ' h' = A.charge σ h :=
  A.charge_congr hσ _ _

/-- The local charges of the pulled-back assignment are the local charges of the image discs. -/
@[simp]
theorem localCharge_comap (σ : C(𝔻, Y')) (z : 𝔻) :
    (A.comap f hf hinj).localCharge σ z = A.localCharge (f.comp σ) z :=
  -- Both sides test compactness of the same set and evaluate the same integer: `(σ ∘ τ)⁻¹'
  -- (f⁻¹' Z)` and `((f ∘ σ) ∘ τ)⁻¹' Z` agree definitionally because `ContinuousMap.comp` and
  -- `Set.preimage` unfold to function composition, so `ContinuousMap.comp_assoc` is `rfl`.
  (rfl)

/-- If `σ = f ∘ σ'`, the local charges of `σ'` for the pulled-back assignment are those of `σ`. -/
theorem localCharge_comap_of_comp_eq {σ' : C(𝔻, Y')} {σ : C(𝔻, Y)} (hσ : f.comp σ' = σ)
    (z : 𝔻) : (A.comap f hf hinj).localCharge σ' z = A.localCharge σ z := by
  rw [localCharge_comap, hσ]

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem comap_id :
    A.comap (ContinuousMap.id Y) (isPseudoholomorphic_id J) Function.injective_id = A :=
  -- `(ContinuousMap.id Y).comp σ` reduces to `σ` by structure eta (`ContinuousMap.id_comp` is
  -- `rfl`), so every field of the pulled-back assignment is that of `A`.
  (rfl)

/-- Pulling back is functorial: pulling back along `f` and then along `g` is pulling back along
`f ∘ g`. -/
theorem comap_comap (g : C(Y'', Y')) (hg : IsPseudoholomorphic J'' J' g)
    (hginj : Function.Injective g) :
    (A.comap f hf hinj).comap g hg hginj = A.comap (f.comp g) (hf.comp hg) (hinj.comp hginj) :=
  -- The `charge` fields agree because `ContinuousMap.comp_assoc` and `Set.preimage_comp` hold by
  -- `rfl`; the remaining fields are proofs, which agree by proof irrelevance.
  (rfl)

end Naturality

/-! ### Restriction to open subsets and transport by diffeomorphisms -/

/-- **Restriction of a positive cohomology assignment** to an open subset `U ⊆ Y`, with the
restricted almost complex structure: the integer of a disc in `U` is its integer as a disc in
`Y`. -/
def restrictOpen (U : TopologicalSpace.Opens Y) :
    PositiveCohomologyAssignment (J.restrictOpen U) ((Subtype.val : U → Y) ⁻¹' Z) :=
  A.comap ⟨Subtype.val, continuous_subtypeVal⟩ (J.isPseudoholomorphic_subtype_val U)
    Subtype.val_injective

/-- The restricted assignment is the pullback along the inclusion `U → Y`. -/
theorem restrictOpen_def (U : TopologicalSpace.Opens Y) :
    A.restrictOpen U = A.comap ⟨Subtype.val, continuous_subtypeVal⟩
      (J.isPseudoholomorphic_subtype_val U) Subtype.val_injective :=
  (rfl)

/-- The integer of a disc `σ'` in an open subset `U` for the restricted assignment is the integer
of any disc `σ` in `Y` that agrees with `σ'`. -/
theorem charge_restrictOpen (U : TopologicalSpace.Opens Y) {σ' : C(𝔻, U)} {σ : C(𝔻, Y)}
    (hσ : ∀ z, (σ' z : Y) = σ z) (h' : IsCompact (σ' ⁻¹' ((Subtype.val : U → Y) ⁻¹' Z)))
    (h : IsCompact (σ ⁻¹' Z)) : (A.restrictOpen U).charge σ' h' = A.charge σ h :=
  A.charge_comap_of_comp_eq ⟨Subtype.val, continuous_subtypeVal⟩ _ _ (ContinuousMap.ext hσ) h' h

/-- The local charges of the restricted assignment are those of the discs in `Y`. -/
theorem localCharge_restrictOpen (U : TopologicalSpace.Opens Y) {σ' : C(𝔻, U)} {σ : C(𝔻, Y)}
    (hσ : ∀ z, (σ' z : Y) = σ z) (z : 𝔻) :
    (A.restrictOpen U).localCharge σ' z = A.localCharge σ z :=
  A.localCharge_comap_of_comp_eq ⟨Subtype.val, continuous_subtypeVal⟩ _ _ (ContinuousMap.ext hσ) z

section Pullback

variable [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y' : Type*} [TopologicalSpace Y']
  [ChartedSpace H' Y'] [IsManifold I' ∞ Y']

/-- **Transport of a positive cohomology assignment by a diffeomorphism** `h : Y' → Y`, to
`h⁻¹(Z)` with the pulled-back almost complex structure `h^* J`: the integer of a disc `σ` in `Y'` is
the integer of `h ∘ σ`. -/
def pullback (h : Y' ≃ₘ⟮I', I⟯ Y) :
    PositiveCohomologyAssignment (J.pullback h) (h ⁻¹' Z) :=
  A.comap ⟨h, h.continuous⟩ (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback h J)
    h.injective

/-- The transported assignment is the pullback along the underlying map of `h`. -/
theorem pullback_def (h : Y' ≃ₘ⟮I', I⟯ Y) :
    A.pullback h = A.comap ⟨h, h.continuous⟩
      (SmoothAlmostComplexStructure.isPseudoholomorphic_pullback h J) h.injective :=
  (rfl)

/-- The integer of a disc for the transported assignment is the integer of its image. -/
theorem charge_pullback (h : Y' ≃ₘ⟮I', I⟯ Y) {σ' : C(𝔻, Y')} {σ : C(𝔻, Y)}
    (hσ : ∀ z, h (σ' z) = σ z) (h' : IsCompact (σ' ⁻¹' (h ⁻¹' Z))) (hc : IsCompact (σ ⁻¹' Z)) :
    (A.pullback h).charge σ' h' = A.charge σ hc :=
  A.charge_comap_of_comp_eq ⟨h, h.continuous⟩ _ _ (ContinuousMap.ext hσ) h' hc

/-- The local charges of the transported assignment are those of the image discs. -/
theorem localCharge_pullback (h : Y' ≃ₘ⟮I', I⟯ Y) {σ' : C(𝔻, Y')} {σ : C(𝔻, Y)}
    (hσ : ∀ z, h (σ' z) = σ z) (z : 𝔻) :
    (A.pullback h).localCharge σ' z = A.localCharge σ z :=
  A.localCharge_comap_of_comp_eq ⟨h, h.continuous⟩ _ _ (ContinuousMap.ext hσ) z

end Pullback

end PositiveCohomologyAssignment

end TauCeti
