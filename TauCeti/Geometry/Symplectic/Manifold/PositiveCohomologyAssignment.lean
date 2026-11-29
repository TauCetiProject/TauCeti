/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.Analysis.Complex.UnitDisc.Manifold
public import TauCeti.Analysis.Complex.UnitDisc.Subdisc
public import TauCeti.Geometry.Symplectic.JHolomorphic.ComplexDifferentiable
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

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
arbitrary orientation-preserving embeddings.

The integers of a positive cohomology assignment are local. If `z` is an isolated point of
`σ⁻¹(Z)`, the integer of `σ` restricted to a small round disc about `z` does not depend on the
radius (`TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_eq_of_le`); this is the
**local charge** `TauCeti.PositiveCohomologyAssignment.localCharge` of `σ` at `z`, and, when
`σ⁻¹(Z)` is compact, it vanishes off `σ⁻¹(Z)`. When `σ⁻¹(Z)` is finite, `I(σ)` is the sum of
the local charges over `σ⁻¹(Z)`
(`TauCeti.PositiveCohomologyAssignment.charge_eq_sum_localCharge`). More generally, for finite
`σ⁻¹(Z)`, the integer of the restriction of `σ` to a round disc `B(c, r)` is the sum of the local
charges of `σ` at the points of `σ⁻¹(Z)` inside `B(c, r)`
(`TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_eq_sum_localCharge`), because the local
charge at an isolated point of `σ⁻¹(Z)` does not change under restriction to a round subdisc on
which the preimage of `Z` stays compact
(`TauCeti.PositiveCohomologyAssignment.localCharge_comp_subdisc`). For a `J`-holomorphic disc
that is constant near none of the points of a finite `σ⁻¹(Z)`, every local charge is positive
(`TauCeti.PositiveCohomologyAssignment.localCharge_pos`), so `I(σ)` bounds the number of points of
`σ⁻¹(Z)` (`TauCeti.PositiveCohomologyAssignment.card_le_charge`) and vanishes only when `σ` misses
`Z` (`TauCeti.PositiveCohomologyAssignment.charge_eq_zero_iff`). These are the multiplicities that
the reconstruction attaches to the components of the curve.

Positive cohomology assignments to closed sets can be added. A nonconstant `J`-holomorphic disc
has nonnegative integer, positive if it meets `Z` and zero otherwise
(`TauCeti.PositiveCohomologyAssignment.charge_nonneg`). So the integers of assignments `A₁` and
`A₂` to closed sets `Z₁` and `Z₂` add up to an assignment to `Z₁ ∪ Z₂`
(`TauCeti.PositiveCohomologyAssignment.add`), and more generally those of finitely many
assignments `A i` to closed sets `Zs i` to an assignment to `⋃ i, Zs i`
(`TauCeti.PositiveCohomologyAssignment.sum`); closedness makes the preimage of each set compact
when that of the union is
(`TauCeti.PositiveCohomologyAssignment.isCompact_preimage_of_isClosed_subset`). Multiplying the
integers by a positive integer `m` gives an assignment `m • A` to the same set, an action of the
monoid `ℕ+` that distributes over sums (`TauCeti.PositiveCohomologyAssignment.smul_add'`,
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

* `TauCeti.PositiveCohomologyAssignment.localCharge_eq_charge_comp_subdisc`: if `σ⁻¹(Z)` is
  compact and meets the disc `B(z, R)` only in `z`, the local charge of `σ` at `z` is the integer
  of `σ` on every round disc `B(z, r) ⊆ 𝔻` with `0 < r < R`.
* `TauCeti.PositiveCohomologyAssignment.charge_eq_sum_localCharge`: for finite `σ⁻¹(Z)`, `I(σ)` is
  the sum of the local charges.
* `TauCeti.PositiveCohomologyAssignment.charge_comp_subdisc_eq_sum_localCharge`: for finite
  `σ⁻¹(Z)`, the integer of `σ` on a round disc `B(c, r)` is the sum of the local charges at the
  points of `σ⁻¹(Z)` in `B(c, r)`.
* `TauCeti.PositiveCohomologyAssignment.card_le_charge`,
  `TauCeti.PositiveCohomologyAssignment.charge_eq_zero_iff`: for a `J`-holomorphic disc that is
  nowhere locally constant on a finite `σ⁻¹(Z)`, `I(σ)` is at least the number of its points, and
  is zero exactly when `σ` misses `Z`.
* `TauCeti.PositiveCohomologyAssignment.localCharge_pos_of_finite`: a `J`-holomorphic disc meeting
  `Z` in a finite set has positive local charge at each point of `σ⁻¹(Z)`.
* `TauCeti.PositiveCohomologyAssignment.charge_nonneg`: a nonconstant `J`-holomorphic disc has
  nonnegative integer.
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
subdiscs containing `σ⁻¹(Z)`, and is positive on nonconstant `J`-holomorphic discs meeting `Z`. -/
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
  have hcov : ∀ z, τ z ∈ Z → ∃ _ : Unit, (z : ℂ) ∈ ball 0 (r / r') := by
    intro z hz
    refine ⟨(), ?_⟩
    have hmem := hsub _ hz (mem_range_subdisc.1 ⟨z, rfl⟩)
    rw [mem_ball_zero_iff, lt_div_iff₀ hr']
    simpa [dist_eq_norm, abs_of_pos hr', mul_comm] using hmem
  have h'' : IsCompact ((τ.comp (subdisc 0 (r / r') h0 hpos)) ⁻¹' Z) := heq ▸ h
  rw [A.charge_eq_sum τ h' (fun _ ↦ 0) (fun _ ↦ r / r') (fun _ ↦ h0) (fun _ ↦ hpos)
    (Subsingleton.pairwise) hcov (fun _ ↦ h''), Fintype.sum_unique]
  exact (A.charge_congr heq _ _).symm

/-- If `σ⁻¹(Z)` is compact and meets the disc `B(z, R)` only in `z`, then the restriction of `σ`
to the round subdisc `B(z, r)` has compact preimage of `Z` for every `0 < r < R`: no point of
`σ⁻¹(Z)` lies on the circle `‖w - z‖ = r`. -/
theorem isCompact_preimage_comp_subdisc_of_isolated {σ : C(𝔻, Y)} (hσ : IsCompact (σ ⁻¹' Z))
    {z : 𝔻} {r R : ℝ} (hc : ‖(z : ℂ)‖ + r ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    IsCompact ((σ.comp (subdisc z r hc hr)) ⁻¹' Z) := by
  rw [ContinuousMap.coe_comp, preimage_comp]
  refine isCompact_subdisc_preimage hσ fun w hw hwr ↦ ?_
  have hwz := hiso w hw (by rwa [mem_ball, dist_eq_norm, hwr])
  rw [hwz, sub_self, norm_zero] at hwr
  exact hr.ne hwr

/-- If `σ⁻¹(Z)` is compact, so is `σ⁻¹(Z')` for every closed `Z' ⊆ Z`. -/
theorem isCompact_preimage_of_isClosed_subset {X : Type*} [TopologicalSpace X] {σ : C(X, Y)}
    (h : IsCompact (σ ⁻¹' Z)) {Z' : Set Y} (hZ' : IsClosed Z') (hsub : Z' ⊆ Z) :
    IsCompact (σ ⁻¹' Z') :=
  h.of_isClosed_subset (hZ'.preimage σ.continuous) (preimage_mono hsub)

/-! ### Local charges -/

open Classical in
/-- The **local charge** of a disc `σ` at `z ∈ 𝔻`: the limit, as the radius `r` tends to `0`, of
the integer of `σ` on the round disc `B(z, r)`, with value `0` for a radius at which that disc is
not defined or the restriction of `σ` does not have compact preimage of `Z`. It is meaningful when
these integers are eventually constant, which holds at an isolated point of a compact `σ⁻¹(Z)`:
there it is the integer of `σ` on every small enough round disc about `z`
(`TauCeti.PositiveCohomologyAssignment.localCharge_eq_charge_comp_subdisc`). Otherwise, for
instance at a non-isolated point of `σ⁻¹(Z)`, it is an unspecified junk value. -/
def localCharge (σ : C(𝔻, Y)) (z : 𝔻) : ℤ :=
  limUnder (𝓝[>] (0 : ℝ)) fun r ↦
    if h : ∃ (hc : ‖(z : ℂ)‖ + r ≤ 1) (hr : 0 < r),
        IsCompact ((σ.comp (subdisc z r hc hr)) ⁻¹' Z) then
      A.charge _ h.choose_spec.choose_spec
    else 0

/-- **The local charge at an isolated point.** If `σ⁻¹(Z)` is compact and meets the disc
`B(z, R)` only in `z`, then the local charge of `σ` at `z` is the integer of `σ` on the round
disc `B(z, r)` for every `0 < r < R` with `B(z, r) ⊆ 𝔻`. -/
theorem localCharge_eq_charge_comp_subdisc {σ : C(𝔻, Y)} (hσ : IsCompact (σ ⁻¹' Z)) {z : 𝔻}
    {r R : ℝ} (hc : ‖(z : ℂ)‖ + r ≤ 1) (hr : 0 < r) (hrR : r < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    A.localCharge σ z =
      A.charge _ (isCompact_preimage_comp_subdisc_of_isolated hσ hc hr hrR hiso) := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hr] with r' ⟨hr', hr'r⟩
  have hc' : ‖(z : ℂ)‖ + r' ≤ 1 := by linarith
  have h' := isCompact_preimage_comp_subdisc_of_isolated hσ hc' hr' (hr'r.trans_lt hrR) hiso
  rw [dite_eq_left ⟨hc', hr', h'⟩]
  refine (A.charge_comp_subdisc_eq_of_le hc' hc hr' hr'r (fun w hw hwb ↦ ?_) _ _).symm
  rw [hiso w hw (ball_subset_ball hrR.le hwb)]
  exact mem_ball_self hr'

/-- The local charge vanishes at points that `σ` does not send into `Z`. -/
theorem localCharge_eq_zero {σ : C(𝔻, Y)} (hσ : IsCompact (σ ⁻¹' Z)) {z : 𝔻} (hz : σ z ∉ Z) :
    A.localCharge σ z = 0 := by
  -- The compact set `σ⁻¹(Z)` stays a positive distance `ε` away from `z`.
  obtain ⟨ε, hε, hmiss⟩ := exists_pos_forall_notMem_ball (hσ.image continuous_coe).isClosed hz
  obtain ⟨r, hr, hrε, hc⟩ := exists_pos_lt_and_norm_add_le_one z hε
  have hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) ε → w = z :=
    fun w hw hwb ↦ (hmiss w hw hwb).elim
  rw [A.localCharge_eq_charge_comp_subdisc hσ hc hr hrε hiso]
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
  refine Finset.sum_congr rfl fun z _ ↦ (A.localCharge_eq_charge_comp_subdisc h (hc z) hr
    (by linarith : r < 2 * r) (fun w hw hwb ↦ ?_)).symm
  by_contra hwz
  have := hsep z z.property w ((hs w).1 hw) hwz
  rw [mem_ball] at hwb
  linarith

/-- **Local charges on a round subdisc.** Let `σ⁻¹(Z)` be compact, and let the restriction
`σ ∘ subdisc c r` of `σ` to the round disc `B(c, r)` also have compact preimage of `Z`. If the
point `c + r z` is alone in its disc `B(c + r z, R)` among the points of `σ⁻¹(Z)`, then the local
charge of `σ ∘ subdisc c r` at `z` is the local charge of `σ` at `c + r z`. -/
theorem localCharge_comp_subdisc {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) {c : ℂ} {r : ℝ}
    (hc : ‖c‖ + r ≤ 1) (hr : 0 < r) (h' : IsCompact ((σ.comp (subdisc c r hc hr)) ⁻¹' Z))
    {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (subdisc c r hc hr z : ℂ) R →
      w = subdisc c r hc hr z) :
    A.localCharge (σ.comp (subdisc c r hc hr)) z = A.localCharge σ (subdisc c r hc hr z) := by
  obtain ⟨ρ, hρ, hρR, hzρ⟩ := exists_pos_lt_and_norm_add_le_one z (div_pos hR hr)
  -- The isolating radius `R` of `c + r z` for `σ` gives the isolating radius `R / r` of `z` for
  -- the restriction.
  have hiso' : ∀ w, (σ.comp (subdisc c r hc hr)) w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) (R / r) →
      w = z := by
    intro w hw hwb
    refine subdisc_injective (hiso _ hw ?_)
    rw [mem_ball, dist_eq_norm, lt_div_iff₀' hr] at hwb
    simpa [dist_eq_norm, coe_subdisc_apply, ← mul_sub, norm_mul, abs_of_pos hr] using hwb
  have hcz : ‖(subdisc c r hc hr z : ℂ)‖ + r * ρ ≤ 1 := by
    rw [coe_subdisc_apply]
    have hn : ‖c + r * (z : ℂ)‖ ≤ ‖c‖ + r * ‖(z : ℂ)‖ := by
      simpa [norm_mul, abs_of_pos hr] using norm_add_le c (r * (z : ℂ))
    nlinarith
  rw [A.localCharge_eq_charge_comp_subdisc h' hzρ hρ hρR hiso',
    A.localCharge_eq_charge_comp_subdisc h hcz (mul_pos hr hρ) ((lt_div_iff₀' hr).1 hρR) hiso]
  refine A.charge_congr ?_ _ _
  ext w
  simp only [ContinuousMap.comp_apply]
  congr 1
  apply coe_injective
  simp only [coe_subdisc_apply, Complex.ofReal_mul]
  ring

open Classical in
/-- **The integer of a round subdisc.** If `σ⁻¹(Z)` is the finite set `s`, the integer of the
restriction `σ ∘ subdisc c r` of `σ` to the round disc `B(c, r)` is the sum of the local charges
of `σ` at the points of `s` inside `B(c, r)`. -/
theorem charge_comp_subdisc_eq_sum_localCharge {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z))
    (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s) {c : ℂ} {r : ℝ} (hc : ‖c‖ + r ≤ 1) (hr : 0 < r)
    (h' : IsCompact ((σ.comp (subdisc c r hc hr)) ⁻¹' Z)) :
    A.charge _ h' = ∑ z ∈ s.filter fun z : 𝔻 ↦ (z : ℂ) ∈ ball c r, A.localCharge σ z := by
  have hinj : Function.Injective (subdisc c r hc hr) := subdisc_injective
  have hfin : ((σ.comp (subdisc c r hc hr)) ⁻¹' Z).Finite :=
    (s.finite_toSet.preimage hinj.injOn).subset fun w hw ↦ (hs _).1 hw
  rw [A.charge_eq_sum_localCharge h' hfin.toFinset fun w ↦ by simp]
  refine Finset.sum_nbij (subdisc c r hc hr) (fun w hw ↦ ?_) hinj.injOn (fun z hz ↦ ?_)
    fun w _ ↦ ?_
  · rw [Set.Finite.mem_toFinset] at hw
    exact Finset.mem_filter.2 ⟨(hs _).1 hw, mem_range_subdisc.1 ⟨w, rfl⟩⟩
  · obtain ⟨hzs, hzb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    obtain ⟨w, rfl⟩ := (mem_range_subdisc (hc := hc) (hr := hr)).2 hzb
    exact ⟨w, by simpa using (hs _).2 hzs, rfl⟩
  · obtain ⟨R, hR, hiso⟩ := (subdisc c r hc hr w).exists_pos_forall_mem_ball_eq s
    exact A.localCharge_comp_subdisc h hc hr h' hR fun w' hw' ↦ hiso w' ((hs w').1 hw')

/-! ### Positivity -/

/-- **Positivity of local charges.** Let `σ` be the restriction to `𝔻` of a map `u` that is
`J`-holomorphic on the unit disc, with `σ⁻¹(Z)` compact. At an isolated point `z` of `σ⁻¹(Z)` near
which `σ` is not constant, the local charge of `σ` is positive. -/
theorem localCharge_pos {σ : C(𝔻, Y)} (hσ : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    {z : 𝔻} (hz : σ z ∈ Z) {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z)
    (hnc : ∀ ε > 0, ∃ w : 𝔻, dist (w : ℂ) z < ε ∧ σ w ≠ σ z) :
    0 < A.localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  have h := isCompact_preimage_comp_subdisc_of_isolated hσ hc hr hrR hiso
  rw [A.localCharge_eq_charge_comp_subdisc hσ hc hr hrR hiso]
  set s := subdisc (z : ℂ) r hc hr
  have hs0 : s 0 = z := coe_injective (by simp [s])
  refine A.charge_pos _ h (fun w ↦ u (z + r * w)) (fun w ↦ ?_) ?_ ?_ ⟨0, ?_⟩
  · rw [ContinuousMap.comp_apply, ← hu, coe_subdisc_apply]
  · refine hhol.comp ((isPseudoholomorphicOn_constSmooth_iff _ _ _ _).2
      (DifferentiableOn.isConstStructureJHolomorphicOn_ofComplexModule (by fun_prop)))
      fun w hw ↦ ?_
    simpa using norm_add_mul_lt_one hc hr (Complex.UnitDisc.mk w (mem_ball_zero_iff.1 hw))
  · obtain ⟨w, hwz, hσw⟩ := hnc r hr
    obtain ⟨w', rfl⟩ := (mem_range_subdisc (hc := hc) (hr := hr)).2 (mem_ball.2 hwz)
    exact ⟨w', 0, by simpa [hs0] using hσw⟩
  · simpa [hs0] using hz

/-- **Counting bound.** If `σ` is the restriction to `𝔻` of a map that is `J`-holomorphic on the
unit disc, `σ⁻¹(Z)` is the finite set `s`, and `σ` is constant near no point of `s`, then the
integer of `σ` is at least the number of points of `s`. -/
theorem card_le_charge {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s)
    (hnc : ∀ z ∈ s, ∀ ε > 0, ∃ w : 𝔻, dist (w : ℂ) z < ε ∧ σ w ≠ σ z) :
    (s.card : ℤ) ≤ A.charge σ h := by
  rw [A.charge_eq_sum_localCharge h s hs, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  obtain ⟨R, hR, hiso⟩ := z.exists_pos_forall_mem_ball_eq s
  exact A.localCharge_pos h u hu hhol ((hs z).2 hz) hR (fun w hw ↦ hiso w ((hs w).1 hw)) (hnc z hz)

/-- Under the hypotheses of `TauCeti.PositiveCohomologyAssignment.card_le_charge`, the integer of
`σ` vanishes exactly when `σ` misses `Z`. -/
theorem charge_eq_zero_iff {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s)
    (hnc : ∀ z ∈ s, ∀ ε > 0, ∃ w : 𝔻, dist (w : ℂ) z < ε ∧ σ w ≠ σ z) :
    A.charge σ h = 0 ↔ ∀ z, σ z ∉ Z := by
  refine ⟨fun h0 z hz ↦ ?_, A.charge_eq_zero σ h⟩
  have := A.card_le_charge h u hu hhol s hs hnc
  rw [h0, Nat.cast_nonpos, Finset.card_eq_zero] at this
  simpa [this] using (hs z).1 hz

/-- **Positivity of local charges on a finite intersection.** Let `σ` be the restriction to `𝔻` of
a map `u` that is `J`-holomorphic on the unit disc, meeting `Z` in a finite set `s`. Then the local
charge of `σ` at every point of `s` is positive. -/
theorem localCharge_pos_of_finite {σ : C(𝔻, Y)} (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s)
    (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    {z : 𝔻} (hz : σ z ∈ Z) : 0 < A.localCharge σ z := by
  have h : IsCompact (σ ⁻¹' Z) := (s.finite_toSet.subset fun w hw ↦ (hs w).1 hw).isCompact
  obtain ⟨R, hR, hiso⟩ := z.exists_pos_forall_mem_ball_eq s
  refine A.localCharge_pos h u hu hhol hz hR (fun w hw ↦ hiso w ((hs w).1 hw)) fun ε hε ↦ ?_
  -- Near `z` there are points of the disc outside the finite set `s`; there `σ` misses `Z`, so it
  -- differs from `σ z ∈ Z`.
  have hnhds : ball (z : ℂ) ε ∩ ball 0 1 ∈ 𝓝 (z : ℂ) :=
    inter_mem (ball_mem_nhds _ hε) (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 z.norm_lt_one))
  obtain ⟨a, ⟨haε, ha1⟩, has⟩ :=
    (infinite_of_mem_nhds (z : ℂ) hnhds).exists_notMem_finset (s.image (↑))
  refine ⟨Complex.UnitDisc.mk a (mem_ball_zero_iff.1 ha1), haε, fun hσ ↦ has ?_⟩
  exact Finset.mem_image.2 ⟨_, (hs _).1 (hσ ▸ hz), rfl⟩

/-- The local charges of a `J`-holomorphic disc meeting `Z` in a finite set are nonnegative. -/
theorem localCharge_nonneg_of_finite {σ : C(𝔻, Y)} (s : Finset 𝔻) (hs : ∀ z, σ z ∈ Z ↔ z ∈ s)
    (u : ℂ → Y) (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (z : 𝔻) : 0 ≤ A.localCharge σ z := by
  by_cases hz : σ z ∈ Z
  · exact (A.localCharge_pos_of_finite s hs u hu hhol hz).le
  · exact (A.localCharge_eq_zero_of_notMem s hs fun hzs ↦ hz ((hs z).2 hzs)).ge

/-! ### Sums and positive multiples -/

/-- A nonconstant `J`-holomorphic disc has nonnegative integer: positive if it meets `Z`, and zero
otherwise. -/
theorem charge_nonneg (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y)
    (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1))
    (hnc : ∃ z w, σ z ≠ σ w) : 0 ≤ A.charge σ h := by
  by_cases hZ : ∃ z, σ z ∈ Z
  · exact (A.charge_pos σ h u hu hhol hnc hZ).le
  · exact (A.charge_eq_zero σ h fun z hz ↦ hZ ⟨z, hz⟩).ge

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

/-- At an isolated point `z` of a compact `σ⁻¹(Z)`, the local charge of `σ` for `m • A` is `m`
times its local charge for `A`. -/
theorem localCharge_smul (m : ℕ+) {σ : C(𝔻, Y)} (hσ : IsCompact (σ ⁻¹' Z)) {z : 𝔻} {R : ℝ}
    (hR : 0 < R) (hiso : ∀ w, σ w ∈ Z → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    (m • A).localCharge σ z = (m : ℕ) * A.localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  rw [(m • A).localCharge_eq_charge_comp_subdisc hσ hc hr hrR hiso,
    A.localCharge_eq_charge_comp_subdisc hσ hc hr hrR hiso, charge_smul]

/-- The **sum** of positive cohomology assignments `A₁` and `A₂` to closed sets `Z₁` and `Z₂`: the
assignment to `Z₁ ∪ Z₂` giving a disc the sum of its integers for `A₁` and for `A₂`. It is intended
to model the sum of two cycles of pseudoholomorphic curves. Since `Z₁` and `Z₂` are closed, a disc
with compact preimage of `Z₁ ∪ Z₂` has compact preimages of `Z₁` and of `Z₂`. -/
def add {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) :
    PositiveCohomologyAssignment J (Z₁ ∪ Z₂) where
  charge σ h :=
    A₁.charge σ (isCompact_preimage_of_isClosed_subset h h₁ subset_union_left) +
      A₂.charge σ (isCompact_preimage_of_isClosed_subset h h₂ subset_union_right)
  charge_eq_zero σ _ hZ := by
    rw [A₁.charge_eq_zero σ _ fun z hz ↦ hZ z (.inl hz),
      A₂.charge_eq_zero σ _ fun z hz ↦ hZ z (.inr hz), add_zero]
  charge_eq_of_homotopy F hF _ _ := by
    rw [A₁.charge_eq_of_homotopy F (isCompact_preimage_of_isClosed_subset
        (σ := F.toContinuousMap) hF h₁ subset_union_left),
      A₂.charge_eq_of_homotopy F (isCompact_preimage_of_isClosed_subset
        (σ := F.toContinuousMap) hF h₂ subset_union_right)]
  charge_comp o σ _ θ hθ _ := by rw [A₁.charge_comp o σ _ θ hθ, A₂.charge_comp o σ _ θ hθ, mul_add]
  charge_eq_sum σ _ c r hc hr hdisj hcov _ := by
    rw [A₁.charge_eq_sum σ _ c r hc hr hdisj fun z hz ↦ hcov z (.inl hz),
      A₂.charge_eq_sum σ _ c r hc hr hdisj fun z hz ↦ hcov z (.inr hz), Finset.sum_add_distrib]
  charge_pos σ _ u hu hhol hnc hZ := by
    obtain ⟨z, hz | hz⟩ := hZ
    · exact add_pos_of_pos_of_nonneg (A₁.charge_pos σ _ u hu hhol hnc ⟨z, hz⟩)
        (A₂.charge_nonneg σ _ u hu hhol hnc)
    · exact add_pos_of_nonneg_of_pos (A₁.charge_nonneg σ _ u hu hhol hnc)
        (A₂.charge_pos σ _ u hu hhol hnc ⟨z, hz⟩)

/-- The integer of a disc for `A₁.add A₂` is the sum of its integers for `A₁` and for `A₂`. -/
@[simp]
theorem charge_add {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) (σ : C(𝔻, Y))
    (h : IsCompact (σ ⁻¹' (Z₁ ∪ Z₂))) :
    (A₁.add A₂ h₁ h₂).charge σ h =
      A₁.charge σ (isCompact_preimage_of_isClosed_subset h h₁ subset_union_left) +
        A₂.charge σ (isCompact_preimage_of_isClosed_subset h h₂ subset_union_right) :=
  (rfl)

/-- The positive multiple of a sum of assignments is the sum of the positive multiples. The prime
keeps the root `smul_add` visible inside this namespace. -/
theorem smul_add' (m : ℕ+) {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) :
    m • A₁.add A₂ h₁ h₂ = (m • A₁).add (m • A₂) h₁ h₂ :=
  ext fun σ h ↦ by simp [mul_add]

/-- **Local charges add.** At an isolated point `z` of a compact `σ⁻¹(Z₁ ∪ Z₂)`, the local charge
of `σ` for `A₁.add A₂` is the sum of its local charges for `A₁` and for `A₂`. -/
theorem localCharge_add {Z₁ Z₂ : Set Y} (A₁ : PositiveCohomologyAssignment J Z₁)
    (A₂ : PositiveCohomologyAssignment J Z₂) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) {σ : C(𝔻, Y)}
    (hσ : IsCompact (σ ⁻¹' (Z₁ ∪ Z₂))) {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ Z₁ ∪ Z₂ → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    (A₁.add A₂ h₁ h₂).localCharge σ z = A₁.localCharge σ z + A₂.localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  have hiso₁ (w : 𝔻) (hw : σ w ∈ Z₁) := hiso w (.inl hw)
  have hiso₂ (w : 𝔻) (hw : σ w ∈ Z₂) := hiso w (.inr hw)
  rw [(A₁.add A₂ h₁ h₂).localCharge_eq_charge_comp_subdisc hσ hc hr hrR hiso,
    A₁.localCharge_eq_charge_comp_subdisc (isCompact_preimage_of_isClosed_subset hσ h₁
      subset_union_left) hc hr hrR hiso₁,
    A₂.localCharge_eq_charge_comp_subdisc (isCompact_preimage_of_isClosed_subset hσ h₂
      subset_union_right) hc hr hrR hiso₂]
  exact charge_add A₁ A₂ h₁ h₂ _ _

/-- The **sum** of positive cohomology assignments `A i` to finitely many closed sets `Zs i`: the
assignment to `⋃ i, Zs i` giving a disc the sum of its integers for the `A i`. With positive
multiples `m i • A i`, it is intended to model the weighted cycle `∑ i, m i C i` of
pseudoholomorphic curves. Since the `Zs i` are closed, a disc with compact preimage of their union
has compact preimage of each of them. -/
def sum {ι : Type*} [Fintype ι] {Zs : ι → Set Y} (A : ∀ i, PositiveCohomologyAssignment J (Zs i))
    (hZ : ∀ i, IsClosed (Zs i)) : PositiveCohomologyAssignment J (⋃ i, Zs i) where
  charge σ h :=
    ∑ i, (A i).charge σ (isCompact_preimage_of_isClosed_subset h (hZ i) (subset_iUnion Zs i))
  charge_eq_zero σ _ hZ' := Finset.sum_eq_zero fun i _ ↦
    (A i).charge_eq_zero σ _ fun z hz ↦ hZ' z (mem_iUnion.2 ⟨i, hz⟩)
  charge_eq_of_homotopy F hF _ _ := Finset.sum_congr rfl fun i _ ↦
    (A i).charge_eq_of_homotopy F (isCompact_preimage_of_isClosed_subset
      (σ := F.toContinuousMap) hF (hZ i) (subset_iUnion Zs i)) _ _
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
    exact Finset.sum_pos' (fun j _ ↦ (A j).charge_nonneg σ _ u hu hhol hnc)
      ⟨i, Finset.mem_univ i, (A i).charge_pos σ _ u hu hhol hnc ⟨z, hi⟩⟩

/-- The integer of a disc for the sum of the `A i` is the sum of its integers for the `A i`. -/
@[simp]
theorem charge_sum {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    (A : ∀ i, PositiveCohomologyAssignment J (Zs i)) (hZ : ∀ i, IsClosed (Zs i)) (σ : C(𝔻, Y))
    (h : IsCompact (σ ⁻¹' ⋃ i, Zs i)) :
    (sum A hZ).charge σ h =
      ∑ i, (A i).charge σ (isCompact_preimage_of_isClosed_subset h (hZ i) (subset_iUnion Zs i)) :=
  (rfl)

/-- The positive multiple of a sum of assignments is the sum of the positive multiples. -/
theorem smul_sum (m : ℕ+) {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    (A : ∀ i, PositiveCohomologyAssignment J (Zs i)) (hZ : ∀ i, IsClosed (Zs i)) :
    m • sum A hZ = sum (fun i ↦ m • A i) hZ :=
  ext fun σ h ↦ by simp [Finset.mul_sum]

/-- **Local charges add.** At an isolated point `z` of a compact `σ⁻¹(⋃ i, Zs i)`, the local charge
of `σ` for the sum of the `A i` is the sum of its local charges for the `A i`. -/
theorem localCharge_sum {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    (A : ∀ i, PositiveCohomologyAssignment J (Zs i)) (hZ : ∀ i, IsClosed (Zs i)) {σ : C(𝔻, Y)}
    (hσ : IsCompact (σ ⁻¹' ⋃ i, Zs i)) {z : 𝔻} {R : ℝ} (hR : 0 < R)
    (hiso : ∀ w, σ w ∈ ⋃ i, Zs i → (w : ℂ) ∈ ball (z : ℂ) R → w = z) :
    (sum A hZ).localCharge σ z = ∑ i, (A i).localCharge σ z := by
  obtain ⟨r, hr, hrR, hc⟩ := exists_pos_lt_and_norm_add_le_one z hR
  have hσi (i : ι) : IsCompact (σ ⁻¹' Zs i) :=
    isCompact_preimage_of_isClosed_subset hσ (hZ i) (subset_iUnion Zs i)
  have hisoi (i : ι) (w : 𝔻) (hw : σ w ∈ Zs i) := hiso w (mem_iUnion.2 ⟨i, hw⟩)
  rw [(sum A hZ).localCharge_eq_charge_comp_subdisc hσ hc hr hrR hiso, charge_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    ((A i).localCharge_eq_charge_comp_subdisc (hσi i) hc hr hrR (hisoi i)).symm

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
