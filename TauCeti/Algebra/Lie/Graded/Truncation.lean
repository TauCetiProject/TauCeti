/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Lie.Graded.Quotient
public import TauCeti.Algebra.Lie.Graded.Supported
public import TauCeti.Algebra.Lie.Quotient
public import TauCeti.Algebra.PositiveDegrees.Scale.Grading
public import Mathlib.Algebra.Lie.Nilpotent
import TauCeti.Algebra.DirectSum.Internal

/-!
# Degree ideals and nilpotent truncations

For a positively graded Lie algebra, the sum of the homogeneous pieces above a degree cutoff is a
homogeneous Lie ideal `PositiveDegrees.degreeIdeal`. Bracketing adds degrees, so the lower central
series lies in these ideals and every degree truncation `PositiveDegrees.truncatedLie` is
nilpotent. The truncations inherit a positive grading, and the surjective transitions between
cutoffs are the quotient maps `LieIdeal.factor`. Degree quotients and cutoff transitions
also commute with selecting an additive set of supported degrees.

The transition from order `k + 1` to order `k` has central kernel, equal to the sum of the
surviving pieces of degree exactly `k + 1`. Each stage of the tower of truncations is therefore a
central extension of the previous one.

Scaling the degree by a positive integer `c` identifies the order-`k` truncation for the
scaled degree with the order-`⌊k / c⌋` truncation for the original degree.

No freeness, finite rank, or assumption on the coefficient ring beyond commutativity is needed.

## Main definitions

* `TauCeti.PositiveDegrees.degreeIdeal`: the homogeneous Lie ideal of terms of degree above `k`.
* `TauCeti.PositiveDegrees.truncatedLie`: the quotient by the degree ideal.
* `TauCeti.PositiveDegrees.truncatedGrading`: the images of the homogeneous pieces in the
  truncation, which is again a graded Lie algebra.
* `TauCeti.PositiveDegrees.truncationMap`: the transition between truncations.

## Main results

* `TauCeti.PositiveDegrees.lowerCentralSeries_le_degreeIdeal`: the `k`-th term of the lower
  central series lies in the degree ideal of cutoff `k`.
* `TauCeti.PositiveDegrees.ker_truncationMap_eq_iSup`: the kernel of a transition is the sum of
  the surviving pieces with degrees in the interval between the two cutoffs.
* `TauCeti.PositiveDegrees.ker_truncationMap_succ_le_center`: the kernel of the transition from
  order `k + 1` to order `k` is central.

Adapted from `Mei/Algebra/Lie/Graded/Truncation/{Basic,Transition}.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7`, released under Apache 2.0.
The supported-degree image results are adapted from
`Mei/Algebra/Lie/Graded/Supported.lean` in the same repository, commit
`a79c57178cc83666fc244ca6e6eeaa722e9b8bc7` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
The scaling comparison is adapted from `Mei/Algebra/Lie/BCH/ChangeDegree.lean` in the same
repository, commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex, Claude.
-/

public section

namespace TauCeti.PositiveDegrees

variable {N : Type*} [AddCommMonoid N] {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L)

/-- Bracketing terms above cutoffs `k` and `l` gives terms above `k + l + 1`. -/
theorem lie_mem_degreeSubmodule [SetLike.GradedBracket ℒ ℒ] {k l : ℕ} {x y : L}
    (hx : x ∈ d.degreeSubmodule ℒ k) (hy : y ∈ d.degreeSubmodule ℒ l) :
    ⁅x, y⁆ ∈ d.degreeSubmodule ℒ (k + l + 1) := by
  rw [degreeSubmodule_def] at hx hy
  refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ d.degreeSubmodule ℒ (k + l + 1))
    hx (fun n x hx => ?_) (by simp) (fun x z hx hz => by simpa [add_lie] using add_mem hx hz)
  refine Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ d.degreeSubmodule ℒ (k + l + 1))
    hy (fun m y hy => ?_) (by simp) (fun y z hy hz => by simpa [lie_add] using add_mem hy hz)
  refine d.le_degreeSubmodule ℒ (n := n.val + m.val) ?_ ?_
  · have := n.property
    have := m.property
    rw [map_add]
    omega
  · simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hx hy

variable [DecidableEq N] [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The homogeneous Lie ideal of terms of degree above `k`, denoted `F^{k+1}` in the literature. -/
def degreeIdeal (k : ℕ) : LieIdeal R L where
  toSubmodule := d.degreeSubmodule ℒ k
  lie_mem := by
    intro x y hy
    have hx : x ∈ d.degreeSubmodule ℒ 0 := by simp
    exact d.degreeSubmodule_antitone ℒ (by omega : k ≤ 0 + k + 1)
      (d.lie_mem_degreeSubmodule ℒ hx hy)

@[simp]
theorem degreeIdeal_toSubmodule (k : ℕ) :
    (d.degreeIdeal ℒ k).toSubmodule = d.degreeSubmodule ℒ k := (rfl)

variable (c : ℕ) [NeZero c] in
/-- The order-`k` degree ideal for the scaled degree function is the order-`⌊k / c⌋`
degree ideal for the original one. -/
@[simp]
theorem degreeIdeal_scale (k : ℕ) :
    (d.scale c).degreeIdeal ℒ k = d.degreeIdeal ℒ (k / c) :=
  LieSubmodule.toSubmodule_injective (by simp only [degreeIdeal_toSubmodule, degreeSubmodule_scale])

/-- Every homogeneous piece above the cutoff lies in the degree ideal. -/
theorem le_degreeIdeal {n : N} {k : ℕ} (hn : (k : ℤ) < d.degree n) :
    ℒ n ≤ (d.degreeIdeal ℒ k).toSubmodule :=
  d.le_degreeSubmodule ℒ hn

/-- Degree-ideal membership is characterized by the vanishing of the low-degree components. -/
theorem mem_degreeIdeal_iff {x : L} {k : ℕ} :
    x ∈ d.degreeIdeal ℒ k ↔ ∀ n, d.degree n ≤ k → (DirectSum.decompose ℒ x n : L) = 0 :=
  d.mem_degreeSubmodule_iff ℒ

/-- The degree ideal is graded. -/
theorem degreeIdeal_isGraded (k : ℕ) :
    DirectSum.SetLike.IsHomogeneous ℒ (d.degreeIdeal ℒ k).toSubmodule :=
  d.degreeSubmodule_isHomogeneous ℒ k

/-- Degree ideals decrease as the cutoff increases. -/
theorem degreeIdeal_antitone : Antitone (d.degreeIdeal ℒ) :=
  d.degreeSubmodule_antitone ℒ

/-- The ideal of terms above order zero is the whole positively graded Lie algebra. -/
@[simp]
theorem degreeIdeal_zero : d.degreeIdeal ℒ 0 = ⊤ := by
  apply LieSubmodule.toSubmodule_injective
  simp

/-- Brackets add filtration orders. -/
theorem lie_degreeIdeal_le (k l : ℕ) :
    ⁅d.degreeIdeal ℒ k, d.degreeIdeal ℒ l⁆ ≤ d.degreeIdeal ℒ (k + l + 1) :=
  (LieSubmodule.lie_le_iff _ _ _).mpr fun _ hx _ hy => d.lie_mem_degreeSubmodule ℒ hx hy

/-- Mathlib's zero-based lower central series lies in the degree ideal of the same cutoff. -/
theorem lowerCentralSeries_le_degreeIdeal (k : ℕ) :
    LieModule.lowerCentralSeries R L L k ≤ d.degreeIdeal ℒ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, ← d.degreeIdeal_zero ℒ]
    exact (LieSubmodule.mono_lie le_rfl ih).trans (by simpa using d.lie_degreeIdeal_le ℒ 0 k)

/-- The order-`k` Lie truncation, retaining the homogeneous degrees at most `k`. -/
abbrev truncatedLie (k : ℕ) := L ⧸ d.degreeIdeal ℒ k

section Scale

variable (c : ℕ) [NeZero c]

/-- The identity on representatives identifies an original truncation with the corresponding
scaled truncation. -/
def truncatedScaleEquiv (k : ℕ) : d.truncatedLie ℒ (k / c) ≃ₗ⁅R⁆
    (d.scale c).truncatedLie ℒ k :=
  (d.degreeIdeal ℒ (k / c)).quotEquivOfEq _ (d.degreeIdeal_scale ℒ c k).symm

/-- The truncation equivalence sends a class to the class of the same Lie element. -/
@[simp]
theorem truncatedScaleEquiv_mk (k : ℕ) (x : L) :
    d.truncatedScaleEquiv ℒ c k (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk x :=
  LieIdeal.quotEquivOfEq_mk _ _ _ _

/-- The inverse truncation equivalence also preserves representatives. -/
@[simp]
theorem truncatedScaleEquiv_symm_mk (k : ℕ) (x : L) :
    (d.truncatedScaleEquiv ℒ c k).symm (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk x :=
  LieIdeal.quotEquivOfEq_symm_mk _ _ _ _

end Scale

/-- The `k`-th lower central term of the order-`k` truncation vanishes. -/
theorem lowerCentralSeries_truncatedLie_eq_bot (k : ℕ) :
    LieModule.lowerCentralSeries R (d.truncatedLie ℒ k) (d.truncatedLie ℒ k) k = ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq k (d.degreeIdeal ℒ k).surjective_mkQ,
    LieIdeal.map_eq_bot_iff, LieIdeal.mkQ_ker]
  exact d.lowerCentralSeries_le_degreeIdeal ℒ k

/-- Every finite degree truncation is nilpotent. -/
instance truncatedLie_isNilpotent (k : ℕ) : LieRing.IsNilpotent (d.truncatedLie ℒ k) :=
  LieModule.IsNilpotent.mk _ (d.lowerCentralSeries_truncatedLie_eq_bot ℒ k)

/-- The order-zero truncation is trivial: every degree is strictly positive. -/
instance truncatedLie_zero_subsingleton : Subsingleton (d.truncatedLie ℒ 0) :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨x, rfl⟩ := (d.degreeIdeal ℒ 0).surjective_mkQ x
    exact (d.degreeIdeal ℒ 0).mkQ_eq_zero.mpr (by simp)

/-- The order-one truncation is abelian: brackets of positive degrees have order at least two. -/
instance truncatedLie_one_isLieAbelian : IsLieAbelian (d.truncatedLie ℒ 1) :=
  (LieModule.trivial_iff_lower_central_eq_bot R _ _).mpr
    (d.lowerCentralSeries_truncatedLie_eq_bot ℒ 1)

/-- The degree-`n` piece of the truncation is the image of the degree-`n` piece of `L`. -/
def truncatedGrading (k : ℕ) (n : N) : Submodule R (d.truncatedLie ℒ k) :=
  (ℒ n).map (d.degreeIdeal ℒ k).toSubmodule.mkQ

/-- Each truncated homogeneous piece is the image of the original piece. -/
theorem truncatedGrading_eq (k : ℕ) (n : N) :
    d.truncatedGrading ℒ k n = (ℒ n).map (d.degreeIdeal ℒ k).toSubmodule.mkQ := (rfl)

/-- An element of the truncation has degree `n` exactly when it has a representative of degree
`n`. -/
theorem mem_truncatedGrading_iff {k : ℕ} {n : N} {y : d.truncatedLie ℒ k} :
    y ∈ d.truncatedGrading ℒ k n ↔ ∃ x ∈ ℒ n, LieSubmodule.Quotient.mk x = y :=
  Submodule.mem_map

/-- The truncated pieces form a Lie grading of the truncation. -/
noncomputable instance instGradedLieAlgebraTruncatedGrading (k : ℕ) :
    GradedLieAlgebra (d.truncatedGrading ℒ k) := by
  have : SetLike.GradedBracket (InternalGrading.ofDecomposition ℒ).piece
      (InternalGrading.ofDecomposition ℒ).piece := by
    rw [InternalGrading.ofDecomposition_piece]
    infer_instance
  have hpieces : d.truncatedGrading ℒ k =
      ((InternalGrading.ofDecomposition ℒ).quotient (d.degreeIdeal ℒ k).toSubmodule
        ((InternalGrading.isHomogeneous_ofDecomposition_piece_iff ℒ _).mpr
          (d.degreeIdeal_isGraded ℒ k))).piece :=
    funext fun n => by
      simp only [InternalGrading.quotient_piece, InternalGrading.ofDecomposition_piece,
        truncatedGrading_eq, LinearMap.restrictScalars_self]
  rw [hpieces]
  exact LieIdeal.instGradedLieAlgebraQuotient (d.degreeIdeal ℒ k) _ _

/-- Truncating a positive grading preserves positivity. -/
instance truncatedGrading_isPositiveGrading (k : ℕ) :
    IsPositiveGrading d (d.truncatedGrading ℒ k) where
  eq_bot n hn := by
    rw [truncatedGrading_eq, IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) n hn, Submodule.map_bot]

/-- Homogeneous projection in the truncation commutes with the quotient map. -/
@[simp]
theorem decompose_truncatedGrading_mk (k : ℕ) (n : N) (x : L) :
    (DirectSum.decompose (d.truncatedGrading ℒ k) (Submodule.Quotient.mk x) n :
      d.truncatedLie ℒ k) = Submodule.Quotient.mk (DirectSum.decompose ℒ x n : L) :=
  (DirectSum.map_decompose_shift ℒ (d.truncatedGrading ℒ k)
    (d.degreeIdeal ℒ k).mkQ.toLinearMap.toAddMonoidHom id Function.injective_id
    (fun _ x hx => (d.mem_truncatedGrading_iff ℒ).mpr ⟨x, hx, rfl⟩) n x).symm

/-- Pieces above the cutoff vanish in the truncation. -/
@[simp]
theorem truncatedGrading_eq_bot {k : ℕ} {n : N} (hn : (k : ℤ) < d.degree n) :
    d.truncatedGrading ℒ k n = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨y, hy, rfl⟩
  exact (d.degreeIdeal ℒ k).mkQ_eq_zero.mpr (d.le_degreeIdeal ℒ hn hy)

/-- Every nonzero truncated piece has nonzero positive degree at or below the cutoff. -/
theorem mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot {k : ℕ} {n : N}
    (hn : d.truncatedGrading ℒ k n ≠ ⊥) : n ∈ d.cutoff k \ {0} := by
  have hp : n ∈ d.monoid ∧ n ≠ 0 :=
    ⟨by
      by_contra h
      exact hn (IsPositiveGrading.eq_bot (d := d) (ℒ := d.truncatedGrading ℒ k) n (.inl h)),
      fun h => hn (IsPositiveGrading.eq_bot (d := d) (ℒ := d.truncatedGrading ℒ k) n (.inr h))⟩
  exact ⟨d.mem_cutoff.mpr ⟨hp.1, le_of_not_gt fun h => hn (d.truncatedGrading_eq_bot ℒ h)⟩,
    hp.2⟩

/-- Summing the homogeneous components in the cutoff recovers a truncated element. -/
theorem sum_homogeneousComponent_cutoff (k : ℕ) (z : d.truncatedLie ℒ k) :
    (∑ n : d.cutoff k, homogeneousComponent (d.truncatedGrading ℒ k) n.val z) = z := by
  classical
  let G := d.truncatedGrading ℒ k
  let s := (d.finite_cutoff k).toFinset
  rw [← Finset.sum_subtype s (fun n => (d.finite_cutoff k).mem_toFinset)
    (fun n => homogeneousComponent G n z)]
  simp only [homogeneousComponent_apply]
  have hs : (DirectSum.decompose G z).support ⊆ s := by
    intro n hn
    rw [Set.Finite.mem_toFinset]
    have hn' := (DirectSum.mem_support_decompose_iff G).mp hn
    refine (d.mem_cutoff_sdiff_zero_of_truncatedGrading_ne_bot ℒ ?_).1
    intro he
    have hm := homogeneousComponent_mem G n z
    have he' : G n = ⊥ := he
    rw [he', Submodule.mem_bot, homogeneousComponent_apply] at hm
    exact hn' hm
  exact (DFinsupp.sum_of_support_subset (f := DirectSum.decompose G z)
    (g := fun n (a : G n) => a.val) hs
    (fun n _ => ZeroMemClass.coe_zero (G n))).symm.trans (DirectSum.sum_support_decompose G z)

/-- The surjective transition from the truncation of order `l` to the truncation of order
`k ≤ l`. -/
def truncationMap {k l : ℕ} (h : k ≤ l) : d.truncatedLie ℒ l →ₗ⁅R⁆ d.truncatedLie ℒ k :=
  LieIdeal.factor (d.degreeIdeal_antitone ℒ h)

/-- The transition map is the canonical factor map of the decreasing degree ideals. -/
theorem truncationMap_eq_factor {k l : ℕ} (h : k ≤ l) :
    d.truncationMap ℒ h = LieIdeal.factor (d.degreeIdeal_antitone ℒ h) := (rfl)

/-- A truncation transition sends the class of a representative to the class of the same
representative. -/
@[simp]
theorem truncationMap_mk {k l : ℕ} (h : k ≤ l) (x : L) :
    d.truncationMap ℒ h (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk x :=
  LieIdeal.factor_apply _ _

/-- The transition at the same order is the identity. -/
@[simp]
theorem truncationMap_refl (k : ℕ) : d.truncationMap ℒ (le_refl k) = LieHom.id :=
  LieIdeal.factor_refl _

/-- Successive transitions compose to the direct transition. -/
@[simp]
theorem truncationMap_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (d.truncationMap ℒ hkl).comp (d.truncationMap ℒ hlm) =
      d.truncationMap ℒ (hkl.trans hlm) :=
  LieIdeal.factor_comp _ _

/-- Transitions are surjective. -/
theorem truncationMap_surjective {k l : ℕ} (h : k ≤ l) :
    Function.Surjective (d.truncationMap ℒ h) :=
  LieIdeal.factor_surjective _

/-- Only the degrees in `(k, l]` survive in the kernel of the transition from order `l` to
order `k`. -/
theorem ker_truncationMap_eq_iSup {k l : ℕ} (h : k ≤ l) :
    (d.truncationMap ℒ h).ker.toSubmodule =
      ⨆ n : {n : N // (k : ℤ) < d.degree n ∧ d.degree n ≤ l}, d.truncatedGrading ℒ l n := by
  have hle : d.degreeIdeal ℒ l ≤ (d.degreeIdeal ℒ k).mkQ.ker := by
    simpa only [LieIdeal.mkQ_ker] using d.degreeIdeal_antitone ℒ h
  have hlift := (d.degreeIdeal ℒ l).eq_liftQ (g := d.truncationMap ℒ h) (h := hle)
    (d.truncationMap_mk ℒ h)
  have hpieces : (d.truncationMap ℒ h).ker.toSubmodule =
      ⨆ n : {n : N // (k : ℤ) < d.degree n}, d.truncatedGrading ℒ l n := by
    rw [hlift, LieIdeal.ker_liftQ_mkQ,
      LieIdeal.coe_map_of_surjective (d.degreeIdeal ℒ l).surjective_mkQ,
      degreeIdeal_toSubmodule, degreeSubmodule_def, Submodule.map_iSup]
    simp only [truncatedGrading_eq]
    exact iSup_congr fun n => by rw [LieIdeal.coe_mkQ]
  rw [hpieces]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    by_cases hn : d.degree n ≤ l
    · exact le_iSup_of_le ⟨n, n.property, hn⟩ le_rfl
    · rw [d.truncatedGrading_eq_bot ℒ (lt_of_not_ge hn)]
      exact bot_le
  · exact iSup_le fun n => le_iSup_of_le ⟨n, n.property.1⟩ le_rfl

/-- A nonzero component of a kernel element has degree strictly above the target
cutoff and at most the source cutoff. -/
theorem degree_bounds_of_homogeneousComponent_ne_zero_of_mem_ker_truncationMap
    {k l : ℕ} (h : k ≤ l) {z : d.truncatedLie ℒ l} (hz : z ∈ (d.truncationMap ℒ h).ker)
    {n : N} (hn : homogeneousComponent (d.truncatedGrading ℒ l) n z ≠ 0) :
    (k : ℤ) < d.degree n ∧ d.degree n ≤ l := by
  rw [← LieSubmodule.mem_toSubmodule, d.ker_truncationMap_eq_iSup ℒ h] at hz
  by_contra hne
  rw [homogeneousComponent_apply] at hn
  exact hn ((TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero (d.truncatedGrading ℒ l)
    {m | (k : ℤ) < d.degree m ∧ d.degree m ≤ l}).mp hz n hne)

/-- A truncation transition maps each homogeneous piece onto the corresponding piece. -/
theorem map_truncationMap_truncatedGrading {k l : ℕ} (h : k ≤ l) (n : N) :
    (d.truncatedGrading ℒ l n).map (d.truncationMap ℒ h).toLinearMap =
      d.truncatedGrading ℒ k n := by
  rw [truncatedGrading_eq, truncatedGrading_eq, ← Submodule.map_comp]
  congr 1
  ext x
  exact d.truncationMap_mk ℒ h x

/-- Taking a degree quotient commutes with selecting an additive set of degrees. -/
@[simp]
theorem map_mkQ_supportedLieSubalgebra (S : AddSubsemigroup N) (k : ℕ) :
    (supportedLieSubalgebra ℒ S).map (d.degreeIdeal ℒ k).mkQ =
      supportedLieSubalgebra (d.truncatedGrading ℒ k) S := by
  simpa only [LieIdeal.coe_mkQ, ← d.truncatedGrading_eq ℒ k] using
    map_supportedLieSubalgebra ℒ S (d.degreeIdeal ℒ k).mkQ

/-- Lowering the cutoff maps a supported Lie subalgebra onto its lower-order counterpart. -/
@[simp]
theorem map_truncationMap_supportedLieSubalgebra (S : AddSubsemigroup N)
    {k l : ℕ} (h : k ≤ l) :
    (supportedLieSubalgebra (d.truncatedGrading ℒ l) S).map (d.truncationMap ℒ h) =
      supportedLieSubalgebra (d.truncatedGrading ℒ k) S := by
  simpa only [d.map_truncationMap_truncatedGrading ℒ h] using
    map_supportedLieSubalgebra (d.truncatedGrading ℒ l) S (d.truncationMap ℒ h)

/-- The kernel of the transition from order `k + 1` to order `k` is exactly the sum of the pieces
of the newly retained degree `k + 1`. -/
theorem ker_truncationMap_succ (k : ℕ) :
    (d.truncationMap ℒ (Nat.le_succ k)).ker.toSubmodule =
      ⨆ n : {n : N // d.degree n = (k : ℤ) + 1}, d.truncatedGrading ℒ (k + 1) n := by
  rw [ker_truncationMap_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun n => le_iSup_of_le ⟨n, ?_⟩ le_rfl
    have := n.property
    push_cast at this
    omega
  · refine iSup_le fun n => le_iSup_of_le ⟨n, ?_⟩ le_rfl
    have := n.property
    constructor <;> omega

/-- Successive truncations are central extensions: the kernel of the transition from order `k + 1`
to order `k` is central. -/
theorem ker_truncationMap_succ_le_center (k : ℕ) :
    (d.truncationMap ℒ (Nat.le_succ k)).ker ≤ LieAlgebra.center R (d.truncatedLie ℒ (k + 1)) := by
  rw [truncationMap, LieIdeal.ker_factor_le_center_iff]
  simpa only [degreeIdeal_zero, zero_add] using d.lie_degreeIdeal_le ℒ 0 k

/-- In the truncation of order `m ≤ k + l + 1`, the kernels of the transitions to orders `k` and
`l` have zero bracket. -/
theorem lie_ker_truncationMap_eq_bot {k l m : ℕ} (hk : k ≤ m) (hl : l ≤ m) (hm : m ≤ k + l + 1) :
    ⁅(d.truncationMap ℒ hk).ker, (d.truncationMap ℒ hl).ker⁆ = ⊥ := by
  rw [eq_bot_iff, LieSubmodule.lie_le_iff]
  intro x hx y hy
  obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (d.degreeIdeal ℒ m) x
  obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' (d.degreeIdeal ℒ m) y
  rw [LieHom.mem_ker, LieSubmodule.Quotient.mk'_apply, truncationMap_mk,
    LieSubmodule.Quotient.mk_eq_zero'] at hx hy
  rw [LieSubmodule.mem_bot, LieSubmodule.Quotient.mk'_apply,
    LieSubmodule.Quotient.mk'_apply, ← LieSubmodule.Quotient.mk_bracket,
    LieSubmodule.Quotient.mk_eq_zero']
  exact d.degreeIdeal_antitone ℒ hm (d.lie_degreeIdeal_le ℒ k l (LieSubmodule.lie_mem_lie hx hy))

/-- The kernel of the transition from order `k + 1` to order `k` is abelian. -/
instance isLieAbelian_ker_truncationMap_succ (k : ℕ) :
    IsLieAbelian (d.truncationMap ℒ (Nat.le_succ k)).ker :=
  LieAlgebra.abelian_of_le_center R _ _ (d.ker_truncationMap_succ_le_center ℒ k)

end TauCeti.PositiveDegrees
