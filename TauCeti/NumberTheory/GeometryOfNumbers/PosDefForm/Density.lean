/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum

/-!
# The packing radius and the density of a positive definite form

A positive definite form `A` of rank `n` is a lattice packing: in `FormSpace A`, where
`‖x‖² = xᵀAx`, the open balls of radius `ρ(A) = √(min A) / 2` about the points of `ℤⁿ` are
pairwise disjoint, and in positive rank `ρ(A)` is the largest radius with this property. The
*density* `Δ(A) = ω_n ρ(A)ⁿ / √(det A)`, with `ω_n` the volume `TauCeti.unitBallVolume n` of the
unit ball, is in positive rank the proportion of space covered by these balls, and the
*center density* `δ(A) = ρ(A)ⁿ / √(det A) = Δ(A) / ω_n` removes the factor `ω_n`. Since the
lattice `ℤⁿ` has covolume `√(det A)`, in positive rank the balls fill the fraction `Δ(A)` of every
fundamental domain of `ℤⁿ`, so `Δ(A) ≤ 1`.

The packing radius is multiplied by `√c` under the scaling `A ↦ c • A` and unchanged by the
action of `GL_n(ℤ)`; both densities are similarity invariants. Maximizing the density over forms
of a fixed rank is the lattice sphere packing problem.

The norm is never halved: `min A` is a squared length, so the packing radius carries an explicit
square root. In rank zero there is no nonzero lattice vector, `ρ = 0`, and both densities are `1`.

## Main definitions

* `TauCeti.PosDefForm.packingRadius`: the packing radius `ρ(A) = √(min A) / 2`.
* `TauCeti.PosDefForm.centerDensity`: the center density `δ(A) = ρ(A)ⁿ / √(det A)`.
* `TauCeti.PosDefForm.density`: the density `Δ(A) = ω_n δ(A)`.

## Main results

* `TauCeti.PosDefForm.pairwise_disjoint_ball_packingRadius`: the open balls of radius `ρ(A)`
  about the points of `ℤⁿ` are pairwise disjoint, and
  `TauCeti.PosDefForm.isGreatest_packingRadius`: in positive rank `ρ(A)` is the largest such
  radius.
* `TauCeti.PosDefForm.measureReal_iUnion_ball_packingRadius_inter_div`: in positive rank the
  packing balls fill the fraction `Δ(A)` of every fundamental domain of `ℤⁿ`.
* `TauCeti.PosDefForm.density_le_one`: `Δ(A) ≤ 1`.
* `TauCeti.PosDefForm.Similar.centerDensity_eq`, `TauCeti.PosDefForm.Similar.density_eq`: the
  densities are similarity invariants.
* `TauCeti.PosDefForm.density_one`: the form `xᵀx` has density `ω_n / 2ⁿ`, and
  `TauCeti.PosDefForm.density_fin_one`: every form of rank one has density `1`.

## Implementation notes

The fundamental-domain identity `volume_iUnion_ball_packingRadius_inter` follows Mathlib's proof
of Blichfeldt's principle `MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd`, through
`MeasureTheory.IsAddFundamentalDomain.measure_eq_tsum` and `MeasureTheory.measure_iUnion₀`.
As in that proof, `density_le_one` then only uses that the union of the pieces `ball v ρ ∩ F` is
contained in the fundamental domain `F`.

## References

* J. H. Conway, N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer, 1999,
  Ch. 1 §1.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, §1.1.
-/

public section

open Metric MeasureTheory
open scoped Function

namespace TauCeti

namespace PosDefForm

variable {n : ℕ} (A : PosDefForm n)

/-! ### The packing radius -/

/-- The packing radius `ρ(A) = √(min A) / 2`: half the least length of a nonzero vector of `ℤⁿ` in
`FormSpace A`. It is `0` in rank zero. -/
noncomputable def packingRadius : ℝ :=
  √A.minimum / 2

theorem packingRadius_def : A.packingRadius = √A.minimum / 2 :=
  (rfl)

theorem packingRadius_nonneg : 0 ≤ A.packingRadius := by
  rw [packingRadius_def]
  positivity

theorem packingRadius_pos [NeZero n] : 0 < A.packingRadius := by
  rw [packingRadius_def]
  have := A.minimum_pos
  positivity

theorem packingRadius_eq_zero_iff : A.packingRadius = 0 ↔ n = 0 := by
  rw [packingRadius_def, div_eq_zero_iff, Real.sqrt_eq_zero A.minimum_nonneg, minimum_eq_zero_iff]
  simp

@[simp]
theorem packingRadius_fin_zero (A : PosDefForm 0) : A.packingRadius = 0 :=
  A.packingRadius_eq_zero_iff.2 rfl

/-- The packing radius is invariant under the action of `GL_n(ℤ)`. -/
@[simp]
theorem packingRadius_actGL (U : GL (Fin n) ℤ) : (actGL U A).packingRadius = A.packingRadius := by
  simp [packingRadius_def]

/-- Scaling a form by `c > 0` multiplies its packing radius by `√c`. -/
@[simp]
theorem packingRadius_smulPos (c : ℝ) (hc : 0 < c) :
    (smulPos c hc A).packingRadius = √c * A.packingRadius := by
  rw [packingRadius_def, packingRadius_def, minimum_smulPos, Real.sqrt_mul hc.le, mul_div_assoc]

/-- The open balls of radius `ρ(A)` about the points of `ℤⁿ ⊆ FormSpace A` are pairwise
disjoint. -/
theorem pairwise_disjoint_ball_packingRadius :
    Pairwise (Disjoint on fun v : stdLattice A ↦ ball (v : FormSpace A) A.packingRadius) := by
  intro v w hvw
  refine ball_disjoint_ball ?_
  rw [← two_mul, packingRadius_def, mul_div_cancel₀ _ two_ne_zero, dist_eq_norm]
  exact A.sqrt_minimum_le_norm (sub_mem v.property w.property)
    (sub_ne_zero.2 (Subtype.coe_injective.ne hvw))

/-- **The packing radius is the largest radius of a lattice packing.** In positive rank, `ρ(A)` is
the greatest `r` for which the open balls of radius `r` about the points of `ℤⁿ ⊆ FormSpace A`
are pairwise disjoint. -/
theorem isGreatest_packingRadius [NeZero n] :
    IsGreatest {r : ℝ | Pairwise (Disjoint on fun v : stdLattice A ↦ ball (v : FormSpace A) r)}
      A.packingRadius := by
  refine ⟨A.pairwise_disjoint_ball_packingRadius, fun r hr ↦ le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨x, hx0, hx⟩ := A.exists_eval_eq_minimum
  set p := stdLatticeEquiv A x
  have hp0 : p ≠ 0 := (stdLatticeEquiv A).map_ne_zero_iff.2 hx0
  have hnorm : ‖(p : FormSpace A)‖ = 2 * A.packingRadius := by
    rw [packingRadius_def, mul_div_cancel₀ _ two_ne_zero, ← hx, ← norm_sq_stdLatticeEquiv,
      Real.sqrt_sq (norm_nonneg _)]
  have hhalf : 2⁻¹ * ‖(p : FormSpace A)‖ = A.packingRadius := by
    rw [hnorm]
    ring
  -- The midpoint of `0` and `p` lies at distance `ρ(A) < r` from both.
  refine Set.not_disjoint_iff.2 ⟨(2⁻¹ : ℝ) • (p : FormSpace A), ?_, ?_⟩ (hr hp0)
  · rw [mem_ball, dist_eq_norm, show (2⁻¹ : ℝ) • (p : FormSpace A) - p =
      (-2⁻¹ : ℝ) • (p : FormSpace A) by module, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num), hhalf]
    exact hlt
  · rw [mem_ball, Submodule.coe_zero, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num), hhalf]
    exact hlt

/-! ### Center density and density -/

/-- The center density `δ(A) = ρ(A)ⁿ / √(det A)`, the density divided by the volume `ω_n` of the
unit ball. It is `1` in rank zero. -/
noncomputable def centerDensity : ℝ :=
  A.packingRadius ^ n / √A.val.det

theorem centerDensity_def : A.centerDensity = A.packingRadius ^ n / √A.val.det :=
  (rfl)

theorem centerDensity_pos : 0 < A.centerDensity := by
  rw [centerDensity_def]
  refine div_pos ?_ (Real.sqrt_pos.2 A.prop.det_pos)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact pow_pos A.packingRadius_pos n

@[simp]
theorem centerDensity_fin_zero (A : PosDefForm 0) : A.centerDensity = 1 := by
  simp [centerDensity_def]

/-- The center density is invariant under the action of `GL_n(ℤ)`. -/
@[simp]
theorem centerDensity_actGL (U : GL (Fin n) ℤ) : (actGL U A).centerDensity = A.centerDensity := by
  simp [centerDensity_def]

/-- The center density is invariant under positive scaling. -/
@[simp]
theorem centerDensity_smulPos (c : ℝ) (hc : 0 < c) :
    (smulPos c hc A).centerDensity = A.centerDensity := by
  have hsqrt : √(c ^ n) = √c ^ n := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg c) n), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt hc.le]
  have hc' : √c ^ n ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 hc).ne'
  rw [centerDensity_def, centerDensity_def, packingRadius_smulPos, det_smulPos,
    Real.sqrt_mul (pow_nonneg hc.le n), hsqrt, mul_pow, mul_div_mul_left _ _ hc']

variable {A} in
/-- The center density is a similarity invariant. -/
theorem Similar.centerDensity_eq {B : PosDefForm n} (h : Similar A B) :
    A.centerDensity = B.centerDensity := by
  obtain ⟨c, hc, U, rfl⟩ := similar_def.1 h
  simp

/-- The density `Δ(A) = ω_n δ(A)` of the lattice packing of `A`: in positive rank, the proportion
of space covered by the packing balls (see `measureReal_iUnion_ball_packingRadius_inter_div`). It
is `1` in rank zero by convention. -/
noncomputable def density : ℝ :=
  (unitBallVolume n).toReal * A.centerDensity

theorem density_def : A.density = (unitBallVolume n).toReal * A.centerDensity :=
  (rfl)

theorem density_pos : 0 < A.density :=
  mul_pos (ENNReal.toReal_pos (unitBallVolume_ne_zero n) (unitBallVolume_ne_top n))
    A.centerDensity_pos

@[simp]
theorem density_fin_zero (A : PosDefForm 0) : A.density = 1 := by
  simp [density_def]

/-- The density is invariant under the action of `GL_n(ℤ)`. -/
@[simp]
theorem density_actGL (U : GL (Fin n) ℤ) : (actGL U A).density = A.density := by
  simp [density_def]

/-- The density is invariant under positive scaling. -/
@[simp]
theorem density_smulPos (c : ℝ) (hc : 0 < c) : (smulPos c hc A).density = A.density := by
  simp [density_def]

variable {A} in
/-- The density is a similarity invariant. -/
theorem Similar.density_eq {B : PosDefForm n} (h : Similar A B) : A.density = B.density := by
  rw [density_def, density_def, h.centerDensity_eq]

/-! ### The packing balls in a fundamental domain -/

/-- The packing balls meet a fundamental domain `F` of `ℤⁿ` in total volume that of one packing
ball. -/
theorem volume_iUnion_ball_packingRadius_inter {F : Set (FormSpace A)}
    (hF : IsAddFundamentalDomain (stdLattice A) F) :
    volume (⋃ v : stdLattice A, ball (v : FormSpace A) A.packingRadius ∩ F) =
      volume (ball (0 : FormSpace A) A.packingRadius) := by
  -- Mathlib provides these two instances for additive subgroups only; the action of the
  -- submodule `stdLattice A` is definitionally that of its additive subgroup.
  have : MeasurableVAdd (stdLattice A) (FormSpace A) :=
    inferInstanceAs (MeasurableVAdd (stdLattice A).toAddSubgroup (FormSpace A))
  have : VAddInvariantMeasure (stdLattice A) (FormSpace A) volume :=
    inferInstanceAs (VAddInvariantMeasure (stdLattice A).toAddSubgroup (FormSpace A) volume)
  rw [hF.measure_eq_tsum (ball 0 A.packingRadius), measure_iUnion₀]
  · refine tsum_congr fun v ↦ congrArg volume (congrArg (· ∩ F) ?_)
    ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, dist_eq_norm, neg_add_eq_sub]
  · exact (A.pairwise_disjoint_ball_packingRadius.mono fun _ _ h ↦
      h.mono Set.inter_subset_left Set.inter_subset_left).aedisjoint
  · exact fun _ ↦ measurableSet_ball.nullMeasurableSet.inter hF.nullMeasurableSet

/-- **The packing balls fill the fraction `Δ(A)` of a fundamental domain.** In positive rank, the
open balls of radius `ρ(A)` about the points of `ℤⁿ ⊆ FormSpace A` cover the proportion
`Δ(A)` of the volume of any fundamental domain `F` of `ℤⁿ`. -/
theorem measureReal_iUnion_ball_packingRadius_inter_div [NeZero n] {F : Set (FormSpace A)}
    (hF : IsAddFundamentalDomain (stdLattice A) F) :
    volume.real (⋃ v : stdLattice A, ball (v : FormSpace A) A.packingRadius ∩ F) /
      volume.real F = A.density := by
  -- The balls meet `F` in the volume `ω_n ρ(A)ⁿ` of one ball, and `F` has volume `√(det A)`.
  have hballs : volume.real (⋃ v : stdLattice A, ball (v : FormSpace A) A.packingRadius ∩ F) =
      (unitBallVolume n).toReal * A.packingRadius ^ n := by
    rw [measureReal_def, A.volume_iUnion_ball_packingRadius_inter hF,
      volume_ball_eq_unitBallVolume_mul _ A.packingRadius_pos, finrank_formSpace]
    simp [A.packingRadius_nonneg]
  rw [hballs, ← ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF, covolume_stdLattice,
    density_def, centerDensity_def, mul_div_assoc]

/-- **The density of a lattice packing is at most one.** -/
theorem density_le_one : A.density ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  have hF : IsAddFundamentalDomain (stdLattice A) (ZSpan.fundamentalDomain (stdBasis A)) := by
    rw [stdLattice_eq_span]
    exact ZSpan.isAddFundamentalDomain (stdBasis A) volume
  rw [← A.measureReal_iUnion_ball_packingRadius_inter_div hF]
  exact div_le_one_of_le₀ (measureReal_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne) measureReal_nonneg

/-! ### The standard form -/

/-- The form `xᵀx` of rank `n` has density `ω_n / 2ⁿ`: in positive rank its packing balls have
radius `1 / 2` and its lattice `ℤⁿ` has covolume `1`, and in rank zero both sides are `1`. -/
theorem density_one : density (⟨1, .one⟩ : PosDefForm n) = (unitBallVolume n).toReal / 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  simp [density_def, centerDensity_def, packingRadius_def, minimum_one, div_eq_mul_inv]

/-- Every form of rank one has density `1`, so `TauCeti.PosDefForm.density_le_one` is attained in
rank one (as in rank zero, `TauCeti.PosDefForm.density_fin_zero`). -/
theorem density_fin_one (A : PosDefForm 1) : A.density = 1 := by
  have ha : 0 < A.val 0 0 := A.prop.diag_pos
  have hA : A = smulPos (A.val 0 0) ha ⟨1, .one⟩ := Subtype.ext <| by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hA, density_smulPos, density_one]
  simp

end PosDefForm

end TauCeti
