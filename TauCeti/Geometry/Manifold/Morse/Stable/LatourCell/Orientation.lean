/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Coordinate
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
import TauCeti.Geometry.Manifold.Morse.Stable.OneDimensional

/-!
# Integral orientations of the Latour cells of index one

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and `𝔬 : TauCeti.MorseOrientation f X` orientations of the unstable manifolds.
Record broken half-trajectories on countably many levels `c i` that avoid the critical values and
are dense between them. The Latour cell `Ū(x)` of a critical point `x`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), the compactified unstable manifold, has the
faces `L(x, z) × Ū(z)`, the images of the composition maps
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`). Integral representing cell chain systems
on the Latour cells (in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_boundaryOrientation`) ask for
orientations `τ` of the unbroken half-trajectories satisfying a face relation: along each face, the
product of the orientation of `L(x, z)` and of `τ z` is the boundary orientation of `τ x`. This
file constructs such an orientation for the cells of index `1`.

Let `x` have index `1`. Its unstable manifold `W^u(x)` is `x` together with two trajectories, each
ending at a critical point of index `0`, so `Ū(x)` is an arc: the trivial half-trajectory at `x`,
the unbroken half-trajectories along the two trajectories, and their two ends, the half-trajectories
`u ⋆ z` that follow a trajectory `u` from `x` to `z` and stop at `z`. The result is
`IsMorseSmale.exists_homologicalOrientation_coe_boundary_apply_morseLatourCellComp_eq`: the
unbroken half-trajectories carry an orientation whose boundary orientation at `u ⋆ z` is
`ε(u) δ(z)` times the class of the point, where `ε(u)` is the sign of `u` for `𝔬`
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign`) and `δ(z)` the augmentation sign of `z`
(`TauCeti.MorseOrientation.augmentationSign`). The cross product of the class of a rigid trajectory
`u`, signed by `ε(u)` as in the orientation of `L(x, z)` by the signs of its rigid trajectories
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.rigidTrajectoryOrientation`), with the class of the
point `Ū(z)`, signed by `δ(z)`, is `ε(u) δ(z)` times the class of the pair; so this boundary
orientation is the one the face relation asks for along the faces `L(x, z) × Ū(z)`.

**The side of a point.** On the line `V` of coordinates of negative weight of a Morse chart at `x`
in which `X` is linear, choose a vector `v` giving the orientation `𝔬`. At a point `y ≠ x` of
`W^u(x)` the unstable frame sends `v` to a nonzero multiple of the velocity `X y`, so the derivative
of `f` along it does not vanish
(`IsAdaptedPseudoGradient.mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one`). Its sign,
the side of `y`, is locally constant along `W^u(x)`
(`IsAdaptedPseudoGradient.eventually_sign_mvfderiv_unstableFrame_eq`), points with the same side
lie on one trajectory (`IsAdaptedPseudoGradient.mem_orbit_of_sign_mvfderiv_unstableFrame_eq`), and
the side of a point of a trajectory into a critical point of index `0` is the sign of that
trajectory, measured against the positive orientation of the point
(`IsAdaptedPseudoGradient.trajectorySign_eq_signBasis_mul_sign`).

**A coordinate on the arc.** Read every half-trajectory on a level `c j₀` above the ends of the two
trajectories, and give it the drop `f (end) - f x` of `f` along it, with the side of its record on
`c j₀` as sign. This real function on `Ū(x)` is continuous, since the side is locally constant
away from the trivial half-trajectory and the drop tends to `0` at it, and injective, since the side
tells the trajectory and the drop the end. So it orients the arc
(`TauCeti.IsOrientingCoordinates`), and the induced orientation of the unbroken half-trajectories
(`TauCeti.IsOrientingCoordinates.homologicalOrientation`) has boundary orientation `+1` at the end
where the coordinate is smallest and `-1` where it is largest. At `u ⋆ z` the coordinate is
`ε(u) δ(z) (f z - f x)`: on the side of sign `1` it is the smallest value, and on the side of sign
`-1` the largest, so the boundary orientation is `ε(u) δ(z)` there.

## Main results

* `IsMorseSmale.exists_homologicalOrientation_coe_boundary_apply_morseLatourCellComp_eq`: the
  unbroken half-trajectories of an index-one Latour cell carry an orientation whose boundary
  orientation at `u ⋆ z` is `ε(u) δ(z)`.

In the namespace `TauCeti.IsAdaptedPseudoGradient`, for a critical point `x` of index `1`:

* `mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one`: `f` changes along the unstable
  frame at every point of `W^u(x)` other than `x`.
* `mem_orbit_of_sign_mvfderiv_unstableFrame_eq`: points of `W^u(x)` on the same side lie on one
  trajectory.
* `trajectorySign_eq_signBasis_mul_sign`: the side of a trajectory into a critical point of index
  `0` is its sign.
* `eventually_sign_mvfderiv_unstableFrame_eq`: the side is locally constant along `W^u(x)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells,
  the orientations of the trajectory spaces and of the unstable manifolds, and the representing
  chain systems).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations, and the boundary of the compactified
  unstable manifold of a critical point of index `1`).
-/

public section

noncomputable section

open Set Filter Topology Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### The side of a point of a one-dimensional unstable manifold -/

section Side

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {x : M} {φ : MorseChart E f x}
  (hφ : ∀ y ∈ φ.toChart.source,
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  (hf : IsMorse 𝓘(ℝ, E) f) (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)
include hφ hf hx

/-- On a one-dimensional unstable manifold, the unstable frame at a point `y ≠ x` sends every
nonzero vector `v` of the line of coordinates of negative weight to a nonzero multiple of the
velocity `X y`: `v = κ a` for the vector `a` that the frame sends to `X y`, and `κ ≠ 0`. -/
private theorem exists_smul_eq_and_unstableFrame_eq {y : M} (hy : y ∈ hX.flow.unstableSet x)
    (hyx : y ≠ x) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0) :
    ∃ T ∈ hX.linearBackwardTimes φ y, ∃ κ : ℝ, κ ≠ 0 ∧
      κ • (Real.exp T • φ.negativeCoord (φ.toChart (hX.flow (-T) y))) = v ∧
      hX.unstableFrame φ y (Real.exp T • φ.negativeCoord (φ.toChart (hX.flow (-T) y))) = X y := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearBackwardTimes hφ hf hy).exists
  have ha := unstableFrame_exp_smul_negativeCoord hφ hf hy hT
  have hXy : X y ≠ 0 := hX.ne_zero_of_mfderiv_ne_zero fun h₀ ↦
    hyx (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hy)
  have ha0 : Real.exp T • φ.negativeCoord (φ.toChart (hX.flow (-T) y)) ≠ 0 := fun h₀ ↦
    hXy (by rw [← ha, h₀, map_zero])
  obtain ⟨κ, hκ⟩ := exists_smul_eq_of_finrank_eq_one (φ.finrank_negativeWeight_fun.trans hx) ha0 v
  exact ⟨T, hT, κ, fun h₀ ↦ hv (by rw [← hκ, h₀, zero_smul]), hκ, ha⟩

/-- **The frame sees `f` change at every point of a one-dimensional unstable manifold** other than
`x`: the derivative of `f` along the frame of a nonzero vector `v` does not vanish there. -/
theorem mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one {y : M}
    (hy : y ∈ hX.flow.unstableSet x) (hyx : y ≠ x) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0) :
    mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y v) ≠ 0 := by
  obtain ⟨T, -, κ, hκ, hv', ha⟩ := exists_smul_eq_and_unstableFrame_eq hφ hf hx hy hyx hv
  have hdf := hX.mvfderiv_apply_lt_zero y fun h₀ ↦
    hyx (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hy)
  rw [← hv', map_smul, ha, map_smul, smul_eq_mul]
  exact mul_ne_zero hκ hdf.ne

/-- **Points on the same side of `x` lie on one trajectory.** On a one-dimensional unstable
manifold, if `f` changes with the same sign along the frame of a nonzero vector `v` at two points
`y₁, y₂ ≠ x`, then `y₂` lies on the orbit of `y₁`: the frame sends positive multiples of one
direction of the line to the two velocities. -/
theorem mem_orbit_of_sign_mvfderiv_unstableFrame_eq {y₁ y₂ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet x) (hy₂ : y₂ ∈ hX.flow.unstableSet x) (hy₁x : y₁ ≠ x)
    (hy₂x : y₂ ≠ x) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0)
    (hs : SignType.sign (mvfderiv 𝓘(ℝ, E) f y₁ (hX.unstableFrame φ y₁ v)) =
      SignType.sign (mvfderiv 𝓘(ℝ, E) f y₂ (hX.unstableFrame φ y₂ v))) :
    y₂ ∈ hX.flow.orbit y₁ := by
  obtain ⟨T₁, hT₁, κ₁, hκ₁, hv₁, ha₁⟩ := exists_smul_eq_and_unstableFrame_eq hφ hf hx hy₁ hy₁x hv
  obtain ⟨T₂, hT₂, κ₂, hκ₂, hv₂, ha₂⟩ := exists_smul_eq_and_unstableFrame_eq hφ hf hx hy₂ hy₂x hv
  have hdf₁ := hX.mvfderiv_apply_lt_zero y₁ fun h₀ ↦
    hy₁x (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hy₁)
  have hdf₂ := hX.mvfderiv_apply_lt_zero y₂ fun h₀ ↦
    hy₂x (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hy₂)
  have e₁ : mvfderiv 𝓘(ℝ, E) f y₁ (hX.unstableFrame φ y₁ v) =
      κ₁ * mvfderiv 𝓘(ℝ, E) f y₁ (X y₁) := by
    rw [← hv₁, map_smul, ha₁, map_smul, smul_eq_mul]
  have e₂ : mvfderiv 𝓘(ℝ, E) f y₂ (hX.unstableFrame φ y₂ v) =
      κ₂ * mvfderiv 𝓘(ℝ, E) f y₂ (X y₂) := by
    rw [← hv₂, map_smul, ha₂, map_smul, smul_eq_mul]
  rw [e₁, e₂] at hs
  -- The derivatives of `f` along the velocities are negative, so `κ₁` and `κ₂` have one sign.
  have hκ : 0 < κ₁ / κ₂ := by
    rw [sign_mul, sign_mul, (sign_eq_neg_one_iff).2 hdf₁, (sign_eq_neg_one_iff).2 hdf₂,
      mul_neg_one, mul_neg_one, neg_inj] at hs
    rcases hκ₁.lt_or_gt with h₁ | h₁ <;> rcases hκ₂.lt_or_gt with h₂ | h₂
    · exact div_pos_of_neg_of_neg h₁ h₂
    · rw [(sign_eq_neg_one_iff).2 h₁, (sign_eq_one_iff).2 h₂] at hs
      exact absurd hs (by decide)
    · rw [(sign_eq_one_iff).2 h₁, (sign_eq_neg_one_iff).2 h₂] at hs
      exact absurd hs (by decide)
    · exact div_pos h₁ h₂
  refine hX.flow.mem_orbit_iff.2 ⟨_, flow_log_eq_of_exp_smul_negativeCoord_eq hφ hf hy₁ hy₂ hT₁ hT₂
    hκ ?_⟩
  rw [div_eq_inv_mul, ← smul_smul, hv₁, ← hv₂, smul_smul, inv_mul_cancel₀ hκ₂, one_smul]

/-- **The side of a trajectory is its sign.** On a one-dimensional unstable manifold, the sign of
a trajectory from `x` to a critical point `q` of index `0` through `y ≠ x`, measured against an
orientation `op` of the line of coordinates of negative weight and the positive orientation of the
point `W^u(q)`, is the sign of `op` relative to a basis `C` of that line times the sign of the
derivative of `f` along the frame of its vector. -/
theorem trajectorySign_eq_signBasis_mul_sign {q : M} {φq : MorseChart E f q}
    (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0)
    (hxq : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (op : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (C : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) ℝ ({i // φ.weight i < 0} → ℝ))
    (j : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) {y : M} (hy : y ∈ hX.flow.unstableSet x)
    (hyx : y ≠ x) :
    hX.trajectorySign φ φq op
        (Module.finBasisOfFinrankEq ℝ _ φq.finrank_negativeWeight_fun).orientation hxq y =
      (op.signBasis C : ℤ) * (SignType.sign (mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y (C j))) :
        ℤ) := by
  have : Subsingleton (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) := by rw [hx]; infer_instance
  have hD := mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one hφ hf hx hy hyx
    (C.ne_zero j)
  rcases hD.lt_or_gt with hneg | hpos
  · -- Along `-C j` the function `f` increases, and the basis `-C` has the opposite orientation.
    set C' := C.unitsSMul fun _ ↦ (-1 : ℝˣ) with hC'
    have hC'j (j' : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) : C' j' = -C j := by
      rw [hC', Module.Basis.unitsSMul_apply, Subsingleton.elim j' j, Units.smul_def,
        Units.val_neg, Units.val_one, neg_one_smul]
    have hor : C'.orientation = -C.orientation := by
      rw [hC', Module.Basis.orientation_unitsSMul]
      refine Module.Ray.units_smul_of_neg _ ?_ _
      rw [Units.val_inv_eq_inv_val, Units.coe_prod, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hx, pow_one, Units.val_neg, Units.val_one]
      norm_num
    rw [trajectorySign_eq_signBasis hq hxq op C' fun j' ↦ by
        rw [hC'j, map_neg, map_neg]; linarith,
      Orientation.signBasis_eq_neg_of_orientation_eq_neg op C C' hor, (sign_eq_neg_one_iff).2 hneg]
    simp
  · rw [trajectorySign_eq_signBasis hq hxq op C fun j' ↦ by rwa [Subsingleton.elim j' j],
      (sign_eq_one_iff).2 hpos]
    simp

/-- **The side is locally constant along the unstable manifold.** Near a point `y₀ ≠ x` of a
one-dimensional unstable manifold, the derivative of `f` along the frame of a nonzero vector keeps
its sign on `W^u(x)`. -/
theorem eventually_sign_mvfderiv_unstableFrame_eq {y₀ : M} (hy₀ : y₀ ∈ hX.flow.unstableSet x)
    (hy₀x : y₀ ≠ x) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0) :
    ∀ᶠ y in 𝓝[hX.flow.unstableSet x] y₀,
      SignType.sign (mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y v)) =
        SignType.sign (mvfderiv 𝓘(ℝ, E) f y₀ (hX.unstableFrame φ y₀ v)) := by
  have hcont : ContinuousWithinAt (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y v))
      (hX.flow.unstableSet x) y₀ :=
    ((hX.continuousWithinAt_mvfderiv_comp_unstableFrame hφ hf
      (hf.contMDiff.contMDiffAt.of_le (by norm_cast)) hy₀).clm_apply continuousWithinAt_const)
  rcases (mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one hφ hf hx hy₀ hy₀x hv
    ).lt_or_gt with hneg | hpos
  · filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with y hy
    rw [(sign_eq_neg_one_iff).2 hy, (sign_eq_neg_one_iff).2 hneg]
  · filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with y hy
    rw [(sign_eq_one_iff).2 hy, (sign_eq_one_iff).2 hpos]

end Side

/-! ### The records of an index-one Latour cell on a high level -/

namespace IsMorseSmale

section Cell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)

include hf hx in
/-- **A level above the ends of the two trajectories.** If `x` has index `1` and the levels of `c`
are dense below `f x`, some level `c j₀ < f x` lies above the critical point at which every
trajectory leaving `x` ends. -/
private theorem exists_level_lt_of_manifoldMorseIndex_eq_one
    (hdense : ∀ z : criticalPoints 𝓘(ℝ, E) f, Ioo (f z) (f x) ⊆ closure (range c)) :
    ∃ j₀ : c ⁻¹' Iio (f x), ∀ z p : M, p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z →
      p ≠ x → f z < c j₀ := by
  have hx₀ := mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property
  obtain ⟨y₁, y₂, h₁, h₂, -, hW⟩ := hX.exists_unstableSet_eq_insert_union_orbit hf hx₀ hx
  -- Each trajectory leaving `x` ends at a critical point below `f x`.
  have hend (y : M) (hy : y ∈ hX.flow.unstableSet x) (hyx : y ≠ x) :
      ∃ z : criticalPoints 𝓘(ℝ, E) f, y ∈ hX.flow.stableSet z ∧ f z < f x := by
    obtain ⟨z, hz, hyz⟩ := hX.exists_mem_stableSet y
    have hyz' : y ≠ z := fun he ↦ hyx (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero (he ▸ hz) hy)
    refine ⟨⟨z, mem_criticalPoints_iff_mfderiv_eq_zero.2 hz⟩, hyz, ?_⟩
    have hb := hX.isBottAdaptedPseudoGradient_flow
    exact (hX.isBottAdaptedPseudoGradient.lt_apply_of_mem_stableSet_of_ne (hb ▸ hyz) hyz').trans
      (hX.isBottAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_of_ne (hb ▸ hy) hyx)
  have hmem (y : M) (hy : y ∈ hX.flow.orbit y₁ ∪ hX.flow.orbit y₂) :
      y ∈ hX.flow.unstableSet x := by rw [hW]; exact Or.inr hy
  obtain ⟨z₁, hz₁, hlt₁⟩ := hend y₁ (hmem _ (Or.inl (Flow.mem_orbit_self _ _))) h₁
  obtain ⟨z₂, hz₂, hlt₂⟩ := hend y₂ (hmem _ (Or.inr (Flow.mem_orbit_self _ _))) h₂
  -- A level between the higher of the two ends and `f x`.
  obtain ⟨zm, hzm₁, hzm₂, hzm⟩ : ∃ zm : criticalPoints 𝓘(ℝ, E) f, f z₁ ≤ f zm ∧ f z₂ ≤ f zm ∧
      f zm < f x := by
    rcases le_total (f z₁) (f z₂) with h' | h'
    · exact ⟨z₂, h', le_rfl, hlt₂⟩
    · exact ⟨z₁, le_rfl, h', hlt₁⟩
  obtain ⟨_, ⟨hlo, hhi⟩, i, rfl⟩ := mem_closure_iff.1
    (hdense zm ⟨left_lt_add_div_two.2 hzm, add_div_two_lt_right.2 hzm⟩) _ isOpen_Ioo
      ⟨left_lt_add_div_two.2 hzm, add_div_two_lt_right.2 hzm⟩
  refine ⟨⟨i, hhi⟩, fun z p hp hpx ↦ ?_⟩
  -- The trajectory through `p` is one of the two, so it ends at `z₁` or `z₂`.
  have hpW := hp.1
  rw [hW] at hpW
  rcases (mem_insert_iff.1 hpW).resolve_left hpx with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · obtain rfl : z = z₁ := by
      by_contra hne
      exact disjoint_left.1 (Flow.disjoint_stableSet hne) ((Flow.apply_mem_stableSet_iff _ t).1
        hp.2) hz₁
    exact hzm₁.trans_lt hlo
  · obtain rfl : z = z₂ := by
      by_contra hne
      exact disjoint_left.1 (Flow.disjoint_stableSet hne) ((Flow.apply_mem_stableSet_iff _ t).1
        hp.2) hz₂
    exact hzm₂.trans_lt hlo

variable {j₀ : c ⁻¹' Iio (f x)}
  (hj₀ : ∀ z p : M, p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z → p ≠ x → f z < c j₀)

include h hf hc hx hj₀ in
/-- **The records of an index-one Latour cell.** Let `x` have index `1` and `c j₀` lie above the
ends of the trajectories leaving `x`. A point of the Latour cell of `x` is the trivial
half-trajectory, or it follows the trajectory of a point `p ≠ x` of `W^u(x)`, whose point on the
level `c j₀` is its record there: either unbroken and ending at `p`, or stopped at the critical
point `z` where that trajectory ends, with records the level points of `p` above `f z`. -/
private theorem eq_base_or_exists_of_manifoldMorseIndex_eq_one (r : hX.morseLatourCell c x) :
    r = hX.morseLatourCellBase c x ∨
      ∃ p, p ∈ hX.flow.unstableSet x ∧ p ≠ x ∧
        (r : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ∈ hX.flow.orbit p ∧
        ((r ∉ hX.morseLatourCellBoundary c x ∧ (r : M × (c ⁻¹' Iio (f x) → M)).1 = p) ∨
          ∃ z : criticalPoints 𝓘(ℝ, E) f, p ∈ hX.flow.stableSet z ∧
            (r : M × (c ⁻¹' Iio (f x) → M)).1 = z ∧
            ∀ i : c ⁻¹' Iio (f x), (r : M × (c ⁻¹' Iio (f x) → M)).2 i =
              if f z < c i then hX.levelPoint (c i) p else (z : M)) := by
  by_cases hr : r ∈ hX.morseLatourCellBoundary c x
  · -- A boundary point stops at the end `z` of the trajectory of some `p`.
    obtain ⟨z, p, -, hxz, hp, hr'⟩ :=
      h.exists_eq_of_mem_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hx hr
    have hpx : p ≠ x := fun he ↦ hxz (Flow.eq_of_mem_stableSet
      (fun t ↦ hX.flow_apply_of_mfderiv_eq_zero
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property) t) (he ▸ hp.2))
    refine Or.inr ⟨p, hp.1, hpx, ?_, Or.inr ⟨z, hp.2, by rw [hr'], fun i ↦ by rw [hr']⟩⟩
    rw [hr']
    dsimp only
    rw [ite_eq_left (hj₀ z p hp hpx), levelPoint_def]
    exact Flow.mem_orbit _ _ _
  · have hp := hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hr
    have hrec := hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hr
    by_cases hpx : (r : M × (c ⁻¹' Iio (f x) → M)).1 = x
    · -- An unbroken half-trajectory ending at `x` is the trivial one.
      refine Or.inl (Subtype.ext ?_)
      rw [coe_morseLatourCellBase]
      refine Prod.ext hpx (funext fun i ↦ ?_)
      rw [hrec, hpx, hX.upperLevelPoint_of_le i.property.le]
    refine Or.inr ⟨_, hp, hpx, ?_, Or.inl ⟨hr, rfl⟩⟩
    obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow (c j₀) (r : M × (c ⁻¹' Iio (f x) → M)).1
    rw [hrec, ht]
    exact Flow.mem_orbit _ _ _

include h hf hc hx hj₀ in
/-- The record on the level `c j₀` of every point of an index-one Latour cell lies on `W^u(x)`, and
away from `x` unless the point is the trivial half-trajectory, in which case it ends at `x`; the
other points end strictly below `x`. -/
private theorem apply_mem_unstableSet_and_of_manifoldMorseIndex_eq_one
    (r : hX.morseLatourCell c x) :
    (r : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ∈ hX.flow.unstableSet x ∧
      (r = hX.morseLatourCellBase c x ∨
        ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ≠ x ∧
          f (r : M × (c ⁻¹' Iio (f x) → M)).1 < f x)) := by
  have hb := hX.isBottAdaptedPseudoGradient_flow
  rcases eq_base_or_exists_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r with
    rfl | ⟨p, hp, hpx, hpo, hr⟩
  · rw [coe_morseLatourCellBase]
    exact ⟨hX.mem_unstableSet_self x.property, Or.inl rfl⟩
  obtain ⟨t, ht⟩ := hX.flow.mem_orbit_iff.1 hpo
  refine ⟨ht ▸ (Flow.apply_mem_unstableSet_iff _ t).2 hp, Or.inr ⟨fun he ↦ hpx ?_, ?_⟩⟩
  · -- The orbit of `p ≠ x` avoids the rest point `x`.
    have he' := congrArg (hX.flow (-t)) (ht.trans he)
    rwa [Flow.map_neg_apply_map, hX.flow_apply_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)] at he'
  have hpf := hX.isBottAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_of_ne (hb ▸ hp) hpx
  rcases hr with ⟨-, hr⟩ | ⟨z, hpz, hr, -⟩
  · rwa [hr]
  · rw [hr]
    refine lt_trans ?_ hpf
    refine hX.isBottAdaptedPseudoGradient.lt_apply_of_mem_stableSet_of_ne (hb ▸ hpz) fun he ↦ ?_
    exact hpx (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 (he ▸ z.property)) hp)

variable (hX c) in
/-- **A coordinate on an index-one Latour cell.** The signed drop of `f` from `x` to the end of a
half-trajectory, with the sign of the derivative of `f` along the frame of `v` at its record on
the level `c j₀`, which tells on which side of `x` the half-trajectory leaves. -/
private noncomputable def latourCellCoord (φ : MorseChart E f x) (j₀ : c ⁻¹' Iio (f x))
    (v : {i // φ.weight i < 0} → ℝ) (r : hX.morseLatourCell c x) : ℝ :=
  (SignType.sign (mvfderiv 𝓘(ℝ, E) f ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
      (hX.unstableFrame φ ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀) v)) : ℝ) *
    (f (r : M × (c ⁻¹' Iio (f x) → M)).1 - f x)

variable {φ : MorseChart E f x}
  (hφ : ∀ y ∈ φ.toChart.source,
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0)

include h hf hc hx hj₀ hφ hv in
/-- The coordinate of an index-one Latour cell is continuous: near a half-trajectory leaving `x`
the side is locally constant, and near the trivial one the drop of `f` tends to `0`. -/
private theorem continuous_latourCellCoord : Continuous (latourCellCoord hX c φ j₀ v) := by
  have hw : Continuous fun r : hX.morseLatourCell c x ↦ (r : M × (c ⁻¹' Iio (f x) → M)).2 j₀ :=
    (continuous_apply j₀).comp (continuous_snd.comp continuous_subtypeVal)
  have hd : Continuous fun r : hX.morseLatourCell c x ↦
      f (r : M × (c ⁻¹' Iio (f x) → M)).1 - f x :=
    ((hf.contMDiff.continuous.comp continuous_fst).comp continuous_subtypeVal).sub continuous_const
  refine continuous_iff_continuousAt.2 fun r ↦ ?_
  obtain ⟨-, hrb | ⟨hr₀, -⟩⟩ :=
    apply_mem_unstableSet_and_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r
  · have hr : (r : M × (c ⁻¹' Iio (f x) → M)).1 = x := by rw [hrb, coe_morseLatourCellBase]
    -- At the trivial half-trajectory the coordinate vanishes, and the bounded sign times the
    -- vanishing drop tends to `0`.
    have hd0 : Tendsto (fun r : hX.morseLatourCell c x ↦
        f (r : M × (c ⁻¹' Iio (f x) → M)).1 - f x) (𝓝 r) (𝓝 0) := by
      simpa [ContinuousAt, hr] using hd.continuousAt (x := r)
    rw [ContinuousAt, show latourCellCoord hX c φ j₀ v r = 0 by
      rw [latourCellCoord, hr, sub_self, mul_zero]]
    refine Filter.isBoundedUnder_le_mul_tendsto_zero (Filter.isBoundedUnder_of ⟨1, fun r' ↦ ?_⟩)
      hd0
    rw [Function.comp_apply]
    rcases lt_trichotomy (mvfderiv 𝓘(ℝ, E) f ((r' : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
      (hX.unstableFrame φ ((r' : M × (c ⁻¹' Iio (f x) → M)).2 j₀) v)) 0 with h' | h' | h' <;>
      simp [h']
  · -- Away from it, the side is locally constant along `W^u(x)`.
    have hmem := (apply_mem_unstableSet_and_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r).1
    have hev := (eventually_sign_mvfderiv_unstableFrame_eq hφ hf hx hmem hr₀ hv).filter_mono
      (tendsto_nhdsWithin_iff.2 ⟨hw.continuousAt, Filter.Eventually.of_forall fun r' ↦
        (apply_mem_unstableSet_and_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r').1⟩)
    refine (((continuous_const (y := (SignType.sign (mvfderiv 𝓘(ℝ, E) f
      ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀) (hX.unstableFrame φ
        ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀) v)) : ℝ))).mul hd).continuousAt).congr ?_
    filter_upwards [hev] with r' hr'
    rw [mem_preimage, mem_ofPred_eq] at hr'
    rw [latourCellCoord, hr', Pi.mul_apply]

/-- **Half-trajectories along one trajectory are told apart by their ends.** Two points of an
index-one Latour cell following trajectories of points `p` and `p'` of one orbit, and ending at the
same level of `f`, are equal. -/
private theorem eq_of_mem_orbit_of_apply_eq {r r' : hX.morseLatourCell c x} {p p' : M}
    (hp : p ∈ hX.flow.unstableSet x) (hpx : p ≠ x) (hp'x : p' ≠ x)
    (hr : (r ∉ hX.morseLatourCellBoundary c x ∧ (r : M × (c ⁻¹' Iio (f x) → M)).1 = p) ∨
      ∃ z : criticalPoints 𝓘(ℝ, E) f, p ∈ hX.flow.stableSet z ∧
        (r : M × (c ⁻¹' Iio (f x) → M)).1 = z ∧ ∀ i : c ⁻¹' Iio (f x),
          (r : M × (c ⁻¹' Iio (f x) → M)).2 i =
            if f z < c i then hX.levelPoint (c i) p else (z : M))
    (hr' : (r' ∉ hX.morseLatourCellBoundary c x ∧ (r' : M × (c ⁻¹' Iio (f x) → M)).1 = p') ∨
      ∃ z : criticalPoints 𝓘(ℝ, E) f, p' ∈ hX.flow.stableSet z ∧
        (r' : M × (c ⁻¹' Iio (f x) → M)).1 = z ∧ ∀ i : c ⁻¹' Iio (f x),
          (r' : M × (c ⁻¹' Iio (f x) → M)).2 i =
            if f z < c i then hX.levelPoint (c i) p' else (z : M))
    {t : ℝ} (ht : hX.flow t p = p')
    (hf' : f (r : M × (c ⁻¹' Iio (f x) → M)).1 = f (r' : M × (c ⁻¹' Iio (f x) → M)).1) :
    r = r' := by
  have hb := hX.isBottAdaptedPseudoGradient_flow
  have hx₀ := mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property
  have hp' : p' ∈ hX.flow.unstableSet x := ht ▸ (Flow.apply_mem_unstableSet_iff _ t).2 hp
  -- A point of the orbit of `p` other than the end lies strictly above the end.
  have hlt {z : M} (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0) {q : M} (hq : q ∈ hX.flow.unstableSet x)
      (hqx : q ≠ x) (hqz : q ∈ hX.flow.stableSet z) : f z < f q :=
    hX.isBottAdaptedPseudoGradient.lt_apply_of_mem_stableSet_of_ne (hb ▸ hqz) fun he ↦
      hqx (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero (he ▸ hz) hq)
  rcases hr with ⟨hrb, hr1⟩ | ⟨z, hpz, hr1, hr2⟩ <;>
    rcases hr' with ⟨hrb', hr1'⟩ | ⟨z', hpz', hr1', hr2'⟩
  · -- Two unbroken half-trajectories: one end flows to the other within one level, so they agree.
    rw [hr1, hr1', ← ht] at hf'
    have hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p ≠ 0 := fun h₀ ↦
      hpx (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hp)
    obtain rfl : t = 0 := ((hX.strictAnti_flow_of_mfderiv_ne_zero hreg).injective
      (by rw [Flow.map_zero_apply]; exact hf'.symm))
    rw [Flow.map_zero_apply] at ht
    subst ht
    refine Subtype.ext (Prod.ext (hr1.trans hr1'.symm) (funext fun i ↦ ?_))
    rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hrb,
      hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hrb', hr1, hr1']
  · rw [hr1, hr1'] at hf'
    exact absurd hf' (hlt (mem_criticalPoints_iff_mfderiv_eq_zero.1 z'.property) hp hpx
      (by rw [← ht] at hpz'; exact (Flow.apply_mem_stableSet_iff _ t).1 hpz')).ne'
  · rw [hr1, hr1'] at hf'
    exact absurd hf'.symm (hlt (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property) hp' hp'x
      (ht ▸ (Flow.apply_mem_stableSet_iff _ t).2 hpz)).ne'
  · -- Two stopped half-trajectories along one trajectory stop at its end, with its level points.
    obtain rfl : z = z' := Subtype.ext <| by
      by_contra hne
      exact disjoint_left.1 (Flow.disjoint_stableSet hne)
        (ht ▸ (Flow.apply_mem_stableSet_iff _ t).2 hpz) hpz'
    have hxz : (x : M) ≠ z := fun he ↦ hpx (hX.eq_of_mem_unstableSet_inter_stableSet
      ⟨hp, he ▸ hpz⟩)
    refine Subtype.ext (Prod.ext (hr1.trans hr1'.symm) (funext fun i ↦ ?_))
    rw [hr2, hr2']
    split_ifs with hzi
    · obtain ⟨s, hs, -⟩ := hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet ⟨hp, hpz⟩
        hzi i.property
      rw [← ht, hX.levelPoint_flow hxz ⟨hp, hpz⟩ ⟨s, hs⟩]
    · rfl

include h hf hc hx hj₀ hφ hv in
/-- **The coordinate of an index-one Latour cell is injective.** It vanishes only at the trivial
half-trajectory; elsewhere its sign tells the side of `x`, hence the trajectory, and its absolute
value the level of the end, hence the half-trajectory. -/
private theorem injective_latourCellCoord :
    Function.Injective (latourCellCoord hX c φ j₀ v) := by
  have hfacts := apply_mem_unstableSet_and_of_manifoldMorseIndex_eq_one h hf hc hx hj₀
  -- Away from the trivial half-trajectory the side is nonzero and the drop negative.
  have hne (r : hX.morseLatourCell c x) (hr : r ≠ hX.morseLatourCellBase c x) :
      SignType.sign (mvfderiv 𝓘(ℝ, E) f ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
        (hX.unstableFrame φ ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀) v)) ≠ 0 ∧
      f (r : M × (c ⁻¹' Iio (f x) → M)).1 - f x < 0 := by
    obtain ⟨hmem, hr' | ⟨hr₀, hlt⟩⟩ := hfacts r
    · exact absurd hr' hr
    exact ⟨sign_ne_zero.2 (mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one hφ hf hx
      hmem hr₀ hv), sub_neg.2 hlt⟩
  have hcast {a : ℝ} (ha : SignType.sign a ≠ 0) : (SignType.sign a : ℝ) ≠ 0 := by
    rcases (sign_ne_zero.1 ha).lt_or_gt with h' | h' <;> simp [h']
  have hbase : latourCellCoord hX c φ j₀ v (hX.morseLatourCellBase c x) = 0 := by
    rw [latourCellCoord, coe_morseLatourCellBase, sub_self, mul_zero]
  intro r r' he
  by_cases hr : r = hX.morseLatourCellBase c x <;> by_cases hr' : r' = hX.morseLatourCellBase c x
  · rw [hr, hr']
  · rw [hr, hbase, latourCellCoord] at he
    exact absurd he.symm (mul_ne_zero (hcast (hne r' hr').1) (hne r' hr').2.ne)
  · rw [hr', hbase, latourCellCoord] at he
    exact absurd he (mul_ne_zero (hcast (hne r hr).1) (hne r hr).2.ne)
  -- A nonzero sign times a negative number determines both.
  have hsign {σ σ' : SignType} {d d' : ℝ} (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) (hd : d < 0) (hd' : d' < 0)
      (h : (σ : ℝ) * d = σ' * d') : σ = σ' ∧ d = d' := by
    clear hne hfacts hbase hcast he
    rcases σ with _ | _ | _ <;> rcases σ' with _ | _ | _ <;>
      simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one,
        SignType.coe_neg_one, SignType.coe_one, neg_one_mul, one_mul, neg_inj, ne_eq,
        not_true_eq_false] at hσ hσ' h ⊢ <;>
      first | exact ⟨trivial, h⟩ | linarith
  obtain ⟨hσ, hd⟩ := hsign (hne r hr).1 (hne r' hr').1 (hne r hr).2 (hne r' hr').2 he
  obtain ⟨hmem, -⟩ := hfacts r
  obtain ⟨hmem', -⟩ := hfacts r'
  have hr₀ := ((hfacts r).2.resolve_left hr).1
  have hr₀' := ((hfacts r').2.resolve_left hr').1
  -- The same side means the same trajectory.
  have ho := mem_orbit_of_sign_mvfderiv_unstableFrame_eq hφ hf hx hmem hmem' hr₀ hr₀' hv hσ
  rcases eq_base_or_exists_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r with
    hb | ⟨p, hp, hpx, hpo, hrp⟩
  · exact absurd hb hr
  rcases eq_base_or_exists_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r' with
    hb | ⟨p', -, hp'x, hp'o, hrp'⟩
  · exact absurd hb hr'
  have hpp' : p' ∈ hX.flow.orbit p := by
    rw [← (hX.flow.orbit_eq_iff).2 hpo, ← (hX.flow.orbit_eq_iff).2 ho,
      (hX.flow.orbit_eq_iff).2 hp'o]
    exact Flow.mem_orbit_self _ _
  obtain ⟨t, ht⟩ := hX.flow.mem_orbit_iff.1 hpp'
  exact eq_of_mem_orbit_of_apply_eq hp hpx hp'x hrp hrp' ht (by linarith)

include h hf hc hx hj₀ hφ hv in
/-- **The coordinate orients an index-one Latour cell**: as a single continuous injective real
function on the whole cell, it is a family of orienting coordinates. -/
private theorem isOrientingCoordinates_latourCellCoord :
    IsOrientingCoordinates (fun _ : hX.morseLatourCell c x ↦ univ)
      (fun _ ↦ latourCellCoord hX c φ j₀ v) where
  isOpen _ := isOpen_univ
  mem _ := mem_univ _
  continuousOn _ := (continuous_latourCellCoord h hf hc hx hj₀ hφ hv).continuousOn
  injOn _ := (injective_latourCellCoord h hf hc hx hj₀ hφ hv).injOn
  coherent _ _ _ _ := Filter.Eventually.of_forall fun _ ↦ Iff.rfl

variable (hdense : ∀ z : criticalPoints 𝓘(ℝ, E) f, Ioo (f z) (f x) ⊆ closure (range c))

include h hf hc hj₀ in
/-- **The record of a stopped half-trajectory on the level `c j₀`.** For a trajectory `u` from `x`
to a critical point `z` of index `ind x - 1`, the half-trajectory following `u` and stopping at `z`
ends at `z`, and its record on the level `c j₀` lies on the orbit of the point of `u` on the middle
level. -/
private theorem morseLatourCellComp_morseLatourCellBase_spec {z : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (u : hX.morseBrokenTrajectorySpace c x z) :
    ((hX.morseLatourCellComp hc x z (u, hX.morseLatourCellBase c z) : hX.morseLatourCell c x) :
        M × (c ⁻¹' Iio (f x) → M)).1 = z ∧
      ∃ t, ((hX.morseLatourCellComp hc x z (u, hX.morseLatourCellBase c z) :
        hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).2 j₀ =
          hX.flow t (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z) hxz u) := by
  have hys := (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z) hxz u).property
  have hysx : (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z) hxz u : M) ≠ x := fun he ↦
    ne_of_manifoldMorseIndex_eq_add_one hxz (hX.eq_of_mem_stableSet_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (he ▸ (hX.morseTrajectorySlice_subset x z hys).2))
  have hz := hj₀ z _ (hX.morseTrajectorySlice_subset x z hys) hysx
  rw [coe_morseLatourCellComp_apply, coe_morseLatourCellBase]
  refine ⟨rfl, ?_⟩
  obtain ⟨t, ht⟩ := h.exists_flow_morseBrokenTrajectorySpaceEquivSlice hf (hdense z) hxz u
    ⟨j₀, hz, j₀.property⟩
  exact ⟨t, (concatUnstableRecords_of_lt _ _ _ hz).trans ht.symm⟩

include h hf hc hx hj₀ in
/-- **The side of a stopped half-trajectory is the sign of its trajectory.** Let `C₀` be a basis of
the line of coordinates of negative weight at `x` giving the orientation of `W^u(x)` chosen by
`𝔬`. For a trajectory `u` from `x` to a critical point `z` of index `0`, the side of the
half-trajectory following `u` and stopping at `z`, read on its record on the level `c j₀`, is the
sign `ε(u)` of `u` times the augmentation sign of `z`. -/
private theorem sign_mvfderiv_unstableFrame_morseLatourCellComp (𝔬 : MorseOrientation f X)
    {C₀ : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) ℝ
      ({i // (𝔬.chart x).weight i < 0} → ℝ)} (hC₀ : C₀.orientation = 𝔬.orientation x)
    (j : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) {z : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (u : hX.morseBrokenTrajectorySpace c x z) :
    (SignType.sign (mvfderiv 𝓘(ℝ, E) f
      (((hX.morseLatourCellComp hc x z (u, hX.morseLatourCellBase c z) :
        hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
      (hX.unstableFrame (𝔬.chart x) (((hX.morseLatourCellComp hc x z
        (u, hX.morseLatourCellBase c z) : hX.morseLatourCell c x) :
          M × (c ⁻¹' Iio (f x) → M)).2 j₀) (C₀ j))) : ℤ) =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart z) (𝔬.orientation x) (𝔬.orientation z) hxz
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z) hxz u) *
        𝔬.augmentationSign z := by
  obtain ⟨-, t, ht⟩ := morseLatourCellComp_morseLatourCellBase_spec h hf hc hj₀ hdense hxz u
  rw [ht]
  set ys := (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z) hxz u : M)
  have hys := hX.morseTrajectorySlice_subset x z
    (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z) hxz u).property
  have hz0 : manifoldMorseIndex 𝓘(ℝ, E) f z = 0 := by omega
  have hyt : hX.flow t ys ≠ x := fun he ↦ ne_of_manifoldMorseIndex_eq_add_one hxz <|
    hX.eq_of_mem_stableSet_of_mfderiv_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
      (he ▸ (Flow.apply_mem_stableSet_iff _ t).2 hys.2)
  -- The side at the record is the sign of the trajectory there, measured against the empty basis
  -- at `z`; it is constant along the trajectory, and the augmentation sign converts it to `𝔬`.
  rw [← one_mul (SignType.sign _ : ℤ), ← Units.val_one, ← Orientation.signBasis_orientation C₀,
    hC₀, ← trajectorySign_eq_signBasis_mul_sign (𝔬.coord_mfderiv_chart x) hf hx hz0 hxz
      (φq := 𝔬.chart z) _ C₀ j ((Flow.apply_mem_unstableSet_iff _ t).2 hys.1) hyt,
    trajectorySign_flow (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart z) h hf hys t,
    ← signBasis_mul_trajectorySign, 𝔬.augmentationSign_of_morseIndex_eq_zero hz0, mul_comm]

include h hf hc hx hj₀ in
/-- Half-trajectories whose record on the level `c j₀` lies on a trajectory into a critical point
`z` end at or above `z`. -/
private theorem apply_le_of_mem_orbit {r : hX.morseLatourCell c x}
    (hr : r ≠ hX.morseLatourCellBase c x) {y z : M} (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0)
    (hy : y ∈ hX.flow.stableSet z) (hry : (r : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ∈ hX.flow.orbit y) :
    f z ≤ f (r : M × (c ⁻¹' Iio (f x) → M)).1 := by
  rcases eq_base_or_exists_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r with
    hb | ⟨p, hp, hpx, hpo, hrp⟩
  · exact absurd hb hr
  -- The trajectory of `r` is that of `y`, which ends at `z`.
  have hpy : p ∈ hX.flow.orbit y := by
    rw [← (hX.flow.orbit_eq_iff).2 hry, (hX.flow.orbit_eq_iff).2 hpo]
    exact Flow.mem_orbit_self _ _
  obtain ⟨s, hs⟩ := hX.flow.mem_orbit_iff.1 hpy
  have hpz : p ∈ hX.flow.stableSet z := hs ▸ (Flow.apply_mem_stableSet_iff _ s).2 hy
  rcases hrp with ⟨-, hr1⟩ | ⟨z', hpz', hr1, -⟩
  · rw [hr1]
    refine (hX.isBottAdaptedPseudoGradient.lt_apply_of_mem_stableSet_of_ne
      (hX.isBottAdaptedPseudoGradient_flow ▸ hpz) fun he ↦ hpx ?_).le
    exact hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero (he ▸ hz) hp
  · obtain rfl : (z' : M) = z := by
      by_contra hne
      exact disjoint_left.1 (Flow.disjoint_stableSet hne) hpz' hpz
    rw [hr1]

include h hf hc hx hj₀ hφ hv in
/-- **Stopped half-trajectories are extreme for the coordinate.** Let `b` end at a critical point
`z` below `x`, with its record on the level `c j₀` on a trajectory from `x` to `z`. Then the
coordinate of an index-one Latour cell is smallest at `b` if `b` lies on the side of sign `1`, and
largest at `b` if it lies on the side of sign `-1`: its side times the difference of the
coordinates is nonnegative. -/
private theorem mul_latourCellCoord_sub_nonneg {b : hX.morseLatourCell c x} {z : M}
    (hz : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0) (hzx : f z < f x)
    (hb1 : (b : M × (c ⁻¹' Iio (f x) → M)).1 = z)
    (hbu : (b : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ∈ hX.flow.unstableSet x)
    (hbs : (b : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ∈ hX.flow.stableSet z)
    (hbx : (b : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ≠ x) (r : hX.morseLatourCell c x) :
    0 ≤ (SignType.sign (mvfderiv 𝓘(ℝ, E) f ((b : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
        (hX.unstableFrame φ ((b : M × (c ⁻¹' Iio (f x) → M)).2 j₀) v)) : ℝ) *
      (latourCellCoord hX c φ j₀ v r - latourCellCoord hX c φ j₀ v b) := by
  have hfacts := apply_mem_unstableSet_and_of_manifoldMorseIndex_eq_one h hf hc hx hj₀ r
  have hσb := (SignType.trichotomy _).imp_right (Or.resolve_left · (sign_ne_zero.2
    (mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one hφ hf hx hbu hbx hv)))
  rw [latourCellCoord, latourCellCoord, hb1]
  rcases hfacts with ⟨hru, hrb | ⟨hrx, hrlt⟩⟩
  · -- The trivial half-trajectory has coordinate `0`.
    rw [hrb, coe_morseLatourCellBase, sub_self, mul_zero]
    rcases hσb with h₁ | h₁ <;> rw [h₁] <;> simp <;> linarith
  have hr : r ≠ hX.morseLatourCellBase c x := by
    rintro rfl
    exact hrx (by rw [coe_morseLatourCellBase])
  have hσr := (SignType.trichotomy _).imp_right (Or.resolve_left · (sign_ne_zero.2
    (mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one hφ hf hx hru hrx hv)))
  -- On the side of `b`, the half-trajectory follows the trajectory of `b` and ends above `z`.
  have hle (hσ : SignType.sign (mvfderiv 𝓘(ℝ, E) f ((b : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
      (hX.unstableFrame φ ((b : M × (c ⁻¹' Iio (f x) → M)).2 j₀) v)) =
        SignType.sign (mvfderiv 𝓘(ℝ, E) f ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
          (hX.unstableFrame φ ((r : M × (c ⁻¹' Iio (f x) → M)).2 j₀) v))) :
      f z ≤ f (r : M × (c ⁻¹' Iio (f x) → M)).1 :=
    apply_le_of_mem_orbit h hf hc hx hj₀ hr hz hbs
      (mem_orbit_of_sign_mvfderiv_unstableFrame_eq hφ hf hx hbu hru hbx hrx hv hσ)
  rcases hσb with h₁ | h₁ <;> rcases hσr with h₂ | h₂
  · have := hle (h₁.trans h₂.symm)
    rw [h₁, h₂]
    simp only [SignType.coe_neg_one, neg_one_mul]
    linarith
  · rw [h₁, h₂]
    simp only [SignType.coe_one, SignType.coe_neg_one, one_mul, neg_one_mul]
    linarith
  · rw [h₁, h₂]
    simp only [SignType.coe_one, SignType.coe_neg_one, one_mul, neg_one_mul]
    linarith
  · have := hle (h₁.trans h₂.symm)
    rw [h₁, h₂]
    simp only [SignType.coe_one, one_mul]
    linarith

end Cell

/-! ### The orientation of an index-one Latour cell -/

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (𝔬 : MorseOrientation f X)

include h hf hc hdense in
/-- **The boundary orientation of an index-one Latour cell.** Let `x` be a critical point of index
`1`, with Latour cell `Ū(x)`, the compactified unstable manifold, and `𝔬` orientations of the
unstable manifolds. The unbroken half-trajectories leaving `x` carry an orientation whose boundary
orientation at the half-trajectory following a trajectory `u` from `x` to a critical point `z` of
index `0` and stopping at `z` is `ε(u)` times the augmentation sign of `z` times the class of the
point, where `ε(u)` is the sign of `u` for `𝔬`. This is the sign that the face relation of
Barraud, Damian, Humilière and Oancea asks for along the faces `L(x, z) × Ū(z)` of `Ū(x)`, when
`L(x, z)` is oriented by the signs of its rigid trajectories and the point `Ū(z)` by the
augmentation sign of `z`. -/
theorem exists_homologicalOrientation_coe_boundary_apply_morseLatourCellComp_eq
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)
    {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [ChartedSpace D ↥(hX.morseLatourCellBoundary c x)ᶜ] (hD : finrank ℝ D = 1)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [ChartedSpace B ↥(range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      hX.morseLatourCell c x))ᶜ] :
    haveI := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
    ∃ τ : HomologicalOrientation ↥(hX.morseLatourCellBoundary c x)ᶜ D 1,
      ∀ (z : criticalPoints 𝓘(ℝ, E) f)
        (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
        (u : hX.morseBrokenTrajectorySpace c x z)
        (w : ↥(range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
          hX.morseLatourCell c x))ᶜ),
        (w : hX.morseLatourCell c x) =
            hX.morseLatourCellComp hc x z (u, hX.morseLatourCellBase c z) →
          (τ.boundary (F := B) hD (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseLatourCellBoundary hc hf hdense x).isOpen_compl)
              (by rw [Subtype.range_coe, Subtype.range_coe])
              (h.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc hx
                (hdense x)) rfl w).val =
            (hX.trajectorySign (𝔬.chart x) (𝔬.chart z) (𝔬.orientation x) (𝔬.orientation z) hxz
                (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x z) hxz u) *
              𝔬.augmentationSign z) •
              (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({w} : Set _) w).hom
                (ULift.up 1) := by
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  have hφ := 𝔬.coord_mfderiv_chart x
  obtain ⟨j₀, hj₀⟩ := exists_level_lt_of_manifoldMorseIndex_eq_one hf hx (hdense x)
  -- A basis of the line of coordinates of negative weight giving the orientation `𝔬` of `W^u(x)`.
  have : Nonempty (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C₀, hC₀⟩ := Orientation.exists_basis_orientation_eq (𝔬.orientation x)
    ⟨Module.finBasisOfFinrankEq ℝ _ (𝔬.chart x).finrank_negativeWeight_fun⟩
  set j : Fin (manifoldMorseIndex 𝓘(ℝ, E) f x) := ⟨0, by omega⟩
  have hv := C₀.ne_zero j
  -- Orient the cell by its coordinate.
  have hG := isOrientingCoordinates_latourCellCoord h hf hc hx hj₀ hφ hv
  have hι := IsOpen.isOpenEmbedding_subtypeVal
    (h.isClosed_morseLatourCellBoundary hc hf hdense x).isOpen_compl
  refine ⟨(hG.comp hι.continuous hι.injective).homologicalOrientation hD,
    fun z hxz u w hw ↦ ?_⟩
  -- The boundary point is extreme for the coordinate, on the side of the sign of its trajectory.
  obtain ⟨hb1, t, ht⟩ := morseLatourCellComp_morseLatourCellBase_spec h hf hc hj₀ (hdense x) hxz u
  have hys := hX.morseTrajectorySlice_subset x z
    (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x z) hxz u).property
  have hz := mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property
  have hbx : hX.flow t (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x z) hxz u) ≠ x :=
    fun he ↦ ne_of_manifoldMorseIndex_eq_add_one hxz <|
      hX.eq_of_mem_stableSet_of_mfderiv_eq_zero
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
        (he ▸ (Flow.apply_mem_stableSet_iff _ t).2 hys.2)
  have hpu := (Flow.apply_mem_unstableSet_iff _ t).2 hys.1
  have hps := (Flow.apply_mem_stableSet_iff _ t).2 hys.2
  have hzx : f z < f x := (hj₀ z _ ⟨hpu, hps⟩ hbx).trans j₀.property
  have hext := mul_latourCellCoord_sub_nonneg h hf hc hx hj₀ hφ hv hz hzx hb1 (ht ▸ hpu)
    (ht ▸ hps) (ht ▸ hbx)
  rw [← sign_mvfderiv_unstableFrame_morseLatourCellComp h hf hc hx hj₀ (hdense x) 𝔬 hC₀ j hxz u]
  rcases (SignType.trichotomy _).imp_right (Or.resolve_left · (sign_ne_zero.2
    (mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one hφ hf hx (ht ▸ hpu) (ht ▸ hbx)
      hv))) with h₁ | h₁
  · rw [h₁, SignType.coe_neg_one, neg_one_zsmul]
    refine
      hG.coe_boundary_homologicalOrientation_apply_eq_neg_localHomologyPointClass_of_isLocalMax
        hD hι _ _ w (Filter.Eventually.of_forall fun r ↦ ?_)
    have := hext r
    rw [h₁, SignType.coe_neg_one, neg_one_mul, ← hw] at this
    linarith
  · rw [h₁, SignType.coe_one, one_smul]
    refine hG.coe_boundary_homologicalOrientation_apply_eq_localHomologyPointClass_of_isLocalMin
      hD hι _ _ w (Filter.Eventually.of_forall fun r ↦ ?_)
    have := hext r
    rw [h₁, SignType.coe_one, one_mul, ← hw] at this
    linarith

end Orientation

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
