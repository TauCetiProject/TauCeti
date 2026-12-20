/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Error
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Pre-gluing PSS planes into the ends of a pair of pants

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. For `R ≥ 2` the
capped comparison datum `TauCeti.Floer.cappedComparisonPerturbation H R` is the capped perturbation
`TauCeti.Floer.cappedPerturbation 1 L H` with necks of length `L = R - 1` on the three ends
(`TauCeti.Floer.cappedComparisonPerturbation_of_two_le`), and as the necks grow the solutions
break into a Floer pair of pants `u` for the pair-of-pants datum of `H` and, on each end `q`, a
negative PSS plane `v_q` for the end Hamiltonian `H'_q = TauCeti.Floer.positiveEndHamiltonian H q`,
read in the end coordinates of the plane (`TauCeti.Floer.PSSPlane.endComponent`). Gluing such a
broken configuration back starts from an approximate solution. This file constructs it and proves
that its error is exponentially small, in `L²` and in `Lᵖ` of the cylindrical metric, and that its
`t`-derivative is bounded in that metric uniformly in the gluing parameter, for a symplectic vector
space target `(V, ω)`.

* **The pre-glued map.** `TauCeti.Floer.preglueEnds x u v R` pre-glues `v_q` into the end `q` of
  `u`, through the orbit `x_q`, at all three ends, by the pre-glued pair of pants
  `TauCeti.Floer.preglueEnd`. A point of `S` lies beyond the height `0` of at most one end, so on
  each end it is the pair of pants pre-glued at that end alone
  (`TauCeti.Floer.preglueEnds_positiveEndChart`,
  `TauCeti.Floer.preglueEnds_eventuallyEq_preglueEnd`): `u` up to the height `R - 1`,
  interpolating through the orbit `x_q` on the neck `[R - 1, R + 1]`, and the translate
  `v_q(s - 2R, t)` beyond `R + 1`. It is `u` wherever every signed longitudinal coordinate is at
  most `R - 1` (`TauCeti.Floer.preglueEnds_of_forall_le`), and it is `Cⁿ` on `S` when its pieces
  are (`TauCeti.Floer.contDiffOn_preglueEnds`).
* **The matching neck length.** In the positive end chart `φ'_q` translated by `L + 4`, the capped
  datum with neck length `L` is the datum of the negative PSS plane with Hamiltonian `H'_q` in its
  end coordinates (`TauCeti.Floer.perturbationPullback_positiveEndChart_add_cappedPerturbation`).
  Beyond the neck the pre-glued map is `v_q` translated by `2R`, so the matching neck length is
  `L = 2R - 4`, the comparison datum at the parameter `2R - 3`. The neck `[R - 1, R + 1]` of the
  pre-glued map lies inside the neck `[2, 2R - 2]` of the datum once `R ≥ 3`, and there the datum
  is the cylindrical datum `H'_q(t) dt` of the end.
* **The pre-gluing error.** If `u` and the `v_q` solve their Floer equations and converge to the
  orbits `x_q` in `C¹` at an exponential rate `κ`, then for every large `R` the Floer operator of
  the capped datum with neck length `2R - 4` along the pre-glued map lies in `L²(S)` with norm at
  most `C' e^{-κR}`
  (`TauCeti.SymplecticForm.exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnds_le`). It
  vanishes below the necks, where the pre-glued map is `u` and the capped datum is the
  pair-of-pants datum, and beyond them, where the pre-glued map is `v_q` read through the
  translated chart, which is holomorphic and carries the capped datum to the plane datum. On the
  necks it is the cylindrical pre-gluing error of each end
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_Iio`), read
  back on `S` through the band coordinates of the end.
* **The inputs of the Newton iteration.** The correction of the pre-glued map to a solution is the
  Newton iteration in the cylindrical metric `ρ (ds² + dt²)` of `S`, for `2 < p < ∞`, as for a
  Floer cylinder glued at one end of a pair of pants
  (`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`). Besides
  uniformly bounded right inverses it needs two estimates uniform in `R`, both proved here. The
  defect `ρ^(-1/2) F(w_R)` of the pre-glued map is `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)` (in the
  namespace `TauCeti.SymplecticForm`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnds_le`),
  by the same decomposition into the errors on the three necks, each read back on `S` in the
  weighted norm (`TauCeti.Floer.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator`).
  The `t`-derivative `ρ^(-1/2) ∂t w_R` is bounded independently of `R`
  (`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnds_apply_le`):
  on each end the pre-glued map is the map pre-glued at that end alone, whose derivative is
  bounded (`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`),
  and below the height `0` of every end it is `u`.

The almost complex structures `J_R` of the sphere are any family which is the pair-of-pants
structure `J_p` where every signed longitudinal coordinate is at most `2R - 2`, and the plane
structures `J_v q` read through the positive end chart of `q` translated by `2R`. The structures
of the capped family are of this kind
(`TauCeti.Floer.cappedAlmostComplex_eq_pairOfPantsAlmostComplex`,
`TauCeti.Floer.cappedAlmostComplex_cylindricalEndLift_endSign_mul_add`).

A right inverse of the linearized operator along the pre-glued map bounded uniformly in `R` is
not treated here, and neither is the Newton iteration itself: the structures `J_R` depend on `R`,
while `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add` is stated for
a family of maps with fixed structures.

## Main definitions

* `TauCeti.Floer.preglueEnds x u v R`: the pair of pants `u` with the maps `v q` pre-glued at its
  three ends, with gluing parameter `R`.

## Main results

* `TauCeti.Floer.preglueEnds_eventuallyEq_preglueEnd`, `TauCeti.Floer.preglueEnds_positiveEndChart`:
  on an end, the map pre-glued at all ends is the map pre-glued at that end.
* `TauCeti.Floer.preglueEnds_comp_positiveEndChart_add_eventuallyEq`: beyond the neck of `q`, the
  pre-glued map read in the positive end chart translated by `2R` is `v q`.
* `TauCeti.Floer.contDiffOn_preglueEnds`: the pre-glued map is smooth on `S`.
* `TauCeti.SymplecticForm.exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnds_le`: the
  capped pre-gluing error is exponentially small in `L²`.
* `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnds_le` (in the
  namespace `TauCeti.SymplecticForm`): the capped pre-gluing error is exponentially small in `Lᵖ`
  of the cylindrical metric.
* `TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnds_apply_le`: the
  `t`-derivative of the pre-glued map is bounded in the cylindrical metric, uniformly in `R`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing at the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

open Puncture

/-- **The pair of pants pre-glued at all three ends.** The map `u` on the pair of pants
`S = ℂ ∖ {0, 1}` with the maps `v q` pre-glued at its ends `q`, through the loops `x q`, with
gluing parameter `R`: the pre-glued pair of pants `TauCeti.Floer.preglueEnd` applied at the end
`0`, then at the end `1`, then at the end `∞`. Since a point lies beyond the height `0` of at most
one end, the order does not matter: on each end `q` it is `preglueEnd q (x q) u (v q) R`
(`TauCeti.Floer.preglueEnds_positiveEndChart`), and it is `u` wherever every signed longitudinal
coordinate is at most `R - 1` (`TauCeti.Floer.preglueEnds_of_forall_le`). -/
noncomputable def preglueEnds (x : Puncture → ℝ → V) (u : ℝ × ℝ → V)
    (v : Puncture → ℝ × ℝ → V) (R : ℝ) : ℝ × ℝ → V :=
  preglueEnd inf (x inf)
    (preglueEnd one (x one) (preglueEnd zero (x zero) u (v zero) R) (v one) R) (v inf) R

theorem preglueEnds_def (x : Puncture → ℝ → V) (u : ℝ × ℝ → V) (v : Puncture → ℝ × ℝ → V)
    (R : ℝ) :
    preglueEnds x u v R = preglueEnd inf (x inf)
      (preglueEnd one (x one) (preglueEnd zero (x zero) u (v zero) R) (v one) R) (v inf) R :=
  (rfl)

variable {x : Puncture → ℝ → V} {u : ℝ × ℝ → V} {v : Puncture → ℝ × ℝ → V} {R : ℝ}
  {z : ℝ × ℝ}

/-- **Below the necks the pre-glued pair of pants is `u`.** At a point whose signed longitudinal
coordinate on every end is at most `R - 1`, the pair of pants pre-glued at all three ends is
`u`. -/
theorem preglueEnds_of_forall_le (h : ∀ q, (positiveEndCoord q z).1 ≤ R - 1) :
    preglueEnds x u v R z = u z := by
  rw [preglueEnds_def, preglueEnd_of_le (h inf), preglueEnd_of_le (h one),
    preglueEnd_of_le (h zero)]

/-- Near a point of `S` whose signed longitudinal coordinate on every end is less than `R - 1`,
the pair of pants pre-glued at all three ends agrees with `u`. -/
theorem preglueEnds_eventuallyEq_of_forall_lt (hz : z ∈ thricePuncturedSphereReal)
    (h : ∀ q, (positiveEndCoord q z).1 < R - 1) : preglueEnds x u v R =ᶠ[𝓝 z] u :=
  (preglueEnd_eventuallyEq_of_lt (ne_endCenter hz inf) (h inf)).trans
    ((preglueEnd_eventuallyEq_of_lt (ne_endCenter hz one) (h one)).trans
      (preglueEnd_eventuallyEq_of_lt (ne_endCenter hz zero) (h zero)))

/-- **On an end the pre-glued pair of pants is pre-glued at that end only.** For `R > 1`, near a
point of `S` with positive signed longitudinal coordinate on the end `q`, the pair of pants
pre-glued at all three ends agrees with the pair of pants pre-glued at `q`. -/
theorem preglueEnds_eventuallyEq_preglueEnd {q : Puncture} (hz : z ∈ thricePuncturedSphereReal)
    (hq : 0 < (positiveEndCoord q z).1) (hR : 1 < R) :
    preglueEnds x u v R =ᶠ[𝓝 z] preglueEnd q (x q) u (v q) R := by
  rw [preglueEnds_def]
  cases q with
  | zero =>
    exact (preglueEnd_eventuallyEq_of_ne (by decide) hz hq hR).trans
      (preglueEnd_eventuallyEq_of_ne (by decide) hz hq hR)
  | one =>
    exact (preglueEnd_eventuallyEq_of_ne (by decide) hz hq hR).trans
      (preglueEnd_eventuallyEq_of_eventuallyEq (ne_endCenter hz one)
        (preglueEnd_eventuallyEq_of_ne (by decide) hz hq hR))
  | inf =>
    exact preglueEnd_eventuallyEq_of_eventuallyEq (ne_endCenter hz inf)
      ((preglueEnd_eventuallyEq_of_ne (by decide) hz hq hR).trans
        (preglueEnd_eventuallyEq_of_ne (by decide) hz hq hR))

/-- **On an end the pre-glued pair of pants is pre-glued at that end only.** For `R > 1`, at the
image under the positive end chart of `q` of a point `(s, t)` with `s > 0`, the pair of pants
pre-glued at all three ends is the pair of pants pre-glued at `q`. -/
theorem preglueEnds_positiveEndChart {q : Puncture} {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (hR : 1 < R) :
    preglueEnds x u v R (positiveEndChart q ζ) =
      preglueEnd q (x q) u (v q) R (positiveEndChart q ζ) :=
  (preglueEnds_eventuallyEq_preglueEnd (positiveEndChart_mem_thricePuncturedSphereReal hζ)
    (by rwa [fst_positiveEndCoord_positiveEndChart]) hR).eq_of_nhds

/-- For `R > 1`, read in the positive end chart of `q`, the pair of pants pre-glued at all three
ends agrees with the pair of pants pre-glued at `q` near every point `(s, t)` with `s > 0`. -/
theorem preglueEnds_comp_positiveEndChart_eventuallyEq {q : Puncture} {ζ : ℝ × ℝ} (hζ : 0 < ζ.1)
    (hR : 1 < R) :
    preglueEnds x u v R ∘ positiveEndChart q =ᶠ[𝓝 ζ]
      preglueEnd q (x q) u (v q) R ∘ positiveEndChart q := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
  exact preglueEnds_positiveEndChart hζ' hR

/-- **Beyond the necks the pre-glued pair of pants is the translated map.** For `R > 1`, if the
loops `x q` and the maps `v q` have period one in `t`, then read in the positive end chart of `q`
translated by `2R`, the pair of pants pre-glued at all three ends agrees with `v q` near every
point `(s, t)` with `s > 1 - R`. -/
theorem preglueEnds_comp_positiveEndChart_add_eventuallyEq (hxp : ∀ q, Periodic (x q) 1)
    (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1) (hR : 1 < R) {q : Puncture} {y : ℝ × ℝ}
    (hy : 1 - R < y.1) :
    (fun y ↦ preglueEnds x u v R (positiveEndChart q (y + (2 * R, 0)))) =ᶠ[𝓝 y] v q := by
  have hζ : R + 1 < (y + (2 * R, 0)).1 := by
    rw [Prod.fst_add]
    linarith
  have h₁ := (preglueEnds_comp_positiveEndChart_eventuallyEq (x := x) (u := u) (v := v) (q := q)
    (by linarith : (0 : ℝ) < (y + (2 * R, 0)).1) hR).trans
    (preglueEnd_comp_positiveEndChart_eventuallyEq (hxp q) (hvp q) (by linarith) hζ)
  have ht : Tendsto (fun y : ℝ × ℝ ↦ y + (2 * R, 0)) (𝓝 y) (𝓝 (y + (2 * R, 0))) :=
    Continuous.tendsto (by fun_prop) y
  filter_upwards [ht.eventually h₁] with y' hy'
  simpa only [Function.comp_apply, add_sub_cancel_right] using hy'

/-- **The pre-glued pair of pants is smooth.** For `R ≥ 1`, if `u` is `Cⁿ` on `S` and the loops
`x q` and the maps `v q` are `Cⁿ` and of period one in `t`, the pair of pants pre-glued at all
three ends is `Cⁿ` on `S`. -/
theorem contDiffOn_preglueEnds {n : ℕ∞} (hx : ∀ q, ContDiff ℝ n (x q))
    (hxp : ∀ q, Periodic (x q) 1) (hu : ContDiffOn ℝ n u thricePuncturedSphereReal)
    (hv : ∀ q, ContDiff ℝ n (v q)) (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1) (hR : 1 ≤ R) :
    ContDiffOn ℝ n (preglueEnds x u v R) thricePuncturedSphereReal :=
  contDiffOn_preglueEnd (hx inf) (hxp inf) (contDiffOn_preglueEnd (hx one) (hxp one)
    (contDiffOn_preglueEnd (hx zero) (hxp zero) hu (hv zero) (hvp zero) hR) (hv one) (hvp one) hR)
    (hv inf) (hvp inf) hR

/-- **The `t`-derivative of the map pre-glued at all three ends is bounded in the metric.** Let `u`
be differentiable on `S` with derivative at most `B` in the cylindrical metric `ρ (ds² + dt²)`, and
for each end `q` let `v_q` be differentiable with derivative at most `B`, of period one in `t`, and
`x_q` a loop of period one. Suppose that `u ∘ φ'_q` converges to `x_q` in `C¹` at the exponential
rate `κ ≥ 0` as `s → ∞`, and `v_q` to `x_q` in `C⁰` as `s → -∞`. Then `ρ^(-1/2) ∂t w_R` is bounded
on `S` independently of `R`, for the pair of pants pre-glued at all three ends
`w_R = preglueEnds x u v R`. Together with the small defect (in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnds_le`) this is the
input of the Newton iteration in the cylindrical metric that the maps `w_R` need besides uniformly
bounded right inverses. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnds_apply_le
    {X : Puncture → ℝ → V} (hx : ∀ q t, HasDerivAt (x q) (X q t) t)
    (hxp : ∀ q, Periodic (x q) 1) (hu : DifferentiableOn ℝ u thricePuncturedSphereReal)
    (hv : ∀ q, Differentiable ℝ (v q)) (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1)
    {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ q z, ‖fderiv ℝ (v q) z‖ ≤ B)
    (hux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x q t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (X q t)‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ q, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖v q (s, t) - x q t‖ ≤ C * Real.exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnds x u v R) z (0, 1)‖ ≤ B' := by
  -- On each end the map pre-glued at all three ends is the map pre-glued at that end.
  have hend (q : Puncture) := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le
    (q := q) (hx q) (hxp q) hu (hv q) (hvp q) hκ huB (hvB q) (hux q) (hdux q) (hvx q)
  choose B' hB' using hend
  refine ⟨max B 0 + ∑ q, max (B' q) 0, ?_⟩
  filter_upwards [eventually_all.2 hB', eventually_gt_atTop 1] with R hR hR1 z hz
  have hsum (q : Puncture) : max (B' q) 0 ≤ ∑ q, max (B' q) 0 :=
    Finset.single_le_sum (fun q _ ↦ le_max_right (B' q) 0) (Finset.mem_univ q)
  by_cases hq : ∃ q, 0 < (positiveEndCoord q z).1
  · -- Beyond the height `0` of the end `q`, use the bound for the map pre-glued at `q`.
    obtain ⟨q, hq⟩ := hq
    rw [(preglueEnds_eventuallyEq_preglueEnd hz hq hR1).fderiv_eq]
    exact (hR q z hz).trans ((le_max_left _ _).trans ((hsum q).trans
      (le_add_of_nonneg_left (le_max_right B 0))))
  · -- Below the height `0` of every end, the pre-glued map is `u` near `z`.
    push Not at hq
    rw [(preglueEnds_eventuallyEq_of_forall_lt hz fun q ↦ by linarith [hq q]).fderiv_eq]
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
    calc ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z (0, 1)‖
        = ‖((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) (0, 1)‖ :=
          congrArg norm (smul_apply _ _ _).symm
      _ ≤ ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ * ‖((0 : ℝ), (1 : ℝ))‖ := le_opNorm _ _
      _ ≤ max B 0 := by rw [h01, mul_one]; exact (huB z hz).trans (le_max_left B 0)
      _ ≤ max B 0 + ∑ q, max (B' q) 0 :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦ le_max_right (B' q) 0)

end Floer

namespace SymplecticForm

open Floer Puncture

variable [FiniteDimensional ℝ V] {H : Puncture → ℝ → V → ℝ} {x : Puncture → ℝ → V}
  {u : ℝ × ℝ → V} {v : Puncture → ℝ × ℝ → V} {R : ℝ}

/-- **Below the necks the capped pre-gluing error vanishes.** At a point `z` of `S` whose signed
longitudinal coordinate on every end is less than `R - 1`, the pair of pants pre-glued at all
three ends is `u` near `z`, the capped datum with neck length `2R - 4` is the pair-of-pants datum
and the structure is `J_p`; so the capped Floer operator of the pre-glued map vanishes at `z`. -/
private theorem floerOperator_preglueEnds_eq_zero_of_forall_lt (ω : SymplecticForm V)
    {J Jp : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJp : ∀ z, (∀ q, (positiveEndCoord q z).1 ≤ 2 * R - 2) → J z = Jp z)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jp z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hR : 1 ≤ R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : ∀ q, (positiveEndCoord q z).1 < R - 1) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
        Complex.I)
      (preglueEnds x u v R) z = 0 := by
  have heq := preglueEnds_eventuallyEq_of_forall_lt (x := x) (u := u) (v := v) hz h
  have hle (q : Puncture) :
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ 2 * R - 4 + 2 := by
    rw [← fst_positiveEndCoord]
    linarith [h q]
  rw [floerOperator_eq_zero_iff, ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds,
    hJp z fun q ↦ by linarith [h q],
    ω.perturbedFDeriv_congr (Ks' := fun z y ↦
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1) (Kt' := fun z y ↦
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u
      (funext fun y ↦ by
        simp only [cappedPerturbation_eq_smul_pairOfPantsPerturbation hle, one_smul])
      (funext fun y ↦ by
        simp only [cappedPerturbation_eq_smul_pairOfPantsPerturbation hle, one_smul])]
  exact (ω.floerOperator_eq_zero_iff _ _ _ u z).1 (huF z hz)

/-- **Beyond the necks the capped pre-gluing error vanishes.** At a point `z` of `S` with signed
longitudinal coordinate `s_q > R + 1` on the end `q`, the pair of pants pre-glued at all three ends
is near `z` the translate `v_q(s - 2R, t)` read through the positive end chart of `q`. Translated by
`2R`, that chart turns the capped datum with neck length `2R - 4` into the datum of the negative
PSS plane with Hamiltonian `H'_q` in its end coordinates, and the structure into `J_v q`; so the
capped Floer operator of the pre-glued map vanishes at `z` when `v_q` solves the Floer equation of
the plane. -/
private theorem floerOperator_preglueEnds_eq_zero_of_add_one_lt (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jv : Puncture → ℝ × ℝ → V → AlmostComplexStructure V}
    (hJv : ∀ q y, 2 - 2 * R ≤ y.1 → J (positiveEndChart q (y + (2 * R, 0))) = Jv q y)
    (hx : ∀ q, ContDiff ℝ 1 (x q)) (hxp : ∀ q, Periodic (x q) 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ∀ q, ContDiff ℝ 1 (v q))
    (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1)
    (hvF : ∀ q y, ω.floerOperator (fun z y ↦ (Jv q z y).toLinearMap.toContinuousLinearMap)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) (v q) y = 0)
    (hR : 1 < R) {q : Puncture} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : R + 1 < (positiveEndCoord q z).1) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
        Complex.I)
      (preglueEnds x u v R) z = 0 := by
  -- The point `z` is the image of `y₀ = (s_q - 2R, t_q)` under the end chart translated by `2R`.
  set y₀ := positiveEndCoord q z - (2 * R, 0) with hy₀
  have h4 : (2 * R - 4 + 4, (0 : ℝ)) = (2 * R, 0) := by ring_nf
  have hψ : positiveEndChart q (y₀ + (2 * R - 4 + 4, 0)) = z := by
    rw [h4, hy₀, sub_add_cancel, positiveEndChart_positiveEndCoord q (ne_endCenter hz q)]
  have hy₀1 : y₀.1 = (positiveEndCoord q z).1 - 2 * R := by rw [hy₀, Prod.fst_sub]
  -- Near `y₀`, the pre-glued map read through the translated chart is `v_q`.
  have hloc := preglueEnds_comp_positiveEndChart_add_eventuallyEq (u := u) hxp hvp hR
    (q := q) (y := y₀) (by linarith)
  have hplane := (ω.floerOperator_eq_zero_iff _ _ _ (v q) y₀).1 (hvF q y₀)
  rw [← ω.perturbedFDeriv_congr_of_eventuallyEq _ _ hloc, ← hloc.eq_of_nhds,
    ← hJv q y₀ (by linarith)] at hplane
  rw [floerOperator_eq_zero_iff, ← hψ]
  rw [← h4] at hplane
  exact ω.isComplexLinearMap_perturbedFDeriv_cappedPerturbation_of_comp_positiveEndChart_add hH
    hHs (by linarith) (by
      rw [hψ]
      exact ((contDiffOn_preglueEnds hx hxp hu hv hvp hR.le).contDiffAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt one_ne_zero) hplane

/-- **On the necks the capped Floer operator is the scaled end error.** At a point `ζ` of the neck
`max T 2 ≤ s ≤ 2R - 2` of the end `q`, the capped datum with neck length `2R - 4` is the
cylindrical datum `H'_q(t) dt` of the end and the structure is `J_e q (t)`, so the conformal scale
`λ` of `φ'_q` times the capped Floer operator of the pre-glued map at `φ'_q ζ` is the scaled end
error of the cylindrical Floer operator along `w_R ∘ φ'_q` at `ζ`. -/
private theorem positiveEndChartScale_smul_floerOperator_preglueEnds (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {J Jp : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    {T : ℝ} (hJp : ∀ z, (∀ q, (positiveEndCoord q z).1 ≤ 2 * R - 2) → J z = Jp z)
    (hJpe : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → Jp (positiveEndChart q ζ) = Je q ζ.2)
    (hx : ∀ q, ContDiff ℝ 1 (x q)) (hxp : ∀ q, Periodic (x q) 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ∀ q, ContDiff ℝ 1 (v q))
    (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1) (hR : 1 ≤ R) {q : Puncture} {ζ : ℝ × ℝ}
    (h₁ : max T 2 ≤ ζ.1) (h₂ : ζ.1 ≤ 2 * R - 2) :
    positiveEndChartScale q ζ • ω.floerOperator
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
          Complex.I)
        (preglueEnds x u v R) (positiveEndChart q ζ) =
      scaledEndError ω q (fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap)
        (positiveEndHamiltonian H q) (preglueEnds x u v R ∘ positiveEndChart q) ζ := by
  have h2 : 2 ≤ ζ.1 := (le_max_right T 2).trans h₁
  have h0 : 0 < ζ.1 := by linarith
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) h0
  have hJζ : J (positiveEndChart q ζ) = Je q ζ.2 := by
    refine (hJp _ fun p ↦ ?_).trans (hJpe q ζ ((le_max_left T 2).trans h₁))
    rcases eq_or_ne p q with rfl | hpq
    · rwa [fst_positiveEndCoord_positiveEndChart]
    · exact (fst_positiveEndCoord_nonpos_of_ne hpq.symm
        (by rwa [fst_positiveEndCoord_positiveEndChart])).trans (by linarith)
  have hwd : DifferentiableAt ℝ (preglueEnds x u v R) (positiveEndChart q ζ) :=
    ((contDiffOn_preglueEnds hx hxp hu hv hvp hR).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hS)).differentiableAt one_ne_zero
  -- On the neck the capped datum, read in the end chart, is `H'_q(t) dt`.
  have hpull (w : ℝ × ℝ) (y : V) :
      perturbationPullback (positiveEndChart q)
        (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
          Complex.I) w ζ y = w.2 * positiveEndHamiltonian H q ζ.2 y := by
    rw [perturbationPullback_positiveEndChart_cappedPerturbation (hH q) h0,
      cappedEndProfile_of_mem_Icc ⟨h2, by linarith⟩, one_mul, one_mul]
  have h := ω.floerOperator_comp_of_chart (contDiff_uncurry_positiveEndHamiltonian (hHs q))
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) (fderiv_positiveEndChart_ne_zero q ζ) hJζ
    (funext fun y ↦ by rw [hpull, stdComplexLineReal_eq, zero_mul, Pi.zero_apply])
    (funext fun y ↦ by rw [hpull, stdComplexLineImag_eq, one_mul]) hwd
  rw [stdComplexLineReal_eq, hJζ] at h
  exact positiveEndChartScale_smul_eq_scaledEndError ω q h

/-- Beyond the height `max T 2` of its end, `v_q` read backwards solves the Floer equation of the
end: below the height `-max T 2` the plane datum is `H'_q(t) dt` and the plane structure is
`J_e q (t)`. -/
private theorem floerOperator_plane_eq_zero_of_lt (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) {q : Puncture}
    {Jv : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {T : ℝ}
    (hJve : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Jv ζ = Je ζ.2) {w : ℝ × ℝ → V}
    (hvF : ∀ y, ω.floerOperator (fun z y ↦ (Jv z y).toLinearMap.toContinuousLinearMap)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) w y = 0)
    {y : ℝ × ℝ} (hy : y.1 < -max T 2) :
    ω.floerOperator (fun p z ↦ (Je p.2 z).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) w y = 0 := by
  have h := hvF y
  have hβ : Real.smoothTransition (PSSPlane.negative.endSign * y.1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [PSSPlane.endSign_negative]
      linarith [le_max_right T 2])
  rw [floerOperator_def, hJve y (by linarith [le_max_left T 2]), PSSPlane.endComponent_one,
    PSSPlane.endComponent_I (periodic_positiveEndHamiltonian (hH q))] at h
  simpa only [floerOperator_def, hβ, one_mul] using h

/-- **The capped pre-gluing error, read in the band coordinates of the three ends.** For
`R ≥ max T 2 + 2`, at every point of `S` the capped Floer operator of the pre-glued map `w_R` is the
sum over the ends `q` of `λ⁻¹ 1_N Φ_q` read in the band coordinates of `q`, where
`N = [R - 1, R + 1] × [0, 1]` is the neck and `Φ_q` is the scaled end error of the cylindrical
Floer operator along `w_R ∘ φ'_q`. At most one of the terms is nonzero. -/
private theorem floerOperator_preglueEnds_eq_sum (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {J Jp : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jv : Puncture → ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {T : ℝ}
    (hJp : ∀ z, (∀ q, (positiveEndCoord q z).1 ≤ 2 * R - 2) → J z = Jp z)
    (hJv : ∀ q y, 2 - 2 * R ≤ y.1 → J (positiveEndChart q (y + (2 * R, 0))) = Jv q y)
    (hJpe : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → Jp (positiveEndChart q ζ) = Je q ζ.2)
    (hx : ∀ q, ContDiff ℝ 1 (x q)) (hxp : ∀ q, Periodic (x q) 1)
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ∀ q, ContDiff ℝ 1 (v q))
    (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jp z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hvF : ∀ q y, ω.floerOperator (fun z y ↦ (Jv q z y).toLinearMap.toContinuousLinearMap)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) (v q) y = 0)
    (hRT : max T 2 + 2 ≤ R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
          Complex.I)
        (preglueEnds x u v R) z =
      ∑ q, (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
          (scaledEndError ω q (fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q) (preglueEnds x u v R ∘ positiveEndChart q))
          (endBandCoord q z) := by
  have hT₂ : 2 ≤ max T 2 := le_max_right T 2
  have hfst (q : Puncture) : (endBandCoord q z).1 = (positiveEndCoord q z).1 := by
    rw [endBandCoord_apply]
  by_cases hN : ∃ q, endBandCoord q z ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  · -- On the neck of the end `q`, only the term of `q` survives.
    obtain ⟨q, hq⟩ := hN
    have hpos : 0 < (positiveEndCoord q z).1 := by
      rw [← hfst]
      linarith [hq.1.1]
    rw [Finset.sum_eq_single q (fun p _ hpq ↦ ?_) (by simp)]
    · have hφ := positiveEndChart_endBandCoord q (ne_endCenter hz q)
      set ζ := endBandCoord q z
      rw [indicator_of_mem hq, eq_inv_smul_iff₀ (positiveEndChartScale_pos q _).ne', ← hφ]
      exact positiveEndChartScale_smul_floerOperator_preglueEnds ω hH hHs hJp hJpe hx hxp hu hv
        hvp (by linarith) (by linarith [hq.1.1]) (by linarith [hq.1.2])
    · have hp : endBandCoord p z ∉ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1 := fun hp ↦ by
        have := fst_positiveEndCoord_nonpos_of_ne hpq.symm hpos
        linarith [hp.1.1, hfst p]
      rw [indicator_of_notMem hp, smul_zero]
  · -- Off the necks every term vanishes, and so does the capped Floer operator.
    push Not at hN
    rw [Finset.sum_eq_zero fun q _ ↦ by rw [indicator_of_notMem (hN q), smul_zero]]
    by_cases hbig : ∃ q, R + 1 < (positiveEndCoord q z).1
    · obtain ⟨q, hq⟩ := hbig
      exact floerOperator_preglueEnds_eq_zero_of_add_one_lt ω hH
        (fun q ↦ (hHs q).of_le (by norm_num)) hJv hx hxp hu hv hvp hvF (by linarith) hz hq
    · push Not at hbig
      refine floerOperator_preglueEnds_eq_zero_of_forall_lt ω hJp huF (by linarith) hz fun q ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hN q ⟨⟨by rw [hfst]; exact hlt, by rw [hfst]; exact hbig q⟩,
        Ico_subset_Icc_self (endBandCoord_mem q z).2⟩

/-- **The pre-gluing error on the neck of one end.** If `u ∘ φ'_q` and the map `v_q` converge to
the orbit `x_q` exponentially and solve, beyond the height `max T 2` of the end, the Floer equation
of the end, as the end of a Floer pair of pants and the end of a negative PSS plane do, then for
every large `R` the cylindrical Floer operator of the end along the pair of pants pre-glued at `q`,
read in the positive end chart, is at most `C' e^{-κ R}` on the neck
`(max T 2, 2R - max T 2) × [0, 1]`. -/
private theorem exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_plane
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {Jp : ℝ × ℝ → V → AlmostComplexStructure V} {q : Puncture}
    {Jv : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)) {T : ℝ}
    (hJpe : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → Jp (positiveEndChart q ζ) = Je ζ.2)
    (hJve : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T → Jv ζ = Je ζ.2) {xq : ℝ → V}
    (hx : ∀ t, HasDerivAt xq (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xq t)) t)
    (hxp : Periodic xq 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) {vq : ℝ × ℝ → V}
    (hv : ContDiff ℝ 1 vq) (hvp : ∀ s, Periodic (fun t ↦ vq (s, t)) 1)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jp z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hvF : ∀ y, ω.floerOperator (fun z y ↦ (Jv z y).toLinearMap.toContinuousLinearMap)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) vq y = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - xq t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xq t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖vq (s, t) - xq t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ vq (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (xq t))‖ ≤
          C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop, ∀ ζ ∈ Ioo (max T 2) (2 * R - max T 2) ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) (preglueEnd q xq u vq R ∘ positiveEndChart q)
        ζ‖ ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_Iio q
    (T := max T 2) (T' := -max T 2) (contDiff_uncurry_positiveEndHamiltonian (hHs q)) hJe hx hxp
    hκ ((eventually_gt_atTop 0).mono fun s hs t _ ↦ ((contDiffAt_positiveEndChart_of_contDiffOn
      hu hs).comp _ (contDiff_positiveEndChart q 1).contDiffAt).differentiableAt one_ne_zero)
    hux hdux
    (fun ζ hζ ↦ floerOperator_comp_positiveEndChart_eq_zero_of_le ω (hH q) (hHs q) hJpe
      (fun _ _ _ ↦ ⟨rfl, rfl⟩) hu huF hζ.1.le)
    (Eventually.of_forall fun s t _ ↦ (hv.differentiable one_ne_zero) (s, t)) hvx hdvx hvp
    (fun y hy ↦ floerOperator_plane_eq_zero_of_lt ω hH hJve hvF hy.1)
  exact ⟨C', hC'.mono fun R hR ζ hζ ↦ hR ζ ⟨⟨hζ.1.1, by linarith [hζ.1.2]⟩, hζ.2⟩⟩

/-- **The scaled end error on a neck is bounded.** On the neck `N = [R - 1, R + 1] × [0, 1]` of the
end `q`, with `R ≥ T + 2` and `T ≥ 2`, the scaled end error of the pair of pants pre-glued at all
three ends is at most `(1 + M) c` when the cylindrical Floer operator of the end along the pair of
pants pre-glued at `q` is at most `c` on the neck `(T, 2R - T) × [0, 1]` and the end structures
along it are at most `M` on `N`. -/
private theorem norm_scaledEndError_preglueEnds_le (ω : SymplecticForm V)
    {Je : ℝ → V → V →L[ℝ] V} {q : Puncture} {T c M : ℝ} (hT : 2 ≤ T) (hRT : T + 2 ≤ R)
    (hc : ∀ ζ ∈ Ioo T (2 * R - T) ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
        (preglueEnd q (x q) u (v q) R ∘ positiveEndChart q) ζ‖ ≤ c)
    (hM : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
      ‖Je ζ.2 ((preglueEnd q (x q) u (v q) R ∘ positiveEndChart q) ζ)‖ ≤ M)
    {ζ : ℝ × ℝ} (hζ : ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) :
    ‖scaledEndError ω q Je (positiveEndHamiltonian H q)
      (preglueEnds x u v R ∘ positiveEndChart q) ζ‖ ≤ (1 + max M 0) * c := by
  have heq := preglueEnds_comp_positiveEndChart_eventuallyEq (x := x) (u := u) (v := v)
    (R := R) (q := q) (by linarith [hζ.1.1] : (0 : ℝ) < ζ.1) (by linarith)
  have hF : ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2) (preglueEnds x u v R ∘ positiveEndChart q) ζ =
      ω.floerOperator (fun p ↦ Je p.2) (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2)
        (preglueEnd q (x q) u (v q) R ∘ positiveEndChart q) ζ := by
    rw [floerOperator_def, floerOperator_def, heq.fderiv_eq, heq.eq_of_nhds]
  refine (norm_scaledEndError_le ω q Je _ _ ((?_ : ‖Je ζ.2
    ((preglueEnds x u v R ∘ positiveEndChart q) ζ)‖ ≤ M).trans (le_max_left _ 0))).trans ?_
  · rw [heq.eq_of_nhds]
    exact hM ζ hζ
  · rw [hF]
    exact mul_le_mul_of_nonneg_left (hc ζ ⟨⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩, hζ.2⟩)
      (by positivity)

/-- **The capped pre-gluing error, end by end.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnds_le`, there
are constants `c_q` such that for every large `R` the capped Floer operator of the pre-glued map
`w_R` is almost everywhere on `S` the sum over the ends `q` of `λ⁻¹ 1_N Φ_q` read in the band
coordinates of `q`, where `N = [R - 1, R + 1] × [0, 1]` is the neck and the scaled end error `Φ_q`
of `w_R ∘ φ'_q` is continuous on `N` and at most `c_q e^{-κ R}` there. -/
private theorem exists_eventually_ae_eq_sum_and_norm_scaledEndError_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {Jp : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jv : Puncture → ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, Continuous (uncurry fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap))
    (hJp : ∀ R z, (∀ q, (positiveEndCoord q z).1 ≤ 2 * R - 2) → J R z = Jp z)
    (hJv : ∀ R q y, 2 - 2 * R ≤ y.1 → J R (positiveEndChart q (y + (2 * R, 0))) = Jv q y)
    {T : ℝ} (hJpe : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → Jp (positiveEndChart q ζ) = Je q ζ.2)
    (hJve : ∀ q (ζ : ℝ × ℝ), ζ.1 ≤ -T → Jv q ζ = Je q ζ.2)
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ∀ q, ContDiff ℝ 1 (v q)) (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jp z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hvF : ∀ q y, ω.floerOperator (fun z y ↦ (Jv q z y).toLinearMap.toContinuousLinearMap)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) (v q) y = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x q t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ q, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖v q (s, t) - x q t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ q, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (v q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (κ * s)) :
    ∃ c : Puncture → ℝ, ∀ᶠ R in atTop, 1 ≤ R ∧
      (∀ q, ContinuousOn
          (scaledEndError ω q (fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q) (preglueEnds x u v R ∘ positiveEndChart q))
          (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1,
          ‖scaledEndError ω q (fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q) (preglueEnds x u v R ∘ positiveEndChart q) ζ‖ ≤
            c q * Real.exp (-(κ * R))) ∧
      ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
            Complex.I) (preglueEnds x u v R) =ᵐ[volume.restrict thricePuncturedSphereReal]
        ∑ q, fun z ↦ (positiveEndChartScale q (endBandCoord q z))⁻¹ •
          (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
            (scaledEndError ω q (fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap)
              (positiveEndHamiltonian H q) (preglueEnds x u v R ∘ positiveEndChart q))
            (endBandCoord q z) := by
  have hHe (q : Puncture) := contDiff_uncurry_positiveEndHamiltonian (hHs q)
  have hx₁ (q : Puncture) : ContDiff ℝ 1 (x q) :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hHe q).of_le (by norm_num)) (hx q)
  have hT₂ : 2 ≤ max T 2 := le_max_right T 2
  -- On the neck of each end, the cylindrical Floer operator of the end along the pair of pants
  -- pre-glued at that end is at most `C' e^{-κ R}`, and the end structures are bounded there.
  have hneck (q : Puncture) := exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_plane ω
    hH hHs (hJe q) (hJpe q) (hJve q) (hx q) (hxp q) hu (hv q) (hvp q) huF (hvF q) hκ (hux q)
    (hdux q) (hvx q) (hdvx q)
  choose C' hC' using hneck
  have hbound (q : Puncture) := exists_eventually_norm_le_preglueEnd_comp (q := q) (hJe q)
    (hx₁ q).continuous (hxp q) (hvp q) hκ (hux q) (hvx q)
  choose M hM using hbound
  refine ⟨fun q ↦ (1 + max (M q) 0) * C' q, ?_⟩
  filter_upwards [eventually_all.2 hC', eventually_all.2 hM,
    eventually_ge_atTop (max T 2 + 2)] with R hR hMR hRT
  refine ⟨by linarith, fun q ↦ ⟨?_, fun ζ hζ ↦ ?_⟩, ?_⟩
  · exact (continuousOn_scaledEndError ω q (hJe q) ((hHe q).of_le (by norm_num))
      (isOpen_lt continuous_const continuous_fst : IsOpen {ζ : ℝ × ℝ | 0 < ζ.1})
      ((contDiffOn_preglueEnds hx₁ hxp hu hv hvp (by linarith)).comp
        (contDiff_positiveEndChart q 1).contDiffOn fun ζ hζ ↦
          positiveEndChart_mem_thricePuncturedSphereReal hζ)).mono
      fun ζ hζ ↦ show 0 < ζ.1 by linarith [hζ.1.1]
  · rw [mul_assoc]
    exact norm_scaledEndError_preglueEnds_le ω hT₂ hRT (hR q) (hMR q) hζ
  · -- The capped Floer operator is the sum of these terms at every point of `S`.
    filter_upwards [ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet] with z hz
    rw [Finset.sum_apply]
    exact floerOperator_preglueEnds_eq_sum ω hH hHs (hJp R) (hJv R) hJpe hx₁ hxp hu hv hvp huF hvF
      hRT hz

/-- If `f` is almost everywhere a finite sum `∑ i, g i` of functions in `Lᵖ`, `1 ≤ p`, with
`‖g i‖_p ≤ b i * e`, then `f` is in `Lᵖ` with `‖f‖_p ≤ (∑ i, b i) * e`. This closes both the `L²`
and the `Lᵖ` estimates of the capped pre-gluing error below. -/
private theorem memLp_and_toReal_eLpNorm_le_of_ae_eq_sum {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [Fintype ι] {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → E}
    {g : ι → α → E} (hfg : f =ᵐ[μ] ∑ i, g i) {b : ι → ℝ} {e : ℝ}
    (hg : ∀ i, MemLp (g i) p μ ∧ (eLpNorm (g i) p μ).toReal ≤ b i * e) :
    MemLp f p μ ∧ (eLpNorm f p μ).toReal ≤ (∑ i, b i) * e := by
  refine ⟨(memLp_finsetSum' _ fun i _ ↦ (hg i).1).ae_eq hfg.symm, ?_⟩
  rw [eLpNorm_congr_ae hfg]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ ↦ (hg i).1.eLpNorm_ne_top)
    (eLpNorm_sum_le hp)).trans ?_
  rw [ENNReal.toReal_sum fun i _ ↦ (hg i).1.eLpNorm_ne_top, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ (hg i).2

/-- **The capped pre-gluing error in `L²`.** Let `u` be `C¹` on `S = ℂ ∖ {0, 1}` and solve there
the Floer equation of the pair-of-pants perturbation of `C²` Hamiltonians `H_q` of period one, for
structures `J_p`, and for each end `q` let `v_q` be `C¹`, of period one in `t`, and solve on the
whole plane of end coordinates the Floer equation of the negative PSS plane with the end
Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`), for structures `J_v q`. Let `J_p`
beyond the height `T` of the end `q`, read in its positive end chart, and `J_v q` below the
height `-T` be a continuous family `J_e q (t)`, and let `x_q` be an orbit of `H'_q` of period one.
Suppose that `u ∘ φ'_q` converges to `x_q` in `C¹` at the exponential rate `κ > 0` as `s → ∞`,
and `v_q` as `s → -∞`. Let `J_R` be structures on the sphere which are `J_p` where every signed
longitudinal coordinate is at most `2R - 2`, and `J_v q` read through the positive end chart of `q`
translated by `2R`, as the structures of the capped comparison family are. Then for every large `R`
the Floer operator of the capped perturbation with neck length `2R - 4` and the structures `J_R`,
applied to the pair of pants pre-glued at all three ends `w_R = preglueEnds x u v R`, lies in
`L²(S)` and has `L²` norm at most `C' e^{-κ R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnds_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {Jp : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jv : Puncture → ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, Continuous (uncurry fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap))
    (hJp : ∀ R z, (∀ q, (positiveEndCoord q z).1 ≤ 2 * R - 2) → J R z = Jp z)
    (hJv : ∀ R q y, 2 - 2 * R ≤ y.1 → J R (positiveEndChart q (y + (2 * R, 0))) = Jv q y)
    {T : ℝ} (hJpe : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → Jp (positiveEndChart q ζ) = Je q ζ.2)
    (hJve : ∀ q (ζ : ℝ × ℝ), ζ.1 ≤ -T → Jv q ζ = Je q ζ.2)
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ∀ q, ContDiff ℝ 1 (v q)) (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jp z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hvF : ∀ q y, ω.floerOperator (fun z y ↦ (Jv q z y).toLinearMap.toContinuousLinearMap)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) (v q) y = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x q t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ q, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖v q (s, t) - x q t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ q, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (v q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
            Complex.I) (preglueEnds x u v R))
        2 (volume.restrict thricePuncturedSphereReal) ∧
      (eLpNorm (ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
            Complex.I) (preglueEnds x u v R))
        2 (volume.restrict thricePuncturedSphereReal)).toReal ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨c, hc⟩ := exists_eventually_ae_eq_sum_and_norm_scaledEndError_le ω hH hHs hJe hJp
    hJv hJpe hJve hx hxp hu hv hvp huF hvF hκ hux hdux hvx hdvx
  refine ⟨∑ q, 2 * c q, ?_⟩
  filter_upwards [hc] with R ⟨_, hΦ, hae⟩
  -- Each term `λ⁻¹ 1_N Φ_q` has `L²` norm at most `2 c_q e^{-κ R}`.
  have hG (q : Puncture) := memLp_and_eLpNorm_le_of_ae_eq_inv_smul_indicator q (hΦ q).1 (hΦ q).2
    EventuallyEq.rfl
  exact memLp_and_toReal_eLpNorm_le_of_ae_eq_sum one_le_two hae fun q ↦
    ⟨(hG q).1, (hG q).2.trans_eq (by ring)⟩

/-- **The capped pre-gluing error in `Lᵖ` of the cylindrical metric.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_memLp_and_eLpNorm_floerOperator_preglueEnds_le`, for every
exponent `1 ≤ p` and for every large `R`, the capped Floer operator of the pre-glued map
`w_R = preglueEnds x u v R`, read in the orthonormal frame of the cylindrical metric
`ρ (ds² + dt²)` of `S` as `ρ^(-1/2) F(w_R)`, lies in `Lᵖ(S, ρ ds dt)` with norm at most
`C' e^{-κ R}`. This is the small defect that the Newton iteration in the cylindrical metric needs to
correct `w_R` to a solution of the capped comparison datum; for a Floer cylinder glued at one end of
a pair of pants it is, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`. -/
theorem exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnds_le
    (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {Jp : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jv : Puncture → ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, Continuous (uncurry fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap))
    (hJp : ∀ R z, (∀ q, (positiveEndCoord q z).1 ≤ 2 * R - 2) → J R z = Jp z)
    (hJv : ∀ R q y, 2 - 2 * R ≤ y.1 → J R (positiveEndChart q (y + (2 * R, 0))) = Jv q y)
    {T : ℝ} (hJpe : ∀ q (ζ : ℝ × ℝ), T ≤ ζ.1 → Jp (positiveEndChart q ζ) = Je q ζ.2)
    (hJve : ∀ q (ζ : ℝ × ℝ), ζ.1 ≤ -T → Jv q ζ = Je q ζ.2)
    (hx : ∀ q t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hxp : ∀ q, Periodic (x q) 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ∀ q, ContDiff ℝ 1 (v q)) (hvp : ∀ q s, Periodic (fun t ↦ v q (s, t)) 1)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (Jp z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hvF : ∀ q y, ω.floerOperator (fun z y ↦ (Jv q z y).toLinearMap.toContinuousLinearMap)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) 1)
      (PSSPlane.negative.endComponent (positiveEndHamiltonian H q) Complex.I) (v q) y = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x q t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ q, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ q, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖v q (s, t) - x q t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ q, ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (v q) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t))‖ ≤
          C * Real.exp (κ * s))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
            Complex.I) (preglueEnds x u v R) z) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
      (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
            Complex.I) (preglueEnds x u v R) z) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
        C' * Real.exp (-(κ * R)) := by
  obtain ⟨c, hc⟩ := exists_eventually_ae_eq_sum_and_norm_scaledEndError_le ω hH hHs hJe hJp
    hJv hJpe hJve hx hxp hu hv hvp huF hvF hκ hux hdux hvx hdvx
  refine ⟨∑ q, (40 * Real.pi ^ 2) ^ p.toReal⁻¹ * (c q / (2 * Real.pi)), ?_⟩
  filter_upwards [hc] with R ⟨hR, hΦ, hae⟩
  -- Each term `ρ^(-1/2) λ⁻¹ 1_N Φ_q` has norm at most `(40π²)^(1/p) c_q e^{-κ R} / (2π)`.
  have hG (q : Puncture) := memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator q hR
    (hΦ q).1 (hΦ q).2 EventuallyEq.rfl p
  -- The area measure is absolutely continuous, so the decomposition holds for it.
  have hae' := (ConformalSobolev.areaMeasure_absolutelyContinuous (U := thricePuncturedSphereReal)
    (ρ := cylindricalWeight)).ae_eq hae
  have hsum : (fun z ↦ (√(cylindricalWeight z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedPerturbation 1 (2 * R - 4) H (Complex.equivRealProdCLM.symm z) y
            Complex.I) (preglueEnds x u v R) z) =ᵐ[ConformalSobolev.areaMeasure
        thricePuncturedSphereReal cylindricalWeight]
      ∑ q, fun z ↦ (√(cylindricalWeight z))⁻¹ • (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator
          (scaledEndError ω q (fun t y ↦ (Je q t y).toLinearMap.toContinuousLinearMap)
            (positiveEndHamiltonian H q) (preglueEnds x u v R ∘ positiveEndChart q))
          (endBandCoord q z) := by
    filter_upwards [hae'] with z hz
    rw [hz, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  exact memLp_and_toReal_eLpNorm_le_of_ae_eq_sum Fact.out hsum fun q ↦
    ⟨(hG q).1, (hG q).2.trans_eq (by ring)⟩

end SymplecticForm

end TauCeti
