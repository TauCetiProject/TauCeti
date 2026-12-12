/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Invariance
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiability of semigroup orbits

This file characterizes membership in the infinitesimal generator domain by right
differentiability of the orbit at zero. For a vector in the generator domain, it computes the
right derivative at every nonnegative time in the equivalent forms `A (S t x)` and `S t (A x)`.
It also proves that a generator-domain orbit has a derivative within the whole nonnegative
half-line, hence a two-sided derivative at positive times. An orbit that enters the generator
domain at a nonnegative time is differentiable at every later time, and
`StronglyContinuousSemigroup.hasDerivAt_realOperator_sub` reads such an orbit backwards from a
fixed time `t`: at `s < t`, `u ↦ S (t - u) y` has derivative `-S (t - s) (A y)`.

Finally, `StronglyContinuousSemigroup.slope_apply_realOperator_eq` rebases an orbit inside a
slope by the semigroup law, and
`StronglyContinuousSemigroup.hasDerivWithinAt_apply_realOperator_of_tendsto` differentiates an
orbit inside an operator family: the right derivative of `u ↦ F u (S u x)` at `s` is the sum of
the limit of the rebased orbit difference quotient pushed through `F u` and the right derivative
of `u ↦ F u (S s x)`.

## References

The argument follows Engel--Nagel, *One-Parameter Semigroups for Linear Evolution
Equations*, Lemma II.1.3(ii).
-/

public section

noncomputable section

open scoped Topology

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup


/-- At time zero, the right derivative of the orbit of a generator-domain vector is its
generator. -/
theorem realOperator_hasDerivWithinAt_zero (S : StronglyContinuousSemigroup X) (x : S.domain) :
    HasDerivWithinAt (fun s : ℝ => S.realOperator s (x : X))
      (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  unfold slope
  simpa [S.realOperator_zero_apply] using S.generator_tendsto x

/-- The orbit of a generator-domain vector is right-differentiable at time zero. -/
theorem realOperator_differentiableWithinAt_zero (S : StronglyContinuousSemigroup X)
    (x : S.domain) :
    DifferentiableWithinAt ℝ (fun s : ℝ => S.realOperator s (x : X)) (Set.Ici 0) 0 :=
  (S.realOperator_hasDerivWithinAt_zero x).differentiableWithinAt

/-- The right derivative at zero of the orbit of a generator-domain vector is its generator. -/
@[simp]
theorem realOperator_derivWithin_zero (S : StronglyContinuousSemigroup X) (x : S.domain) :
    derivWithin (fun s : ℝ => S.realOperator s (x : X)) (Set.Ici 0) 0 =
      S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩ :=
  (S.realOperator_hasDerivWithinAt_zero x).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- The orbit has right derivative `y` at zero exactly when its initial vector belongs to the
generator domain and the generator value is `y`. -/
theorem realOperator_hasDerivWithinAt_zero_iff (S : StronglyContinuousSemigroup X) (x y : X) :
    HasDerivWithinAt (fun s : ℝ => S.realOperator s x) y (Set.Ici 0) 0 ↔
      ∃ hx : x ∈ S.domain,
        S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩ = y := by
  constructor
  · intro h
    rw [hasDerivWithinAt_iff_tendsto_slope] at h
    unfold slope at h
    have ht : Filter.Tendsto (fun t => (1 / t) • (S.realOperator t x - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
      simpa [S.realOperator_zero_apply] using h
    have hx : x ∈ S.domain := (S.mem_domain_iff_tendsto x).2 ⟨y, ht⟩
    exact ⟨hx, S.generator_eq_of_tendsto hx ht⟩
  · rintro ⟨hx, hxy⟩
    rw [← hxy]
    exact S.realOperator_hasDerivWithinAt_zero ⟨x, hx⟩

/-- A vector belongs to the generator domain exactly when its orbit is right-differentiable
at time zero. -/
theorem mem_domain_iff_differentiableWithinAt_realOperator_zero
    (S : StronglyContinuousSemigroup X) (x : X) :
    x ∈ S.domain ↔
      DifferentiableWithinAt ℝ (fun s : ℝ => S.realOperator s x) (Set.Ici 0) 0 := by
  constructor
  · intro hx
    exact S.realOperator_differentiableWithinAt_zero ⟨x, hx⟩
  · intro hx
    obtain ⟨y, hy⟩ := hx
    have hy' := hy.hasDerivWithinAt
    refine (S.mem_domain_iff_tendsto x).2 ⟨y 1, ?_⟩
    rw [hasDerivWithinAt_iff_tendsto_slope] at hy'
    unfold slope at hy'
    simpa [S.realOperator_zero_apply] using hy'

/-! ## Right derivatives at nonnegative times -/

/-- Rebase a real-time orbit at an earlier nonnegative time. -/
theorem realOperator_apply_eq_sub_apply (S : StronglyContinuousSemigroup X)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (x : X) :
    S.realOperator t x = S.realOperator (t - s) (S.realOperator s x) := by
  rw [← S.realOperator_add_apply (t - s) s (sub_nonneg.mpr ht) hs, sub_add_cancel]

/-- **Rebasing a semigroup orbit inside a slope.** For any family `F` of operators and nonnegative
times `0 ≤ s ≤ u`, the slope at `s` of `u ↦ F u (S u x)` splits, by the semigroup law
`S u x = S (u - s) (S s x)`, into the difference quotient of the orbit of `S s x` rebased at `s`
and pushed through `F u`, plus the slope of `u ↦ F u (S s x)`. -/
theorem slope_apply_realOperator_eq (S : StronglyContinuousSemigroup X) (F : ℝ → X →L[ℝ] X)
    (x : X) {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) :
    slope (fun v : ℝ => F v (S.realOperator v x)) s u =
      F u ((u - s)⁻¹ • (S.realOperator (u - s) (S.realOperator s x) - S.realOperator s x)) +
        slope (fun v : ℝ => F v (S.realOperator s x)) s u := by
  have hSu := S.realOperator_apply_eq_sub_apply hs hu x
  simp only [slope_def_module, hSu, map_smul, map_sub, smul_sub]
  abel

/-- **Differentiating an orbit inside an operator family.** At a nonnegative time `s`, if the
difference quotient of the orbit of `S s x`, rebased at `s` and pushed through `F u`, converges to
`b`, and `u ↦ F u (S s x)` has right derivative `c` at `s`, then `u ↦ F u (S u x)` has right
derivative `b + c` at `s`.  With `F ≡ id` and `S s x` in the generator domain this specialises to
`realOperator_hasDerivWithinAt`; generator uniqueness takes `F u = S' (t - u)` for a second
semigroup `S'`. -/
theorem hasDerivWithinAt_apply_realOperator_of_tendsto (S : StronglyContinuousSemigroup X)
    (F : ℝ → X →L[ℝ] X) (x : X) {s : ℝ} (hs : 0 ≤ s) {b c : X}
    (hquot : Filter.Tendsto (fun u : ℝ =>
      F u ((u - s)⁻¹ • (S.realOperator (u - s) (S.realOperator s x) - S.realOperator s x)))
      (𝓝[>] s) (𝓝 b))
    (hslope : HasDerivWithinAt (fun v : ℝ => F v (S.realOperator s x)) c (Set.Ici s) s) :
    HasDerivWithinAt (fun u : ℝ => F u (S.realOperator u x)) (b + c) (Set.Ici s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hslope ⊢
  refine (hquot.add hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (S.slope_apply_realOperator_eq F x hs hu.le).symm

/-- At every nonnegative time, if the evolved vector belongs to the generator domain, then the
right derivative of the orbit is the generator evaluated on that evolved vector. -/
theorem realOperator_hasDerivWithinAt (S : StronglyContinuousSemigroup X)
    {x : X} {t : ℝ} (ht : 0 ≤ t) (hxt : S.realOperator t x ∈ S.domain) :
    HasDerivWithinAt (fun s : ℝ => S.realOperator s x)
      (S.generator ⟨S.realOperator t x, by rw [S.generator_domain]; exact hxt⟩)
      (Set.Ici t) t := by
  have h := S.hasDerivWithinAt_apply_realOperator_of_tendsto (fun _ => ContinuousLinearMap.id ℝ X)
    x ht (by simpa only [ContinuousLinearMap.id_apply] using
      S.generator_tendsto_comp_sub_const ⟨S.realOperator t x, hxt⟩ t)
    (hasDerivWithinAt_const t (Set.Ici t) _)
  simpa only [ContinuousLinearMap.id_apply, add_zero] using h

/-- At every nonnegative time, the right derivative of the orbit is the semigroup operator
applied to the generator. -/
theorem realOperator_hasDerivWithinAt_map_generator
    (S : StronglyContinuousSemigroup X) (x : S.domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => S.realOperator s (x : X))
      (S.realOperator t (S.generator ⟨x, by
        rw [S.generator_domain]
        exact x.property⟩)) (Set.Ici t) t := by
  rw [← S.realOperator_generator_map x]
  exact S.realOperator_hasDerivWithinAt ht (S.realOperator_mem_domain x.property)

/-! ## Derivatives within the nonnegative half-line -/

private theorem realOperator_eq_add_integral_map_generator (S : StronglyContinuousSemigroup X)
    [CompleteSpace X] (x : S.domain) {s : ℝ} (hs : 0 ≤ s) :
    S.realOperator s (x : X) = (x : X) + ∫ u in (0 : ℝ)..s,
      S.realOperator u (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) := by
  let z : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  have hzint : IntervalIntegrable (fun u : ℝ => S.realOperator u z)
      MeasureTheory.volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hs] using
      (S.realOperator_continuousOn_Ici z).mono (fun _ (hu : _ ∈ Set.Icc 0 s) => hu.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    ((S.realOperator_continuousOn_Ici x).mono Set.Icc_subset_Ici_self)
    (fun u hu => (S.realOperator_hasDerivWithinAt_map_generator x hu.1.le).mono
      Set.Ioi_subset_Ici_self) hzint
  rw [hftc, S.realOperator_zero_apply]
  abel

/-- On the nonnegative half-line, the orbit of a generator-domain vector has derivative equal
to the generator evaluated on the evolved vector. At positive times this is a two-sided
derivative; only the derivative at zero is one-sided. -/
theorem realOperator_hasDerivWithinAt_Ici (S : StronglyContinuousSemigroup X)
    [CompleteSpace X] (x : S.domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => S.realOperator s (x : X))
      (S.generator ⟨S.realOperator t x, by
        rw [S.generator_domain]
        exact S.realOperator_mem_domain x.property⟩) (Set.Ici 0) t := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa only [S.realOperator_zero_apply] using S.realOperator_hasDerivWithinAt_zero x
  let z : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  let g : ℝ → X := fun s => (x : X) + ∫ u in (0 : ℝ)..s, S.realOperator u z
  have horbit : ∀ s : ℝ, 0 ≤ s → S.realOperator s (x : X) = g s := by
    intro s hs
    simpa only [g, z] using S.realOperator_eq_add_integral_map_generator x hs
  have hg : HasDerivWithinAt g (S.realOperator t z) (Set.Ici 0) t := by
    have hzint : IntervalIntegrable (fun u : ℝ => S.realOperator u z)
        MeasureTheory.volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le ht.le] using
        (S.realOperator_continuousOn_Ici z).mono (by
          intro u hu
          exact hu.1)
    have hcont := (S.continuous_realOperator_apply z).continuousAt (x := t)
    have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume)
      isOpen_Ioi ((S.realOperator_continuousOn_Ici z).mono Set.Ioi_subset_Ici_self) t ht
    have hint := intervalIntegral.integral_hasDerivAt_right hzint hmeas hcont
    have h := ((hasDerivAt_const t (x : X)).add hint).hasDerivWithinAt (s := Set.Ici 0)
    exact h.congr (fun _ _ => rfl) rfl |>.congr_deriv (zero_add _)
  -- Finally transfer the derivative from `g` back to the orbit and commute the generator.
  rw [S.realOperator_generator_map x]
  exact hg.congr (fun s hs => horbit s hs) (horbit t ht.le)

/-- Once an orbit reaches the generator domain, its derivative at each later time is
the generator applied to the evolved vector. -/
theorem hasDerivAt_realOperator_of_mem_domain (S : StronglyContinuousSemigroup X)
    [CompleteSpace X] {x : X} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hx : S.realOperator s x ∈ S.domain) :
    HasDerivAt (fun r : ℝ ↦ S.realOperator r x)
      (S.generator ⟨S.realOperator t x, by
        rw [S.generator_domain]
        rw [S.realOperator_apply_eq_sub_apply hs hst.le]
        exact S.realOperator_mem_domain hx⟩) t := by
  let y : S.domain := ⟨S.realOperator s x, hx⟩
  have hp : 0 < t - s := sub_pos.mpr hst
  have h := (S.realOperator_hasDerivWithinAt_Ici y hp.le).hasDerivAt (Ici_mem_nhds hp)
  have hshift := h.scomp t ((hasDerivAt_id t).sub_const s)
  simp only [Function.comp_def, id_eq, one_smul] at hshift
  have heq : (fun r : ℝ ↦ S.realOperator r x) =ᶠ[𝓝 t]
      (fun r ↦ S.realOperator (r - s) y) := by
    filter_upwards [eventually_gt_nhds hst] with r hr using
      S.realOperator_apply_eq_sub_apply hs hr.le x
  exact (hshift.congr_of_eventuallyEq heq).congr_deriv
    (congrArg S.generator (Subtype.ext (S.realOperator_apply_eq_sub_apply hs hst.le x).symm))

/-- The orbit of a generator-domain vector is right-differentiable at every time. -/
theorem realOperator_differentiableWithinAt (S : StronglyContinuousSemigroup X)
    (x : S.domain) (t : ℝ) :
    DifferentiableWithinAt ℝ (fun s : ℝ => S.realOperator s (x : X)) (Set.Ici t) t := by
  rcases le_or_gt 0 t with ht | ht
  · exact (S.realOperator_hasDerivWithinAt ht
      (S.realOperator_mem_domain x.property)).differentiableWithinAt
  · -- before time `0` the orbit is constant
    refine (differentiableWithinAt_const (x : X)).congr_of_eventuallyEq ?_
      (S.realOperator_of_nonpos_apply ht.le _)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ht)] with s hs
    exact S.realOperator_of_nonpos_apply hs.le _

/-- The right derivative of an orbit at a nonnegative time is the generator evaluated on the
evolved vector, provided that vector belongs to the generator domain. -/
theorem realOperator_derivWithin (S : StronglyContinuousSemigroup X)
    {x : X} {t : ℝ} (ht : 0 ≤ t) (hxt : S.realOperator t x ∈ S.domain) :
    derivWithin (fun s : ℝ => S.realOperator s x) (Set.Ici t) t =
      S.generator ⟨S.realOperator t x, by rw [S.generator_domain]; exact hxt⟩ :=
  (S.realOperator_hasDerivWithinAt ht hxt).derivWithin (uniqueDiffWithinAt_Ici t)

/-- The right derivative of the orbit at a nonnegative time is the semigroup operator applied
to the generator. -/
theorem realOperator_derivWithin_map_generator (S : StronglyContinuousSemigroup X)
    (x : S.domain) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s : ℝ => S.realOperator s (x : X)) (Set.Ici t) t =
      S.realOperator t (S.generator ⟨x, by
        rw [S.generator_domain]
        exact x.property⟩) :=
  (S.realOperator_hasDerivWithinAt_map_generator x ht).derivWithin
    (uniqueDiffWithinAt_Ici t)

/-- On the whole nonnegative half-line, the derivative of a generator-domain orbit is the
orbit of its generator. In particular, the derivative at zero is a right derivative. -/
@[simp] theorem realOperator_derivWithin_Ici (S : StronglyContinuousSemigroup X) [CompleteSpace X]
    (x : S.domain) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s : ℝ => S.realOperator s (x : X)) (Set.Ici 0) t =
      S.realOperator t (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) := by
  rw [(S.realOperator_hasDerivWithinAt_Ici x ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht), S.realOperator_generator_map x]

/-- **The backwards orbit of a domain point.** Reading the orbit of `y ∈ D(A)` backwards from a
fixed time `t`, the derivative at `s < t` is the negative of the generator transported along the
remaining time `t - s`. -/
theorem hasDerivAt_realOperator_sub [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {t s : ℝ} (hrpos : 0 < t - s) {y a : X} (hy : y ∈ S.generator.domain)
    (hSa : S.generator ⟨y, hy⟩ = a) :
    HasDerivAt (fun u : ℝ => S.realOperator (t - u) y) (-(S.realOperator (t - s) a)) s := by
  have hyS : y ∈ S.domain := by rwa [S.generator_domain] at hy
  have hpsi : HasDerivAt (fun u : ℝ => S.realOperator u y) (S.realOperator (t - s) a) (t - s) := by
    have h := S.realOperator_hasDerivWithinAt_Ici ⟨y, hyS⟩ hrpos.le
    rw [S.realOperator_generator_map ⟨y, hyS⟩] at h
    simp only [hSa] at h
    exact h.hasDerivAt (Ici_mem_nhds hrpos)
  exact HasDerivAt.comp_const_sub t s hpsi

end StronglyContinuousSemigroup

end TauCeti.Semigroups
