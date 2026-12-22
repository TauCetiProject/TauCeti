/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import TauCeti.MeasureTheory.Integral.FaceExpansion
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Face expansion of a Mihlin symbol on a Whitney cube

Let `D` be a Mihlin family (`TauCeti.IsMihlinFamily`) whose symbol `D ∅` is continuous on an open
dyadic Whitney cube `Q` of side `ℓ = 2 ^ k` and lower corner `a`. On `Q` the derivatives `D A` are
defined off finitely many coordinate cuts, and they may jump across these cuts and across the faces
of `Q`. This file writes the symbol at every point `ξ` of the open cube as
```text
D ∅ ξ = ∑ A, ℓ ^ |A| • ∫ t ∈ [0, 1]^d, 1{a i + ℓ t i ≤ ξ i for i ∈ A} T A (face point of t),
```
where the face point has the coordinates `a i + ℓ t i` for `i ∈ A` and `a i` otherwise, and
`T A` is the trace of `D A` from the regular points of `Q`
(`TauCeti.IsMihlinFamily.tendsto_extendFrom`). For almost every `t` the coordinates of the face
point in `A` are regular, and the trace is the limit of `D A` from inside `Q`; the coordinates
outside `A` lie on the lower faces of `Q`, where `D A` need not extend continuously to the
neighbouring cubes. Since `ξ` enters only through the cut-off, this writes the symbol localized to
`Q` as an integral of rectangular frequency projections weighted by its traced mixed derivatives,
which turns Mihlin bounds into localized multiplier bounds.

## Main statements

* `TauCeti.IsMihlinFamily.tendsto_extendFrom`: the traces of a Mihlin family on the closed Whitney
  cube.
* `TauCeti.IsMihlinFamily.norm_extendFrom_le`,
  `TauCeti.IsMihlinFamily.aestronglyMeasurable_extendFrom_piecewise`: the traces are bounded by
  the Mihlin bounds and measurable on the faces.
* `TauCeti.IsMihlinFamily.eq_sum_smul_setIntegral_extendFrom`: the face expansion of the symbol on
  an open Whitney cube.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

namespace IsMihlinFamily

variable {p : ℝ} {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
  {D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y} {C : Finset ι → ℝ≥0} {k : ℤ} {s : ι → Fin 4}

/-- The points of an open Whitney cube with no coordinate on a cut of the cube are regular. -/
private theorem toLp_mem_mihlinRegularSet (hs : s ∈ dyadicWhitneyShapes) {x : ι → ℝ}
    (hx : x ∈ univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)) :
    WithLp.toLp 2 x ∈ mihlinRegularSet cuts :=
  mem_mihlinRegularSet.2 ⟨k, s, hs, by
    rw [interior_dyadicCube]
    exact fun i hi ↦ (hx i hi).1, fun i ↦ by simpa using (hx i (mem_univ i)).2⟩

/-- On a Whitney cube of side `2 ^ k`, the derivative `D A` is bounded by
`C A / (2 ^ k) ^ |A|`. -/
private theorem norm_le_of_mem_pi (hp : 0 < p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes) (A : Finset ι) {x : ι → ℝ}
    (hx : x ∈ univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)) :
    ‖D A (WithLp.toLp 2 x)‖ ≤ C A / ((2 : ℝ) ^ k) ^ A.card := by
  have hreg := toLp_mem_mihlinRegularSet hs hx
  have hT := (hD.radBound A (WithLp.toLp 2 x)).norm_le hp ⟨0, by simpa using hreg, rfl⟩
  simp only [zpow_zero, one_smul, WithLp.ofLp_toLp, norm_smul, norm_pow, norm_norm] at hT
  -- Every point of the Whitney cube has a coordinate of modulus at least `2 ^ k`.
  obtain ⟨i, hi⟩ := exists_coordinate_separated_dyadicWhitneyCube hs
  have hxQ : x ∈ dyadicCube k (dyadicWhitneyPosition s) := by
    refine interior_subset ?_
    rw [interior_dyadicCube]
    exact fun j hj ↦ (hx j hj).1
  have hlow : (2 : ℝ) ^ k ≤ ‖x‖ :=
    (hi k x hxQ).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
  rw [le_div_iff₀ (by positivity)]
  calc ‖D A (WithLp.toLp 2 x)‖ * ((2 : ℝ) ^ k) ^ A.card
      ≤ ‖D A (WithLp.toLp 2 x)‖ * ‖x‖ ^ A.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow _) (norm_nonneg _)
    _ ≤ C A := by rw [mul_comm]; exact hT

omit [Fintype ι] in
/-- The coordinate line through `x` in `ι → ℝ` is the coordinate line through `WithLp.toLp 2 x`
in `EuclideanSpace ℝ ι`. -/
private theorem toLp_add_smul_single (x : ι → ℝ) (i : ι) (t : ℝ) :
    WithLp.toLp 2 (x + t • Pi.single i 1) = WithLp.toLp 2 x + t • EuclideanSpace.single i 1 := by
  ext j
  simp [Pi.single_apply]

/-- The hypotheses of `TauCeti.tendsto_extendFrom_of_hasDerivAt` for a Mihlin family on a
Whitney cube, in the coordinates of `ι → ℝ`: `D ∅` is continuous on the open cube, and at the
points of the cube with no coordinate on a cut, each `D A` is continuous, has partial derivative
`D (insert i A)` in each coordinate `i ∉ A` and is bounded by `C A / (2 ^ k) ^ |A|`. -/
private theorem face_expansion_hypotheses (hp : 0 < p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ContinuousOn (D ∅) (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s)))) :
    ContinuousOn (fun y ↦ D ∅ (WithLp.toLp 2 y))
        (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
          ((dyadicWhitneyPosition s i + 1) * 2 ^ k)) ∧
      (∀ A, ContinuousOn (fun y ↦ D A (WithLp.toLp 2 y))
        (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
          ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))) ∧
      (∀ A, ∀ i ∉ A, ∀ x ∈ univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
          ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ),
        HasDerivAt (fun t ↦ D A (WithLp.toLp 2 (update x i t))) (D (insert i A) (WithLp.toLp 2 x))
          (x i)) ∧
      ∀ A, ∃ M, ∀ x ∈ univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
          ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ),
        ‖D A (WithLp.toLp 2 x)‖ ≤ M :=
  ⟨h0.comp (PiLp.continuous_toLp 2 _).continuousOn fun y hy ↦ by
      simpa [interior_dyadicCube] using hy,
    fun A ↦ (hD.continuousOn A).comp (PiLp.continuous_toLp 2 _).continuousOn
      fun _ hy ↦ toLp_mem_mihlinRegularSet hs hy,
    fun A i hi x hx ↦ HasLineDerivAt.hasDerivAt_update (f := fun y ↦ D A (WithLp.toLp 2 y)) <|
      (hD.hasDerivAt A i hi _ (toLp_mem_mihlinRegularSet hs hx)).hasLineDerivAt_of_add_smul
        (c := 0) (Eventually.of_forall fun t ↦ by rw [zero_add, toLp_add_smul_single]),
    fun A ↦ ⟨_, fun _ hx ↦ norm_le_of_mem_pi hp hD hs A hx⟩⟩

variable [CompleteSpace Y]

/-- **Traces of a Mihlin family on a closed Whitney cube.** Let `D` be a Mihlin family at an
exponent `0 < p` whose symbol `D ∅` is continuous on the open Whitney cube `Q` of scale `k` and
noncentral shape `s`. At every point `x` of the closed cube whose coordinates in `A` are interior
and off the cuts of `Q`, the derivative `D A` has a limit from the regular points of `Q`, its trace
`extendFrom`. The coordinates of `x` outside `A` may lie on the faces of `Q` or on its cuts. -/
theorem tendsto_extendFrom (hp : 0 < p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ContinuousOn (D ∅) (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    {A : Finset ι} {x : ι → ℝ}
    (hx : x ∈ Icc (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      (fun i ↦ ((dyadicWhitneyPosition s i : ℝ) + 1) * 2 ^ k))
    (hxA : ∀ i ∈ A, x i ∈ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)) :
    Tendsto (fun y ↦ D A (WithLp.toLp 2 y))
      (𝓝[univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
        ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)] x)
      (𝓝 (extendFrom (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
        ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))
          (fun y ↦ D A (WithLp.toLp 2 y)) x)) :=
  let ⟨h1, h2, h3, h4⟩ := face_expansion_hypotheses hp hD hs h0
  tendsto_extendFrom_of_hasDerivAt (D := fun B y ↦ D B (WithLp.toLp 2 y)) h1 h2 h3 h4 hx hxA

/-- **Bound for the traces of a Mihlin family.** In the setting of
`TauCeti.IsMihlinFamily.tendsto_extendFrom`, at every point of the closed Whitney cube of side
`2 ^ k` whose coordinates in `A` are interior and off the cuts, the trace of `D A` is bounded by
`C A / (2 ^ k) ^ |A|`. -/
theorem norm_extendFrom_le (hp : 0 < p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ContinuousOn (D ∅) (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    {A : Finset ι} {x : ι → ℝ}
    (hx : x ∈ Icc (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      (fun i ↦ ((dyadicWhitneyPosition s i : ℝ) + 1) * 2 ^ k))
    (hxA : ∀ i ∈ A, x i ∈ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)) :
    ‖extendFrom (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
        ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))
      (fun y ↦ D A (WithLp.toLp 2 y)) x‖ ≤ C A / ((2 : ℝ) ^ k) ^ A.card :=
  let ⟨h1, h2, h3, h4⟩ := face_expansion_hypotheses hp hD hs h0
  norm_extendFrom_le_of_hasDerivAt (D := fun B y ↦ D B (WithLp.toLp 2 y)) h1 h2 h3 h4
    (fun _ ↦ mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))
    (fun _ hy ↦ norm_le_of_mem_pi hp hD hs A hy) hx hxA

/-- **Measurability of the traces of a Mihlin family on the faces.** In the setting of
`TauCeti.IsMihlinFamily.eq_sum_smul_setIntegral_extendFrom`, the trace of `D A` at the face point
with coordinates `a i + 2 ^ k * t i` for `i ∈ A` and `a i` otherwise, where `a` is the lower corner
of the Whitney cube, is almost everywhere strongly measurable in `t` on the unit cube. -/
theorem aestronglyMeasurable_extendFrom_piecewise (hp : 0 < p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ContinuousOn (D ∅) (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    (A : Finset ι) :
    AEStronglyMeasurable (fun t ↦
      extendFrom (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
          ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))
        (fun y ↦ D A (WithLp.toLp 2 y))
        (A.piecewise (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i)
          fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k))
      (volume.restrict (Icc (0 : ι → ℝ) 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := face_expansion_hypotheses hp hD hs h0
  have h := aestronglyMeasurable_extendFrom_piecewise_of_hasDerivAt
    (D := fun B y ↦ D B (WithLp.toLp 2 y)) h1 h2 h3 h4
    (fun _ ↦ mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)) A
  have hside (i : ι) : ((dyadicWhitneyPosition s i : ℝ) + 1) * 2 ^ k -
      (dyadicWhitneyPosition s i : ℝ) * 2 ^ k = 2 ^ k := by ring
  simpa only [hside] using h

/-- **Face expansion of a Mihlin symbol on a Whitney cube.** Let `D` be a Mihlin family at an
exponent `0 < p` whose symbol `D ∅` is continuous on the open Whitney cube `Q` of side `ℓ = 2 ^ k`,
lower corner `a` and noncentral shape `s`. Then at every point `ξ` of `Q`, `D ∅ ξ` is the sum
over the coordinate sets `A` of `ℓ ^ |A|` times the integral, over the unit cube, of the trace of
`D A` from the regular points of `Q` (`TauCeti.IsMihlinFamily.tendsto_extendFrom`) at the face
point with coordinates `a i + ℓ t i` for `i ∈ A` and `a i` otherwise, cut off at `ξ`. -/
theorem eq_sum_smul_setIntegral_extendFrom (hp : 0 < p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ContinuousOn (D ∅) (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    {ξ : EuclideanSpace ℝ ι}
    (hξ : WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s))) :
    D ∅ ξ = ∑ A : Finset ι, ((2 : ℝ) ^ k) ^ A.card • ∫ t in Icc (0 : ι → ℝ) 1,
      if ∀ i ∈ A, (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i ≤ ξ i then
        extendFrom (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
            ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))
          (fun y ↦ D A (WithLp.toLp 2 y))
          (A.piecewise (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i)
            fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
      else 0 := by
  rw [interior_dyadicCube] at hξ
  obtain ⟨h1, h2, h3, h4⟩ := face_expansion_hypotheses hp hD hs h0
  have h := eq_sum_smul_setIntegral_Icc_extendFrom_of_hasDerivAt
    (D := fun B y ↦ D B (WithLp.toLp 2 y)) h1 h2 h3 h4 hξ
  have hside (i : ι) : ((dyadicWhitneyPosition s i : ℝ) + 1) * 2 ^ k -
      (dyadicWhitneyPosition s i : ℝ) * 2 ^ k = 2 ^ k := by ring
  simpa only [WithLp.toLp_ofLp, hside, Finset.prod_const] using h

end IsMihlinFamily

end TauCeti
