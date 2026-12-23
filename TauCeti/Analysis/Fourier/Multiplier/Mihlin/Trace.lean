/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.FaceExpansion
import TauCeti.Topology.Instances.Real.CountableCompl

/-!
# Rademacher bounds for dyadic Mihlin traces

The traces of mixed derivatives on corresponding faces of dyadic Whitney cubes retain
the Rademacher bound of the derivatives. The weight is the side length to the order of
the derivative. This supplies the coefficient bounds needed to integrate randomized rectangular
frequency projections in the face expansion.

Traces are taken from the chosen cube, so jumps between adjacent cubes are allowed.
Coordinates in the derivative set must be interior and avoid the cuts at every scale.
All scales are approached through the same normalized points, avoiding the countable
union of their rescaled cuts.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti.IsMihlinFamily

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {p : ℝ} {cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ}
  {D : Finset ι → EuclideanSpace ℝ ι → X →L[ℂ] Y} {C : Finset ι → ℝ≥0}
  {s : ι → Fin 4}

private def commonRegularBox (cuts : ℤ → (ι → Fin 4) → ι → Finset ℝ)
    (s : ι → Fin 4) : Set (ι → ℝ) :=
  univ.pi fun i ↦ Ioo (dyadicWhitneyPosition s i : ℝ) (dyadicWhitneyPosition s i + 1) \
    ⋃ k : ℤ, (fun t : ℝ ↦ t * 2 ^ k) ⁻¹' (cuts k s i : Set ℝ)

omit [Fintype ι] [DecidableEq ι] in
private theorem mul_mem_regularBox {y : ι → ℝ} (hy : y ∈ commonRegularBox cuts s) (k : ℤ) :
    (fun i ↦ y i * 2 ^ k) ∈ univ.pi fun i ↦
      Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
        ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ) := by
  intro i _
  have hi := hy i (mem_univ i)
  refine ⟨⟨mul_lt_mul_of_pos_right hi.1.1 (by positivity),
    mul_lt_mul_of_pos_right hi.1.2 (by positivity)⟩, fun hcut ↦ hi.2 ?_⟩
  exact mem_iUnion_of_mem k hcut

omit [Fintype ι] [DecidableEq ι] in
private theorem tendsto_mul_regularBox (x : ι → ℝ) (k : ℤ) :
    Tendsto (fun y : ι → ℝ ↦ fun i ↦ y i * 2 ^ k) (𝓝[commonRegularBox cuts s] x)
      (𝓝[univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
        ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)]
        (fun i ↦ x i * 2 ^ k)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(by fun_prop : Continuous
    (fun y : ι → ℝ ↦ fun i ↦ y i * 2 ^ k)).continuousAt.tendsto.mono_left
      inf_le_left, eventually_nhdsWithin_of_forall fun _ hy ↦ mul_mem_regularBox hy k⟩

private theorem smul_mem_regularSet (hs : s ∈ dyadicWhitneyShapes)
    {y : ι → ℝ} (hy : y ∈ commonRegularBox cuts s) (k : ℤ) :
    (2 : ℝ) ^ k • WithLp.toLp 2 y ∈ mihlinRegularSet cuts := by
  simpa only [← WithLp.toLp_smul, Pi.smul_def, smul_eq_mul, mul_comm] using
    toLp_mem_mihlinRegularSet hs (mul_mem_regularBox hy k)

variable [CompleteSpace Y]

/-- The side-length weighted traces of a Mihlin family on corresponding points of the
closed dyadic Whitney cubes have the same Rademacher bound as the weighted derivatives.
The coordinates in `A` are required to be interior and off the cuts at every scale;
the other coordinates may lie on the boundary or on cuts. -/
theorem radBound_extendFrom (hp : 1 ≤ p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ∀ k : ℤ, ContinuousOn (D ∅)
      (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    (A : Finset ι) {x : ι → ℝ}
    (hx : x ∈ Icc (fun i ↦ (dyadicWhitneyPosition s i : ℝ))
      (fun i ↦ (dyadicWhitneyPosition s i : ℝ) + 1))
    (hxA : ∀ k : ℤ, ∀ i ∈ A, x i * 2 ^ k ∈
      Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
        ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ)) :
    RadBound p (range fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ A.card •
      extendFrom (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
          ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))
        (fun y ↦ D A (WithLp.toLp 2 y)) (fun i ↦ x i * 2 ^ k)) (C A) := by
  classical
  let U := commonRegularBox cuts s
  have hU : x ∈ closure U := Icc_subset_closure_pi_Ioo_diff
    (fun i ↦ countable_iUnion fun k ↦ (cuts k s i).countable_toSet.preimage
      (mul_left_injective₀ (zpow_ne_zero _ two_ne_zero)))
    (fun _ ↦ lt_add_one _) hx
  have : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp hU
  rw [radBound_iff]
  intro n T v hT
  choose k hk using hT
  have hlim (j : Fin n) := ((hD.tendsto_extendFrom (by linarith) hs (h0 (k j))
    (A := A) (x := fun i ↦ x i * 2 ^ k j)
    ⟨fun i ↦ mul_le_mul_of_nonneg_right (hx.1 i) (by positivity),
      fun i ↦ mul_le_mul_of_nonneg_right (hx.2 i) (by positivity)⟩ (hxA (k j))).comp
        (tendsto_mul_regularBox x (k j))).const_smul (((2 : ℝ) ^ k j) ^ A.card)
  have hlim' (j : Fin n) : Tendsto (fun y : ι → ℝ ↦
      (((2 : ℝ) ^ k j) ^ A.card • D A ((2 : ℝ) ^ k j • WithLp.toLp 2 y)) (v j))
      (𝓝[U] x) (𝓝 (T j (v j))) := by
    rw [← hk j]
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, ← WithLp.toLp_smul,
      Pi.smul_def, smul_eq_mul, mul_comm, U] using
      ((ContinuousLinearMap.apply ℂ Y (v j)).continuous.tendsto _).comp (hlim j)
  refine le_of_tendsto ((continuous_steinhausMoment hp n).tendsto _ |>.comp
    (tendsto_pi_nhds.mpr hlim')) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyQ : y ∈ interior (dyadicCube 0 (dyadicWhitneyPosition s)) := by
    rw [interior_dyadicCube]
    simpa using fun i hi ↦ (hy i hi).1
  have hnorm : 1 ≤ ‖WithLp.ofLp (WithLp.toLp 2 y)‖ := by
    simpa [infDist_zero_dyadicWhitneyCube _ hs] using
      (Metric.infDist_le_dist_of_mem (x := 0) (interior_subset hyQ))
  exact radBound_iff.mp (hD.radBound_dilate hp A hnorm (smul_mem_regularSet hs hy)) n _ v
    (fun j ↦ mem_range_self (k j))

/-- For almost every unit-cube face parameter, all dyadic traces in the face expansion
have Rademacher bound `C A` after multiplication by the side length to the power `|A|`.
The exceptional null set is common to every integer scale. -/
theorem ae_radBound_extendFrom_piecewise (hp : 1 ≤ p) (hD : IsMihlinFamily p cuts D C)
    (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ∀ k : ℤ, ContinuousOn (D ∅)
      (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s)))) (A : Finset ι) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ι → ℝ) 1),
      RadBound p (range fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ A.card •
        extendFrom (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
            ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))
          (fun y ↦ D A (WithLp.toLp 2 y))
          (A.piecewise (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i)
            fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k)) (C A) := by
  classical
  have hregular (k : ℤ) := ae_piecewise_mem_Icc_and_mem_Ioo_sdiff (c := cuts k s)
    (fun i ↦ mul_lt_mul_of_pos_right (lt_add_one (dyadicWhitneyPosition s i : ℝ))
      (zpow_pos two_pos k)) A
  have hside (i : ι) (k : ℤ) :
      ((dyadicWhitneyPosition s i : ℝ) + 1) * 2 ^ k -
        (dyadicWhitneyPosition s i : ℝ) * 2 ^ k = 2 ^ k := by ring
  simp_rw [hside] at hregular
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_all_iff.2 hregular] with t ht hreg
  let x := A.piecewise (fun i ↦ (dyadicWhitneyPosition s i : ℝ) + t i)
    (fun i ↦ (dyadicWhitneyPosition s i : ℝ))
  have he (k : ℤ) : A.piecewise
      (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i)
      (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k) = fun i ↦ x i * 2 ^ k := by
    ext i
    by_cases hi : i ∈ A
    · simp [x, hi]
      ring
    · simp [x, hi]
  simp_rw [he]
  have hti (i : ι) : t i ∈ Icc (0 : ℝ) 1 := ⟨ht.1 i, ht.2 i⟩
  have hx : x ∈ Icc (fun i ↦ (dyadicWhitneyPosition s i : ℝ))
      (fun i ↦ (dyadicWhitneyPosition s i : ℝ) + 1) := by
    constructor <;> intro i <;> by_cases hi : i ∈ A <;>
      simp only [x, Finset.piecewise, hi, ↓reduceIte] <;> linarith [(hti i).1, (hti i).2]
  refine hD.radBound_extendFrom hp hs h0 A hx fun k i hi ↦ ?_
  simpa only [he] using (hreg k).2 i hi

end TauCeti.IsMihlinFamily
