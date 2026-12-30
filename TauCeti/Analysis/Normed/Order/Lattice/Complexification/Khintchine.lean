/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.PrincipalIdeal
public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
import TauCeti.Analysis.Normed.Order.Lattice.Basic
import TauCeti.Basic.Real.ConjExponents

/-!
# Khintchine inequalities in complex Banach lattices

For a finite family in a complex lattice, compare the square sum of the moduli with the
lattice moment of the modulus of its random sign sum. Both inequalities hold in the order
of the real lattice, with the universal real sign constants. At moment one, taking norms
gives the lower Khintchine–Maurey estimate without any cotype assumption.

The complex principal ideal representation identifies the lattice moment with the image
of a pointwise Rademacher moment. The signs remain real even though the functions in the
representation are complex valued.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.2.14 and Theorem 7.2.15, pp. 86–88 (real lattice estimates).
-/

public section

open scoped ENNReal

namespace TauCeti.LatticeComplexification

variable {E Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (L : LatticeComplexification E Z)
  [Fintype ι] [DecidableEq ι] {r : ℝ}

/-- A lattice homomorphism sends the pointwise Rademacher moment of complex functions
to the lattice power sum of the normalized moduli of the corresponding sign sums.
The factor inside the power sum accounts for uniform probability on the sign cube. -/
theorem latticePower_rademacherMoment {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {J : C(K, ℝ) →L[ℝ] E} (hJ : ∀ g, J |g| = |J g|) (hr : 1 ≤ r)
    (f : ι → C(K, ℂ)) (g : C(K, ℝ)) (hg : ∀ t, g t = rademacherMoment r (fun i ↦ f i t)) :
    LatticePower (.ofReal r) (fun ε : ι → ℤˣ ↦
      (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) •
        L.modulus (∑ i, ε i • L.complexifyContinuousMap J (f i))) (J g) := by
  let c := (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r))
  let S (ε : ι → ℤˣ) := ∑ i, ε i • f i
  let a (ε : ι → ℤˣ) : C(K, ℝ) := c • ⟨fun t ↦ ‖S ε t‖, (S ε).continuous.norm⟩
  have ha (ε : ι → ℤˣ) : J (a ε) =
      c • L.modulus (∑ i, ε i • L.complexifyContinuousMap J (f i)) := by
    have he : ∑ i, ε i • L.complexifyContinuousMap J (f i) =
        L.complexifyContinuousMap J (S ε) := by
      simp only [S, map_sum, Units.smul_def, map_zsmul]
    rw [he, L.modulus_complexifyContinuousMap hJ]
    exact map_smul J c _
  have hp := ENNReal.one_le_ofReal.mpr hr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hp⟩
  have h := continuousMap_latticePower hp J.toLinearMap hJ a g
  simp only [ContinuousLinearMap.coe_coe, ha] at h
  apply h
  intro t
  rw [hg, rademacherMoment_eq_mul_norm_toLp (zero_lt_one.trans_le hr),
    ← PiLp.norm_norm, ← norm_smul_of_nonneg (by positivity), ← WithLp.toLp_smul]
  simp [a, S, c, Units.smul_def, Pi.smul_def, -WithLp.toLp_smul]

variable [CompleteSpace E] {x : ι → Z} {y z : E}

/-- **Complex lattice Khintchine inequalities.** The lattice square sum of the moduli and
the lattice `r`-th moment of the real sign sum dominate one another with the optimal universal
sign moment multipliers, for every `1 ≤ r < ∞`. -/
theorem latticePower_khintchine (hr : 1 ≤ r) (hy : LatticePower 2 (fun i ↦ L.modulus (x i)) y)
    (hz : LatticePower (.ofReal r) (fun ε : ι → ℤˣ ↦
      (2 ^ Fintype.card ι : ℝ) ^ (-(1 / r)) • L.modulus (∑ i, ε i • x i)) z) :
    y ≤ (bestSignConstant 2 r : ℝ) • z ∧ z ≤ (bestSignConstant r 2 : ℝ) • y := by
  by_cases hy₀ : y = 0
  · have hx (i : ι) : x i = 0 := L.modulus_eq_zero_iff.mp
      (le_antisymm ((le_abs_self _).trans ((hy.abs_le i).trans_eq hy₀)) (L.modulus_nonneg _))
    have hz₀ : z = 0 := hz.nonneg.antisymm' (hz.le_of_forall_sum_smul_le fun _ _ ↦ by simp [hx])
    simp [hy₀, hz₀]
  have : Fact (0 ≤ y) := ⟨hy.nonneg⟩
  obtain ⟨K, tK, cK, -, -, J, hi, hJ, h₁, -, hRange⟩ :=
    exists_continuousMap_principalOrderIdeal hy₀
  obtain ⟨f, hf, hb⟩ :=
    (L.latticePower_modulus_iff_exists_norm_toLp_eq_one hi hJ h₁ hRange one_le_two).mp hy
  have htwo (t : K) : rademacherMoment 2 (fun i ↦ f i t) = 1 := by
    rw [rademacherMoment_two, rademacherSecondMoment_eq_norm_toLp_two ℂ, hb]
  have hr₀ := zero_lt_one.trans_le hr
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  let g : C(K, ℝ) := ⟨fun t ↦ rademacherMoment r (fun i ↦ f i t), by
    simp_rw [rademacherMoment_eq_mul_norm_toLp hr₀, Units.smul_def]
    fun_prop⟩
  have hg (t : K) : g t = rademacherMoment r (fun i ↦ f i t) := rfl
  have hz' : z = J g := hz.unique (by
    simpa only [hf] using L.latticePower_rademacherMoment hJ hr f g hg)
  have hmono : Monotone J := (monotone_iff_map_nonneg J).mpr fun a ha ↦ by
    simpa only [← hJ, abs_of_nonneg ha] using abs_nonneg (J a)
  rw [hz', ← h₁, ← map_smul, ← map_smul]
  constructor
  · apply hmono
    exact ContinuousMap.le_def.mpr fun t ↦ by
      simpa only [htwo, hg, one_apply, smul_apply, smul_eq_mul] using
        rademacherMoment_le_bestSignConstant_mul hr₀ zero_lt_two (fun i ↦ f i t)
  · apply hmono
    exact ContinuousMap.le_def.mpr fun t ↦ by
      simpa only [htwo, hg, one_apply, smul_apply, smul_eq_mul] using
        rademacherMoment_le_bestSignConstant_mul zero_lt_two hr₀ (fun i ↦ f i t)

/-- **Lower Khintchine–Maurey estimate.** The norm of the lattice square sum of the moduli is
bounded by the mean norm of the sign sum times the universal first-to-second moment constant. -/
theorem norm_le_bestSignConstant_mul_rademacherMoment_one
    (hy : LatticePower 2 (fun i ↦ L.modulus (x i)) y) :
    ‖y‖ ≤ (bestSignConstant 2 1 : ℝ) * rademacherMoment 1 x := by
  let c := (2 ^ Fintype.card ι : ℝ) ^ (-(1 / (1 : ℝ)))
  let a (ε : ι → ℤˣ) := c • L.modulus (∑ i, ε i • x i)
  obtain ⟨z, hz, -⟩ := existsUnique_latticePower (.ofReal 1) a
  have h := (L.latticePower_khintchine le_rfl hy hz).1
  refine (norm_le_norm_of_le_of_nonneg h hy.nonneg).trans ?_
  rw [norm_smul_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : z ≤ ∑ ε, a ε := by
    refine hz.le_of_forall_sum_smul_le fun b hb ↦ Finset.sum_le_sum fun ε _ ↦ ?_
    have hb' : b ε ≤ 1 := by
      refine (le_abs_self _).trans ?_
      simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal 1).conjExponent b) ε).trans hb
    exact smul_le_of_le_one_left (smul_nonneg (by unfold c; positivity) (L.modulus_nonneg _)) hb'
  refine (norm_le_norm_of_le_of_nonneg hsum hz.nonneg).trans ((norm_sum_le _ _).trans_eq ?_)
  rw [rademacherMoment_eq_mul_norm_toLp zero_lt_one, ENNReal.ofReal_one,
    PiLp.norm_eq_of_L1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [PiLp.toLp_apply]
  simp only [a, c, norm_smul_of_nonneg (show 0 ≤ c by unfold c; positivity), norm_modulus]

end TauCeti.LatticeComplexification
