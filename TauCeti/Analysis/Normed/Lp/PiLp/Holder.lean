/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Hölder's inequality and duality for finite `Lᵖ` sums

For Hölder conjugate exponents `p` and `q` and finite families in a seminormed ring, the pairing
`∑ i, x i * y i` of `x : PiLp p` and `y : PiLp q` has norm at most `‖x‖ * ‖y‖`
(`PiLp.norm_sum_mul_le`). Conversely, over `ℝ` or `ℂ` the unit ball of `PiLp q` norms `PiLp p`:
every `x` is paired to its norm by some `y` of norm at most one (`PiLp.exists_sum_mul_eq_norm`).
Together they identify `PiLp p` over `ℝ` or `ℂ` isometrically with the continuous dual of `PiLp q`
(`PiLp.dualEquiv`); the pairing is bilinear, without conjugation over `ℂ`. All statements include
the endpoint exponents `1` and `∞`, whereas for infinite families `lp.dualEquiv` has to exclude
`q = ∞`. For a Hölder triple `1/p + 1/q = 1/r` the coordinatewise product satisfies
`‖(aᵢ • xᵢ)ᵢ‖_r ≤ ‖a‖_p * ‖x‖_q` (`PiLp.norm_toLp_smul_le`).

These are the finite forms of the isometric duality between sequence spaces. The proofs of the two
inequalities transfer to `lp` along `lpPiLpₗᵢ`: the bound is the finite Hölder inequality
`lp.sum_norm_mul_norm_le` for the real families of coordinate norms, and the norming statement
combines the Hahn–Banach theorem with the bound
`ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single` on the coordinates of a functional on
`lp`. The inequality for Hölder triples is Hölder's inequality for `eLpNorm` with respect to
counting measure.
-/

public section

noncomputable section

open scoped ENNReal

namespace PiLp

section NonUnitalSeminormedRing

variable {𝕜 ι : Type*} [NonUnitalSeminormedRing 𝕜] [Fintype ι] {p q : ℝ≥0∞}
  [hpq : p.HolderConjugate q]

/-- **Hölder's inequality** for finite sums of products in a seminormed ring, not necessarily
unital, at Hölder conjugate exponents `p` and `q`, including `p = 1` and `p = ∞`. -/
theorem norm_sum_mul_le (x : PiLp p fun _ : ι ↦ 𝕜) (y : PiLp q fun _ : ι ↦ 𝕜) :
    ‖∑ i, x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have h := lp.sum_norm_mul_norm_le
    ((lpPiLpₗᵢ (fun _ : ι ↦ ℝ) ℝ).symm (WithLp.toLp p fun i ↦ ‖x i‖))
    ((lpPiLpₗᵢ (fun _ : ι ↦ ℝ) ℝ).symm (WithLp.toLp q fun i ↦ ‖y i‖)) Finset.univ
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, PiLp.norm_norm x,
    PiLp.norm_norm y] at h
  calc ‖∑ i, x i * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ :=
        norm_sum_le_of_le _ fun i _ ↦ norm_mul_le (x i) (y i)
    _ ≤ ‖x‖ * ‖y‖ := by
        simpa only [coe_lpPiLpₗᵢ_symm, WithLp.ofLp_toLp, _root_.norm_norm] using h

end NonUnitalSeminormedRing

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]

/-- The unit ball of `PiLp q` norms `PiLp p` for Hölder conjugate exponents `p` and `q`:
every `x` is paired to its norm by some `y` of norm at most one. -/
theorem exists_sum_mul_eq_norm (x : PiLp p fun _ : ι ↦ 𝕜) :
    ∃ y : PiLp q (fun _ : ι ↦ 𝕜), ‖y‖ ≤ 1 ∧ ∑ i, x i * y i = (‖x‖ : 𝕜) := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  let e := lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜 (p := p)
  let f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := g.comp (e : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] _)
  let y : PiLp q (fun _ : ι ↦ 𝕜) := WithLp.toLp q fun i ↦ g (single p i 1)
  refine ⟨y, ?_, ?_⟩
  · have hfy (i : ι) : (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm y i = f (lp.single p i 1) := by
      have hsingle : e (lp.single p i 1) = single p i 1 := by
        rw [← lpPiLpₗᵢ_symm_single (𝕜 := 𝕜)]
        exact e.apply_symm_apply _
      simp only [f, ContinuousLinearMap.comp_apply, coe_lpPiLpₗᵢ_symm, y,
        LinearIsometryEquiv.coe_coe'', hsingle]
    rw [← (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm.norm_map y]
    exact (ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single f _ hfy).trans
      ((g.opNorm_comp_linearIsometryEquiv e).trans_le hg)
  · rw [← hgx, ← g.sum_comp_piLpSingleCLM x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, singleCLM_apply, g.apply_piLpSingle, smul_eq_mul,
      toLp_apply]

/-- The linear map underlying `PiLp.dualEquiv`, sending `x` to `y ↦ ∑ i, x i * y i`. -/
private def dualMap : PiLp p (fun _ : ι ↦ 𝕜) →ₗ[𝕜] StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜) :=
  Fintype.linearCombination 𝕜 (proj q fun _ : ι ↦ 𝕜) ∘ₗ
    (WithLp.linearEquiv p 𝕜 (ι → 𝕜)).toLinearMap

omit hpq in
private theorem dualMap_apply (x : PiLp p fun _ : ι ↦ 𝕜) (y : PiLp q fun _ : ι ↦ 𝕜) :
    dualMap x y = ∑ i, x i * y i := by
  simp [dualMap, Fintype.linearCombination_apply]

omit hpq in
private theorem dualMap_surjective :
    Function.Surjective (dualMap (𝕜 := 𝕜) (ι := ι) (p := p) (q := q)) := by
  classical
  refine fun f ↦ ⟨WithLp.toLp p fun i ↦ f (single q i 1), ContinuousLinearMap.ext fun y ↦ ?_⟩
  rw [dualMap_apply, ← f.sum_comp_piLpSingleCLM y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, singleCLM_apply, f.apply_piLpSingle, smul_eq_mul,
    toLp_apply, mul_comm]

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private theorem norm_dualMap (x : PiLp p fun _ : ι ↦ 𝕜) :
    ‖(dualMap x : StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜))‖ = ‖x‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_) ?_
  · rw [dualMap_apply]
    exact norm_sum_mul_le x y
  · obtain ⟨y, hy, hxy⟩ := exists_sum_mul_eq_norm (q := q) x
    calc ‖x‖ = ‖dualMap x y‖ := by rw [dualMap_apply, hxy, RCLike.norm_ofReal, abs_norm]
      _ ≤ ‖(dualMap x : StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜))‖ := (dualMap x).unit_le_opNorm y hy

variable (𝕜 ι p q)

/-- The isometric duality between `PiLp p` and the continuous dual of `PiLp q` for finitely many
scalar coordinates, at Hölder conjugate exponents `p` and `q`, including `1` and `∞`. It sends `x`
to the functional `y ↦ ∑ i, x i * y i`. -/
def dualEquiv : PiLp p (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜) :=
  .ofSurjective { dualMap with norm_map' := norm_dualMap } dualMap_surjective

variable {𝕜 ι p q}

/-- The duality map is the scalar pairing `∑ i, x i * y i`. -/
theorem dualEquiv_apply (x : PiLp p fun _ : ι ↦ 𝕜) (y : PiLp q fun _ : ι ↦ 𝕜) :
    dualEquiv 𝕜 ι p q x y = ∑ i, x i * y i := by
  rw [dualEquiv, LinearIsometryEquiv.coe_ofSurjective, LinearIsometry.coe_mk, dualMap_apply]

variable [DecidableEq ι]

/-- On a coordinate vector, the functional of `x` is multiplication by that coordinate of `x`. -/
@[simp]
theorem dualEquiv_apply_single (x : PiLp p fun _ : ι ↦ 𝕜) (i : ι) (c : 𝕜) :
    dualEquiv 𝕜 ι p q x (single q i c) = x i * c := by
  simp [dualEquiv_apply]

/-- The inverse duality map records the values of a functional on the unit coordinate vectors. -/
@[simp]
theorem dualEquiv_symm_apply (f : StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜)) (i : ι) :
    (dualEquiv 𝕜 ι p q).symm f i = f (single q i 1) := by
  rw [← mul_one ((dualEquiv 𝕜 ι p q).symm f i), ← dualEquiv_apply_single (q := q),
    LinearIsometryEquiv.apply_symm_apply]

end PiLp

namespace PiLp

open WithLp (toLp)

/-- **Hölder's inequality** for the coordinatewise product of a finite family of scalars and a
finite family of vectors, at exponents with `1/p + 1/q = 1/r`, including infinite exponents. -/
theorem norm_toLp_smul_le {ι R E : Type*} [Fintype ι] [SeminormedAddGroup R]
    [SeminormedAddGroup E] [SMulZeroClass R E] [IsBoundedSMul R E] (p q : ℝ≥0∞)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] [p.HolderTriple q r] (a : ι → R) (x : ι → E) :
    ‖toLp r fun i ↦ a i • x i‖ ≤ ‖toLp p a‖ * ‖toLp q x‖ := by
  have hr : 1 ≤ r := Fact.out
  have : Fact (1 ≤ p) := ⟨hr.trans (ENNReal.HolderTriple.le p q r)⟩
  have : Fact (1 ≤ q) := ⟨hr.trans (ENNReal.HolderTriple.le q p r)⟩
  let _ : MeasurableSpace ι := ⊤
  have h : ‖toLp r (fun i ↦ ‖a i‖ * ‖x i‖)‖ₑ ≤
      ‖toLp p (fun i ↦ ‖a i‖)‖ₑ * ‖toLp q (fun i ↦ ‖x i‖)‖ₑ := by
    have hmul : ((fun i ↦ ‖a i‖) • fun i ↦ ‖x i‖) = (fun i ↦ ‖a i‖ * ‖x i‖) :=
      funext fun i ↦ by rw [smul_eq_mul, Pi.mul_apply]
    simpa only [MeasureTheory.eLpNorm_count_eq_enorm_toLp, hmul] using
      MeasureTheory.eLpNorm_smul_le_mul_eLpNorm (μ := MeasureTheory.Measure.count)
        (p := p) (q := q) (r := r) (φ := fun i ↦ ‖a i‖) (f := fun i ↦ ‖x i‖)
        .of_discrete .of_discrete
  calc
    ‖toLp r (fun i ↦ a i • x i)‖ ≤ ‖toLp r (fun i ↦ ‖a i‖ * ‖x i‖)‖ :=
      norm_mono fun i ↦ by
        simpa only [toLp_apply,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          using norm_smul_le (a i) (x i)
    _ ≤ ‖toLp p a‖ * ‖toLp q x‖ := by
      rw [← norm_norm (toLp p a), ← norm_norm (toLp q x)]
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) h
      simpa only [ENNReal.toReal_mul, toReal_eNorm, toLp_apply] using h'

end PiLp
