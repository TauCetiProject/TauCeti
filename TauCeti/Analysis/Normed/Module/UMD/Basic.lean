/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.UniformOn
import TauCeti.Analysis.Normed.Module.BoundedCoefficients

/-!
# Finite Walsh tests for UMD constants

A Walsh difference on the uniform Boolean cube is the current sign times an amplitude
depending only on earlier coordinates. `TauCeti.UMD.CubeBound` bounds all deterministic
unimodular transforms of these differences, uniformly in the depth of the cube.
`TauCeti.UMD.beta` is the infimum of the finite admissible bounds, in the extended
nonnegative reals. Its finite values are attained. The bound is zero on the zero space
and at least one on every nonzero space at every nonzero exponent. Admissible bounds
pull back along linear isometric embeddings, so the optimal constant of a subspace is
at most that of the ambient space. Linear isometric equivalences preserve the optimal
constant. At `1 ≤ p`, the same bound holds for every scalar coefficient in the
closed unit disk, including suppression of differences.

We use Mathlib's `eLpNorm` and `ProbabilityTheory.uniformOn` so that the tests can be
compared directly with martingale inequalities on general measure spaces. The usual
UMD range is `1 < p < ∞`; the elementary results here also hold at other exponents,
with the lower bound requiring `p ≠ 0`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 281–285.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E F : Type*}

section Neg

variable [Neg E]

/-- Binary paths of length `n`, including the empty path. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- A Walsh difference: the amplitude sees the preceding bits, and the current bit
chooses its sign. -/
def walshDiff {n : ℕ} (a : (i : Fin n) → Cube i.val → E) (i : Fin n) (w : Cube n) : E :=
  if w i then a i (fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩)
  else -a i (fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩)

/-- The value of a Walsh difference at a binary path. -/
theorem walshDiff_apply {n : ℕ} (a : (i : Fin n) → Cube i.val → E) (i : Fin n)
    (w : Cube n) : walshDiff a i w =
      if w i then a i (fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩)
      else -a i (fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩) := (rfl)

/-- A true bit selects the amplitude of a Walsh difference. -/
@[simp]
theorem walshDiff_of_true {n : ℕ} (a : (i : Fin n) → Cube i.val → E) (i : Fin n)
    (w : Cube n) (hw : w i = true) :
    walshDiff a i w = a i (fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩) := by
  simp [walshDiff_apply, hw]

/-- A false bit selects the negative amplitude of a Walsh difference. -/
@[simp]
theorem walshDiff_of_false {n : ℕ} (a : (i : Fin n) → Cube i.val → E) (i : Fin n)
    (w : Cube n) (hw : w i = false) :
    walshDiff a i w = -a i (fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩) := by
  simp [walshDiff_apply, hw]

end Neg

/-- Zero amplitudes give zero Walsh differences. -/
@[simp]
theorem walshDiff_zero [NegZeroClass E] {n : ℕ} (i : Fin n) (w : Cube n) :
    walshDiff (fun _ _ ↦ (0 : E)) i w = 0 := by
  simp [walshDiff_apply]

/-- Additive maps commute with Walsh differences. -/
@[simp]
theorem map_walshDiff [AddGroup E] [AddGroup F] {G : Type*} [FunLike G E F]
    [AddMonoidHomClass G E F]
    {n : ℕ} (T : G) (a : (i : Fin n) → Cube i.val → E) (i : Fin n) (w : Cube n) :
    T (walshDiff a i w) = walshDiff (fun j v ↦ T (a j v)) i w := by
  simp only [walshDiff_apply]
  split <;> simp

/-- A Walsh difference has the norm of its amplitude. -/
@[simp]
theorem norm_walshDiff [SeminormedAddGroup E] {n : ℕ} (a : (i : Fin n) → Cube i.val → E) (i : Fin n)
    (w : Cube n) :
    ‖walshDiff a i w‖ = ‖a i (fun j ↦ w ⟨j.val, j.isLt.trans i.isLt⟩)‖ := by
  rw [walshDiff_apply]
  split <;> simp

variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A uniform bound on all finite Walsh transforms with deterministic scalar phases. -/
def CubeBound (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (a : (i : Fin n) → Cube i.val → E) (c : Fin n → 𝕜), (∀ i, ‖c i‖ = 1) →
    eLpNorm (fun w ↦ ∑ i, c i • walshDiff a i w) p (uniformOn Set.univ) ≤
      C * eLpNorm (fun w ↦ ∑ i, walshDiff a i w) p (uniformOn Set.univ)

variable {p : ℝ≥0∞} {C D : ℝ≥0}

/-- The defining finite-transform inequality. -/
theorem cubeBound_iff : CubeBound 𝕜 E p C ↔
    ∀ (n : ℕ) (a : (i : Fin n) → Cube i.val → E) (c : Fin n → 𝕜), (∀ i, ‖c i‖ = 1) →
      eLpNorm (fun w ↦ ∑ i, c i • walshDiff a i w) p (uniformOn Set.univ) ≤
        C * eLpNorm (fun w ↦ ∑ i, walshDiff a i w) p (uniformOn Set.univ) := Iff.rfl

/-- Scalar contractions obey the same bound as scalar phases, without increasing the
constant, at every normed exponent. This includes suppression of any set of differences. -/
theorem CubeBound.eLpNorm_sum_le (h : CubeBound 𝕜 E p C) (hp : 1 ≤ p)
    {n : ℕ} (a : (i : Fin n) → Cube i.val → E) (c : Fin n → 𝕜)
    (hc : ∀ i, ‖c i‖ ≤ 1) :
    eLpNorm (fun w ↦ ∑ i, c i • walshDiff a i w) p (uniformOn Set.univ) ≤
      C * eLpNorm (fun w ↦ ∑ i, walshDiff a i w) p (uniformOn Set.univ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let v (i : Fin n) : Lp E p (uniformOn (Set.univ : Set (Cube n))) :=
    MemLp.toLp (walshDiff a i) MemLp.of_discrete
  have hsum (b : Fin n → 𝕜) : ‖∑ i, b i • v i‖ₑ =
      eLpNorm (fun w ↦ ∑ i, b i • walshDiff a i w) p (uniformOn Set.univ) := by
    rw [Lp.eNorm_def]
    apply eLpNorm_congr_ae
    refine ((Lp.coeFn_finsetSum Finset.univ (fun i ↦ b i • v i)).trans
      (eventuallyEq_sum fun i _ ↦ (Lp.coeFn_smul (b i) (v i)).trans
        ((MemLp.coeFn_toLp MemLp.of_discrete).const_smul (b i)))).trans ?_
    exact .of_forall fun w ↦ by simp
  have hplain := hsum (fun _ ↦ 1)
  simp only [one_smul] at hplain
  have key (b : Fin n → 𝕜) :
      eLpNorm (fun w ↦ ∑ i, b i • walshDiff a i w) p (uniformOn Set.univ) ≤
        C * eLpNorm (fun w ↦ ∑ i, walshDiff a i w) p (uniformOn Set.univ) ↔
      ‖∑ i, b i • v i‖ ≤ C * ‖∑ i, v i‖ := by
    rw [← hsum, ← hplain, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul]
    exact_mod_cast Iff.rfl
  have hphase (b : Fin n → 𝕜) (hb : ∀ i, ‖b i‖ = 1) :
      ‖∑ i, b i • v i‖ ≤ C * ‖∑ i, v i‖ := (key b).mp (h n a b hb)
  exact (key c).mpr (by
    simpa using norm_sum_smul_le_of_forall_norm_eq_one (s := Finset.univ)
      (v := v) (by simpa using hphase) (t := 1) zero_le_one (by simpa using hc))

/-- For `1 ≤ p`, the phase test is equivalent to the test with all coefficients in the
closed unit disk. -/
theorem cubeBound_iff_forall_norm_le_one (hp : 1 ≤ p) : CubeBound 𝕜 E p C ↔
    ∀ (n : ℕ) (a : (i : Fin n) → Cube i.val → E) (c : Fin n → 𝕜), (∀ i, ‖c i‖ ≤ 1) →
      eLpNorm (fun w ↦ ∑ i, c i • walshDiff a i w) p (uniformOn Set.univ) ≤
        C * eLpNorm (fun w ↦ ∑ i, walshDiff a i w) p (uniformOn Set.univ) := by
  exact ⟨fun h _ a c hc ↦ h.eLpNorm_sum_le hp a c hc,
    fun h n a c hc ↦ h n a c (fun i ↦ (hc i).le)⟩

/-- Increasing an admissible constant preserves admissibility. -/
theorem CubeBound.mono (h : CubeBound 𝕜 E p C) (hCD : C ≤ D) : CubeBound 𝕜 E p D := by
  intro n a c hc
  exact (h n a c hc).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hCD) _)

/-- The least finite Walsh bound, with value infinity when no finite bound exists. -/
def beta (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // CubeBound 𝕜 E p C}, (C.val : ℝ≥0∞)

/-- The optimal constant is the infimum of all finite admissible bounds. -/
theorem beta_def : beta 𝕜 E p =
    ⨅ C : {C : ℝ≥0 // CubeBound 𝕜 E p C}, (C.val : ℝ≥0∞) := (rfl)

/-- A lower bound for the optimal constant is exactly a lower bound for every admissible bound. -/
theorem le_beta_iff {b : ℝ≥0∞} : b ≤ beta 𝕜 E p ↔
    ∀ C : ℝ≥0, CubeBound 𝕜 E p C → b ≤ (C : ℝ≥0∞) := by
  rw [beta_def, le_iInf_iff]
  exact ⟨fun h C hC ↦ h ⟨C, hC⟩, fun h C ↦ h C.val C.property⟩

/-- Every admissible bound dominates the optimal constant. -/
theorem beta_le_of_cubeBound (h : CubeBound 𝕜 E p C) : beta 𝕜 E p ≤ C := by
  exact iInf_le (fun D : {D : ℝ≥0 // CubeBound 𝕜 E p D} ↦ (D.val : ℝ≥0∞)) ⟨C, h⟩

/-- The optimal constant is finite exactly when some finite Walsh bound exists. -/
theorem beta_ne_top_iff : beta 𝕜 E p ≠ ∞ ↔ ∃ C : ℝ≥0, CubeBound 𝕜 E p C := by
  constructor
  · intro h
    obtain ⟨C, _⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr h)
    exact ⟨C.val, C.property⟩
  · rintro ⟨C, hC⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (beta_le_of_cubeBound hC)

/-- A finite constant is admissible exactly when it dominates the optimal constant.
In particular, a finite infimum is attained. -/
theorem cubeBound_iff_beta_le : CubeBound 𝕜 E p C ↔ beta 𝕜 E p ≤ C := by
  refine ⟨beta_le_of_cubeBound, fun hC ↦ ?_⟩
  obtain ⟨D, hD⟩ := beta_ne_top_iff.mp
    (ne_top_of_le_ne_top ENNReal.coe_ne_top hC)
  have : Nonempty {D : ℝ≥0 // CubeBound 𝕜 E p D} := ⟨⟨D, hD⟩⟩
  intro n a c hc
  refine le_trans ?_ (mul_le_mul_left hC _)
  rw [beta, ENNReal.iInf_mul (by
    intro h _
    exact False.elim ((eLpNorm_lt_top_of_finite (f := fun w ↦ ∑ i, walshDiff a i w)
      .of_discrete).ne h))]
  exact le_iInf fun D ↦ D.property n a c hc

/-- When finite, the nonnegative real representative of the optimal constant is admissible. -/
theorem cubeBound_beta_toNNReal (h : beta 𝕜 E p ≠ ∞) :
    CubeBound 𝕜 E p (beta 𝕜 E p).toNNReal := by
  rw [cubeBound_iff_beta_le, ENNReal.coe_toNNReal h]

/-- On a subsingleton space every nonnegative constant is admissible. -/
@[simp]
theorem cubeBound_of_subsingleton [Subsingleton E] : CubeBound 𝕜 E p C := by
  intro n a c _
  have hz : a = fun _ _ ↦ 0 := Subsingleton.elim _ _
  simp [hz]

/-- The optimal constant vanishes on a subsingleton space. -/
@[simp]
theorem beta_of_subsingleton [Subsingleton E] : beta 𝕜 E p = 0 := by
  exact le_antisymm (beta_le_of_cubeBound (C := 0) cubeBound_of_subsingleton) bot_le

/-- At exponent zero every Walsh test has zero seminorm. -/
@[simp]
theorem cubeBound_zero : CubeBound 𝕜 E 0 C := by
  intro n a c _
  simp only [eLpNorm_exponent_zero (.of_discrete), mul_zero, le_refl]

/-- The optimal constant at exponent zero is zero. -/
@[simp]
theorem beta_zero : beta 𝕜 E 0 = 0 := by
  exact le_antisymm (beta_le_of_cubeBound (C := 0) cubeBound_zero) bot_le

/-- At a nonzero exponent, a one-step path forces every admissible bound on a nonzero space
to be at least one. -/
theorem CubeBound.one_le [Nontrivial E] (h : CubeBound 𝕜 E p C) (hp : p ≠ 0) : 1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hnorm : eLpNorm (fun w : Cube 1 ↦ walshDiff (fun _ _ ↦ x) 0 w) p
      (uniformOn Set.univ) = ‖x‖ₑ := by
    calc
      _ = eLpNorm (fun _ : Cube 1 ↦ x) p (uniformOn Set.univ) := by
        apply eLpNorm_congr_norm_ae .of_discrete .of_discrete
        exact .of_forall fun w ↦ by simp
      _ = ‖x‖ₑ := by simp [eLpNorm_const, hp]
  have hh := h 1 (fun _ _ ↦ x) (fun _ ↦ 1) (by simp)
  simp only [Fin.sum_univ_one, one_smul, hnorm] at hh
  have he : ‖x‖ₑ ≠ 0 := by simpa using hx
  have hh' : (1 : ℝ≥0∞) ≤ C := by
    apply (ENNReal.mul_le_mul_iff_left he (by simp)).mp
    simpa using hh
  exact ENNReal.coe_le_coe.mp hh'

/-- The optimal constant on a nonzero space is at least one at every nonzero exponent. -/
theorem one_le_beta [Nontrivial E] (hp : p ≠ 0) : 1 ≤ beta 𝕜 E p := by
  exact le_beta_iff.mpr fun _ h ↦ ENNReal.coe_le_coe.mpr (h.one_le hp)

variable {𝕜' : Type*} [RCLike 𝕜'] [NormedAddCommGroup F] [NormedSpace 𝕜' F]
  {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]

/-- Admissible bounds pull back along an isometric semilinear embedding. -/
theorem CubeBound.of_linearIsometry (h : CubeBound 𝕜' F p C) (T : E →ₛₗᵢ[σ] F) :
    CubeBound 𝕜 E p C := by
  intro n a c hc
  have hsum (b : Fin n → 𝕜) :
      eLpNorm (fun w ↦ ∑ i, σ (b i) • walshDiff (fun j v ↦ T (a j v)) i w) p
          (uniformOn Set.univ) =
        eLpNorm (fun w ↦ ∑ i, b i • walshDiff a i w) p (uniformOn Set.univ) := by
    apply eLpNorm_congr_norm_ae .of_discrete .of_discrete
    exact .of_forall fun w ↦ by
      have hm (i : Fin n) :
          walshDiff (fun j v ↦ T (a j v)) i w = T (walshDiff a i w) :=
        (map_walshDiff T a i w).symm
      simp only [hm, ← map_smulₛₗ, ← map_sum, T.norm_map]
  have hh := h n (fun j v ↦ T (a j v)) (σ ∘ c) (by simpa using hc)
  have hplain := hsum (fun _ ↦ 1)
  simp only [map_one, one_smul] at hplain
  simp only [Function.comp_apply] at hh
  rwa [hsum c, hplain] at hh

/-- Isometric semilinear embeddings can only increase the optimal constant. -/
theorem _root_.LinearIsometry.umdBeta_le (T : E →ₛₗᵢ[σ] F) : beta 𝕜 E p ≤ beta 𝕜' F p := by
  exact le_iInf fun C ↦ beta_le_of_cubeBound (C.property.of_linearIsometry T)

variable {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [RingHomIsometric σ']

/-- Isometric semilinear equivalences preserve admissible bounds. -/
theorem _root_.LinearIsometryEquiv.cubeBound_iff (T : E ≃ₛₗᵢ[σ] F) :
    CubeBound 𝕜 E p C ↔ CubeBound 𝕜' F p C :=
  ⟨fun h ↦ h.of_linearIsometry T.symm.toLinearIsometry,
    fun h ↦ h.of_linearIsometry T.toLinearIsometry⟩

/-- Isometric semilinear equivalences preserve the optimal constant. -/
theorem _root_.LinearIsometryEquiv.umdBeta_eq (T : E ≃ₛₗᵢ[σ] F) : beta 𝕜 E p = beta 𝕜' F p :=
  le_antisymm (T.toLinearIsometry.umdBeta_le)
    (T.symm.toLinearIsometry.umdBeta_le)

end TauCeti.UMD
