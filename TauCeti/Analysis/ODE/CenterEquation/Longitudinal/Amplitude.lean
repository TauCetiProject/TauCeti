/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.ODE.CenterEquation.TailWeight
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Inequalities.Hardy.Integral

/-!
# The longitudinal amplitude at a degenerate end

Let `u` be a trajectory of a gradient-like flow on a Hilbert space `E` with a degenerate end at
`+∞`, and `v = u_s` its velocity. The weighted spaces `W_u` and `L_u` of the end
(`TauCeti.DegenerateEndWeight.weightedSobolev`, `TauCeti.DegenerateEndWeight.weightedLp`) use the
tail weight `σ = TauCeti.tailWeight v c a`, equal to `‖v‖⁻¹` on `[a + 1, ∞)`, and the longitudinal
projections `Π_L(s)` onto the lines `ℝ ∙ v s`. A longitudinal section is a section `ξ = α v` with a
real *amplitude* `α`. This file bounds the terms of the norms of such sections on a tail `(b, ∞)`
in terms of `α`.

Along the trajectory the velocity solves the linearized equation, `v' + B v = 0`, so the
linearized operator acts on longitudinal sections through the amplitude alone:
`(α v)' + B (α v) = α' v + α (v' + B v) = α' v`. The longitudinal term
`σ Π_L (g v)` of the `L_u` norm of `g v` has norm `|g|`, so on the tail its `L^q` norm is that of
`g` (`TauCeti.eLpNorm_tailWeight_smul_starProjection_smul`).

On the `W_u` side, the three terms `σ^{1/2} α v`, `(σ^{1/2} α v)'` and `σ ∇_s (Π_L (α v))` of the
norm of `α v` are bounded on the tail by multiples of `‖α'‖_{L^q}` and `‖s⁻¹ α‖_{L^q}`
(`TauCeti.eLpNorm_sqrt_tailWeight_smul_smul_le`,
`TauCeti.eLpNorm_deriv_sqrt_tailWeight_smul_smul_le`,
`TauCeti.eLpNorm_tailWeight_smul_deriv_starProjection_smul_le`). The hypotheses are the decay
bound `s ‖v s‖^{1/2} ≤ K` and the relative-velocity bound `s ‖v' s‖ ≤ K ‖v s‖` on the tail, that
is `‖v‖ = O(s⁻²)` and `‖v'‖ / ‖v‖ = O(s⁻¹)`. The decay bound is an upper bound on `‖v‖`; together
with the fold estimate `s⁻² = O(‖v‖)` it gives `‖v‖ ≍ s⁻²`, but alone it only gives `σ ≳ s²`. The
factor `s⁻¹` is where the amplitude pays for the growth of `σ`: `σ^{1/2} ‖v‖ = ‖v‖^{1/2} = O(s⁻¹)`
and `σ ‖v'‖ = O(s⁻¹)`. Hardy's inequality on a half-line
(`TauCeti.hardy_eLpNorm_Ioi_inv_smul_le`) removes it:
`‖s⁻¹ α‖_{L^q(b, ∞)} ≤ |α(b)| ‖s⁻¹‖_{L^q(b, ∞)} + q / (q - 1) ‖α'‖_{L^q(b, ∞)}` for
`1 < q < ∞` and `α` absolutely continuous on each `[b, x]`.

Together, on the tail the `W_u` terms of a longitudinal section `α v` are bounded by the `L_u`
term `‖σ Π_L (α' v)‖_{L^q} = ‖α'‖_{L^q}` of its image `α' v` under the linearized operator and by
the value `α(b)` (`TauCeti.eLpNorm_longitudinal_tailWeight_le`). These are the
longitudinal estimates for the Fredholm theory of the linearized operator `W_u → L_u` at a
degenerate end. A constant amplitude gives the multiples of the translation variation `v`, the
kernel of the longitudinal equation `α' = 0`.

## Main results

* `TauCeti.eLpNorm_tailWeight_smul_starProjection_smul`: the longitudinal `L_u` term of `g v` is
  `‖g‖_{L^q}`.
* `TauCeti.eLpNorm_sqrt_tailWeight_smul_smul_le`: the bound on `σ^{1/2} α v`.
* `TauCeti.eLpNorm_deriv_sqrt_tailWeight_smul_smul_le`: the bound on `(σ^{1/2} α v)'`.
* `TauCeti.eLpNorm_tailWeight_smul_deriv_starProjection_smul_le`: the bound on
  `σ ∇_s (Π_L (α v))`.
* `TauCeti.eLpNorm_longitudinal_tailWeight_le`: the three `W_u` terms of `α v` on the tail are
  bounded by `|α(b)| ‖s⁻¹‖_{L^q}` and `‖α'‖_{L^q}`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and *II*, arXiv:math/0505013 (the weighted spaces at a
  degenerate end).
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 327.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] {v : ℝ → E} {α g : ℝ → ℝ} {c a b K s : ℝ}
  {q : ℝ≥0∞}

namespace TauCeti

/-! ### Pointwise bounds on the tail -/

/-- `σ^{1/2} ‖v‖ = ‖v‖^{1/2}` for `σ = ‖v‖⁻¹`. -/
private theorem sqrt_inv_mul_self (x : ℝ) : √x⁻¹ * x = √x := by
  rw [Real.sqrt_inv, inv_mul_eq_div, Real.div_sqrt]

/-- The decay bound `s ‖v s‖^{1/2} ≤ K` makes `K` nonnegative. -/
private theorem nonneg_of_forall_mul_sqrt_le (hb : 0 < b)
    (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K) : 0 ≤ K :=
  (mul_nonneg (hb.trans (lt_add_one b)).le (Real.sqrt_nonneg _)).trans
    (hK (b + 1) (lt_add_one b))

/-- On the tail, `‖v‖^{1/2} ≤ K s⁻¹`. -/
private theorem sqrt_norm_le (hb : 0 < b) (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K)
    (hs : s ∈ Ioi b) : √‖v s‖ ≤ K * s⁻¹ := by
  have hs₀ : 0 < s := hb.trans hs
  rw [← div_eq_mul_inv, le_div_iff₀ hs₀, mul_comm]
  exact hK s hs

/-- `‖s⁻¹ r‖ = s⁻¹ ‖r‖` for `s > 0`. -/
private theorem norm_inv_mul (hs : 0 < s) (r : ℝ) : ‖s⁻¹ * r‖ = s⁻¹ * ‖r‖ := by
  rw [norm_mul, norm_inv, Real.norm_of_nonneg hs.le]

/-- A function differentiable at every point of the tail is continuous on it. -/
private theorem continuousOn_Ioi_of_differentiableAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hf : ∀ s ∈ Ioi b, DifferentiableAt ℝ f s) :
    ContinuousOn f (Ioi b) :=
  continuousOn_of_forall_continuousAt fun s hs ↦ (hf s hs).continuousAt

/-- `‖v‖⁻¹` is continuous on a tail where `v` is continuous and does not vanish. -/
private theorem continuousOn_inv_norm (hv : ContinuousOn v (Ioi b))
    (hne : ∀ s ∈ Ioi b, v s ≠ 0) : ContinuousOn (fun s ↦ ‖v s‖⁻¹) (Ioi b) :=
  hv.norm.inv₀ fun s hs ↦ norm_ne_zero_iff.2 (hne s hs)

/-- `σ = ‖v‖⁻¹` is continuous on the tail. -/
private theorem continuousOn_tailWeight (hab : a + 1 ≤ b) (hv : ContinuousOn v (Ioi b))
    (hne : ∀ s ∈ Ioi b, v s ≠ 0) : ContinuousOn (tailWeight v c a) (Ioi b) :=
  (continuousOn_inv_norm hv hne).congr fun s (hs : b < s) ↦
    tailWeight_of_add_one_le (hab.trans hs.le)

/-- `σ^{1/2} = ‖v‖^{-1/2}` is continuous on the tail. -/
private theorem continuousOn_sqrt_tailWeight (hab : a + 1 ≤ b) (hv : ContinuousOn v (Ioi b))
    (hne : ∀ s ∈ Ioi b, v s ≠ 0) : ContinuousOn (fun s ↦ √(tailWeight v c a s)) (Ioi b) :=
  (continuousOn_tailWeight hab hv hne).sqrt

section NormedSpace

variable [NormedSpace ℝ E]

/-- `‖σ^{1/2} r x‖ = ‖r‖ ‖x‖^{1/2}` for `σ = ‖x‖⁻¹`. -/
private theorem norm_sqrt_inv_norm_smul_smul (x : E) (r : ℝ) :
    ‖√‖x‖⁻¹ • (r • x)‖ = ‖r‖ * √‖x‖ := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_left_comm,
    sqrt_inv_mul_self]

/-- `‖σ r x‖ = ‖r‖` for `σ = ‖x‖⁻¹` and `x ≠ 0`. -/
private theorem norm_inv_norm_smul_smul {x : E} (hx : x ≠ 0) (r : ℝ) :
    ‖‖x‖⁻¹ • (r • x)‖ = ‖r‖ := by
  rw [norm_smul, norm_smul, norm_inv, norm_norm, mul_left_comm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), mul_one]

/-- The relative velocity bound `s ‖v' s‖ ≤ K ‖v s‖` reads `‖v'‖ ≤ K s⁻¹ ‖v‖` on the tail. -/
private theorem norm_deriv_le (hb : 0 < b) (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖)
    (hs : s ∈ Ioi b) : ‖deriv v s‖ ≤ K * s⁻¹ * ‖v s‖ := by
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (hb.trans hs), mul_comm]
  exact hK' s hs

/-- On the tail, `‖v'‖ σ^{1/2} ≤ (K² / b) s⁻¹` for `σ = ‖v‖⁻¹`. -/
private theorem norm_deriv_mul_sqrt_inv_le (hb : 0 < b) (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K)
    (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖) (hs : s ∈ Ioi b) :
    ‖deriv v s‖ * √‖v s‖⁻¹ ≤ K ^ 2 / b * s⁻¹ := by
  have hs₀ : 0 < s := hb.trans hs
  have hK₀ := nonneg_of_forall_mul_sqrt_le hb hK
  have hinv : s⁻¹ ≤ b⁻¹ := inv_anti₀ hb hs.out.le
  calc ‖deriv v s‖ * √‖v s‖⁻¹ ≤ K * s⁻¹ * ‖v s‖ * √‖v s‖⁻¹ := by
        gcongr; exact norm_deriv_le hb hK' hs
    _ = K * s⁻¹ * √‖v s‖ := by rw [mul_assoc, mul_comm ‖v s‖, sqrt_inv_mul_self _]
    _ ≤ K * s⁻¹ * (K * s⁻¹) := by gcongr; exact sqrt_norm_le hb hK hs
    _ ≤ K * b⁻¹ * (K * s⁻¹) := by gcongr
    _ = K ^ 2 / b * s⁻¹ := by ring

/-- On the tail, `‖σ^{1/2} α v'‖ ≤ (K² / b) |s⁻¹ α|` for `σ = ‖v‖⁻¹`. -/
private theorem norm_sqrt_inv_norm_smul_smul_deriv_le (hb : 0 < b)
    (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K) (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖)
    (hs : s ∈ Ioi b) :
    ‖√‖v s‖⁻¹ • (α s • deriv v s)‖ ≤ K ^ 2 / b * ‖s⁻¹ * α s‖ := by
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_inv_mul (hb.trans hs)]
  calc √‖v s‖⁻¹ * (‖α s‖ * ‖deriv v s‖) = ‖α s‖ * (‖deriv v s‖ * √‖v s‖⁻¹) := by ring
    _ ≤ ‖α s‖ * (K ^ 2 / b * s⁻¹) :=
        mul_le_mul_of_nonneg_left (norm_deriv_mul_sqrt_inv_le hb hK hK' hs) (norm_nonneg _)
    _ = K ^ 2 / b * (s⁻¹ * ‖α s‖) := by ring

/-- On the tail, `‖σ^{1/2} α' v‖ ≤ (K / b) |α'|` for `σ = ‖v‖⁻¹`. -/
private theorem norm_sqrt_inv_norm_smul_deriv_smul_le (hb : 0 < b)
    (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K) (hs : s ∈ Ioi b) :
    ‖√‖v s‖⁻¹ • (deriv α s • v s)‖ ≤ K / b * ‖deriv α s‖ := by
  have hK₀ := nonneg_of_forall_mul_sqrt_le hb hK
  have hinv : s⁻¹ ≤ b⁻¹ := inv_anti₀ hb hs.out.le
  rw [norm_sqrt_inv_norm_smul_smul]
  calc ‖deriv α s‖ * √‖v s‖ ≤ ‖deriv α s‖ * (K * s⁻¹) := by
        gcongr; exact sqrt_norm_le hb hK hs
    _ ≤ ‖deriv α s‖ * (K * b⁻¹) := by gcongr
    _ = K / b * ‖deriv α s‖ := by ring

/-! ### The weighted term of a longitudinal section -/

/-- **The weighted term `σ^{1/2} α v` of a longitudinal section.** On a tail `(b, ∞)` with
`a + 1 ≤ b`, `0 < b`, `v` continuous and nonvanishing and the decay bound `s ‖v s‖^{1/2} ≤ K`,
the term `σ^{1/2} α v` of the norms of `W_u` and of `L_u` is bounded by `K ‖s⁻¹ α‖_{L^q}`. -/
theorem eLpNorm_sqrt_tailWeight_smul_smul_le (hab : a + 1 ≤ b) (hb : 0 < b)
    (hv : ContinuousOn v (Ioi b)) (hne : ∀ s ∈ Ioi b, v s ≠ 0)
    (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K)
    (hα : AEStronglyMeasurable α (volume.restrict (Ioi b))) :
    eLpNorm (fun s ↦ √(tailWeight v c a s) • (α s • v s)) q (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal K * eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b)) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((continuousOn_sqrt_tailWeight hab hv hne).aestronglyMeasurable measurableSet_Ioi).smul
      (hα.smul (hv.aestronglyMeasurable measurableSet_Ioi)))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : b < s) ↦ ?_) q
  simp only [Pi.smul_apply']
  rw [tailWeight_of_add_one_le (hab.trans hs.le), norm_sqrt_inv_norm_smul_smul,
    norm_inv_mul (hb.trans hs)]
  calc ‖α s‖ * √‖v s‖ ≤ ‖α s‖ * (K * s⁻¹) := by gcongr; exact sqrt_norm_le hb hK hs
    _ = K * (s⁻¹ * ‖α s‖) := by ring

end NormedSpace

variable [InnerProductSpace ℝ E]

/-- On the tail, `(σ^{1/2} α v)' = (σ^{1/2})' α v + σ^{1/2} α' v + σ^{1/2} α v'`, where
`σ^{1/2} = ‖v‖^{-1/2}`. -/
private theorem deriv_sqrt_tailWeight_smul_smul (hab : a + 1 ≤ b)
    (hv : DifferentiableAt ℝ v s) (hne : v s ≠ 0) (hα : DifferentiableAt ℝ α s)
    (hs : s ∈ Ioi b) :
    deriv (fun s ↦ √(tailWeight v c a s) • (α s • v s)) s =
      deriv (fun s ↦ √‖v s‖⁻¹) s • (α s • v s) + √‖v s‖⁻¹ • (deriv α s • v s) +
        √‖v s‖⁻¹ • (α s • deriv v s) := by
  have heq : (fun s ↦ √(tailWeight v c a s) • (α s • v s)) =ᶠ[𝓝 s]
      fun s ↦ √‖v s‖⁻¹ • (α s • v s) :=
    eventually_of_mem (Ioi_mem_nhds hs) fun t (ht : b < t) ↦ by
      simp only [tailWeight_of_add_one_le (hab.trans ht.le)]
  have hd : DifferentiableAt ℝ (fun s ↦ √‖v s‖⁻¹) s :=
    ((hv.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).sqrt (inv_ne_zero (norm_ne_zero_iff.2 hne))
  have hD : HasDerivAt (fun s ↦ √‖v s‖⁻¹ • (α s • v s))
      (√‖v s‖⁻¹ • (α s • deriv v s + deriv α s • v s) +
        deriv (fun s ↦ √‖v s‖⁻¹) s • (α s • v s)) s :=
    hd.hasDerivAt.smul (hα.hasDerivAt.smul hv.hasDerivAt)
  rw [heq.deriv_eq, hD.deriv, smul_add]
  abel

/-- On the tail, `‖(σ^{1/2})' α v‖ ≤ (K² / b) |s⁻¹ α|` for `σ = ‖v‖⁻¹`. -/
private theorem norm_deriv_sqrt_inv_norm_smul_smul_le (hb : 0 < b)
    (hv : DifferentiableAt ℝ v s) (hne : v s ≠ 0) (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K)
    (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖) (hs : s ∈ Ioi b) :
    ‖deriv (fun s ↦ √‖v s‖⁻¹) s • (α s • v s)‖ ≤ K ^ 2 / b * ‖s⁻¹ * α s‖ := by
  have hd := abs_deriv_sqrt_inv_norm_le hv hne
  have hn : ‖v s‖ ≠ 0 := norm_ne_zero_iff.2 hne
  refine le_trans ?_ (norm_sqrt_inv_norm_smul_smul_deriv_le (α := α) hb hK hK' hs)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc |deriv (fun s ↦ √‖v s‖⁻¹) s| * (|α s| * ‖v s‖)
      ≤ ‖deriv v s‖ * ‖v s‖⁻¹ * √‖v s‖⁻¹ * (|α s| * ‖v s‖) := by gcongr
    _ = √‖v s‖⁻¹ * (|α s| * ‖deriv v s‖) := by field_simp

/-- A multiple of `x` is fixed by the projection onto `ℝ ∙ x`. -/
private theorem starProjection_span_singleton_smul_self (x : E) (r : ℝ) :
    (ℝ ∙ x).starProjection (r • x) = r • x :=
  Submodule.starProjection_eq_self_iff.2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-! ### The `L_u` norm of a longitudinal section -/

/-- **The longitudinal `L_u` term of a longitudinal section.** On a tail where `v` is continuous
and does not vanish, `σ Π_L (g v)` has norm `|g|`, so its `L^q` norm is that of `g`. -/
theorem eLpNorm_tailWeight_smul_starProjection_smul (hab : a + 1 ≤ b)
    (hv : ContinuousOn v (Ioi b)) (hne : ∀ s ∈ Ioi b, v s ≠ 0)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi b))) :
    eLpNorm (fun s ↦ tailWeight v c a s • (ℝ ∙ v s).starProjection (g s • v s)) q
        (volume.restrict (Ioi b)) = eLpNorm g q (volume.restrict (Ioi b)) := by
  simp_rw [starProjection_span_singleton_smul_self]
  refine eLpNorm_congr_norm_ae
    (((continuousOn_tailWeight hab hv hne).aestronglyMeasurable measurableSet_Ioi).smul
      (hg.smul (hv.aestronglyMeasurable measurableSet_Ioi))) hg
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : b < s) ↦ ?_)
  rw [tailWeight_of_add_one_le (hab.trans hs.le), norm_inv_norm_smul_smul (hne s hs)]

/-! ### The `W_u` norm of a longitudinal section -/

/-- **The longitudinal `W_u` term of a longitudinal section.** On a tail `(b, ∞)` with
`a + 1 ≤ b`, `0 < b` and the relative velocity bound `s ‖v' s‖ ≤ K ‖v s‖`, the term
`σ ∇_s (Π_L (α v)) = σ (α' v + α v')` of the norm of `W_u` is bounded by
`‖α'‖_{L^q} + K ‖s⁻¹ α‖_{L^q}` for `q ≥ 1`. -/
theorem eLpNorm_tailWeight_smul_deriv_starProjection_smul_le [CompleteSpace E] (hq : 1 ≤ q)
    (hab : a + 1 ≤ b) (hb : 0 < b) (hv : ∀ s ∈ Ioi b, DifferentiableAt ℝ v s)
    (hne : ∀ s ∈ Ioi b, v s ≠ 0) (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖)
    (hα : ∀ s ∈ Ioi b, DifferentiableAt ℝ α s) :
    eLpNorm (fun s ↦ tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (α s • v s)) s)
        q (volume.restrict (Ioi b)) ≤
      eLpNorm (deriv α) q (volume.restrict (Ioi b)) +
        ENNReal.ofReal K * eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b)) := by
  have hvc := continuousOn_Ioi_of_differentiableAt hv
  have hσ : AEStronglyMeasurable (fun s ↦ ‖v s‖⁻¹) (volume.restrict (Ioi b)) :=
    (continuousOn_inv_norm hvc hne).aestronglyMeasurable measurableSet_Ioi
  -- On the tail, `σ (α v)' = σ α' v + σ α v'`.
  have hsplit : (fun s ↦ tailWeight v c a s • deriv (fun s ↦ α s • v s) s) =ᵐ[volume.restrict
      (Ioi b)] (fun s ↦ ‖v s‖⁻¹ • (deriv α s • v s)) + fun s ↦ ‖v s‖⁻¹ • (α s • deriv v s) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : b < s) ↦ by
      have h : HasDerivAt (fun s ↦ α s • v s) (α s • deriv v s + deriv α s • v s) s :=
        (hα s hs).hasDerivAt.smul (hv s hs).hasDerivAt
      dsimp only [Pi.add_apply]
      rw [← smul_add, tailWeight_of_add_one_le (hab.trans hs.le), h.deriv, add_comm]
  simp_rw [starProjection_span_singleton_smul_self]
  rw [eLpNorm_congr_ae hsplit]
  refine (eLpNorm_add_le hq).trans (add_le_add ?_ ?_)
  · -- `σ α' v` has norm `|α'|`
    exact eLpNorm_mono_ae (hσ.smul ((aestronglyMeasurable_deriv α _).smul
      (hvc.aestronglyMeasurable measurableSet_Ioi)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        (norm_inv_norm_smul_smul (hne s hs) _).le)
  · -- `σ α v'` has norm at most `K |s⁻¹ α|`
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hσ.smul
      (((continuousOn_Ioi_of_differentiableAt hα).aestronglyMeasurable measurableSet_Ioi).smul
        (aestronglyMeasurable_deriv v _)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_) q
    have hn : 0 < ‖v s‖ := norm_pos_iff.2 (hne s hs)
    simp only [Pi.smul_apply', norm_smul, norm_inv, norm_norm, norm_inv_mul (hb.trans hs)]
    calc ‖v s‖⁻¹ * (‖α s‖ * ‖deriv v s‖) ≤ ‖v s‖⁻¹ * (‖α s‖ * (K * s⁻¹ * ‖v s‖)) := by
          gcongr; exact norm_deriv_le hb hK' hs
      _ = K * (s⁻¹ * ‖α s‖) := by field_simp

/-- **The derivative term `(σ^{1/2} α v)'` of a longitudinal section.** On a tail `(b, ∞)` with
`a + 1 ≤ b`, `0 < b`, the decay bound `s ‖v s‖^{1/2} ≤ K` and the relative-velocity bound
`s ‖v' s‖ ≤ K ‖v s‖`, the term `(σ^{1/2} α v)'` of the norm of `W_u` is bounded by
`(K / b) ‖α'‖_{L^q} + 2 (K² / b) ‖s⁻¹ α‖_{L^q}` for `q ≥ 1`. -/
theorem eLpNorm_deriv_sqrt_tailWeight_smul_smul_le [CompleteSpace E] (hq : 1 ≤ q)
    (hab : a + 1 ≤ b) (hb : 0 < b) (hv : ∀ s ∈ Ioi b, DifferentiableAt ℝ v s)
    (hne : ∀ s ∈ Ioi b, v s ≠ 0) (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K)
    (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖)
    (hα : ∀ s ∈ Ioi b, DifferentiableAt ℝ α s) :
    eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • (α s • v s)) q (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal (K / b) * eLpNorm (deriv α) q (volume.restrict (Ioi b)) +
        2 * (ENNReal.ofReal (K ^ 2 / b) *
          eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b))) := by
  have hvc := continuousOn_Ioi_of_differentiableAt hv
  have hvm : AEStronglyMeasurable v (volume.restrict (Ioi b)) :=
    hvc.aestronglyMeasurable measurableSet_Ioi
  have hαm : AEStronglyMeasurable α (volume.restrict (Ioi b)) :=
    (continuousOn_Ioi_of_differentiableAt hα).aestronglyMeasurable measurableSet_Ioi
  have hr : AEStronglyMeasurable (fun s ↦ √‖v s‖⁻¹) (volume.restrict (Ioi b)) :=
    (continuousOn_inv_norm hvc hne).sqrt.aestronglyMeasurable measurableSet_Ioi
  -- The three terms of `(σ^{1/2} α v)' = (σ^{1/2})' α v + σ^{1/2} α' v + σ^{1/2} α v'`.
  set A : ℝ → E := fun s ↦ deriv (fun s ↦ √‖v s‖⁻¹) s • (α s • v s)
  set P : ℝ → E := fun s ↦ √‖v s‖⁻¹ • (deriv α s • v s)
  set C : ℝ → E := fun s ↦ √‖v s‖⁻¹ • (α s • deriv v s)
  have hsplit : (deriv fun s ↦ √(tailWeight v c a s) • (α s • v s)) =ᵐ[volume.restrict (Ioi b)]
      A + P + C :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      deriv_sqrt_tailWeight_smul_smul hab (hv s hs) (hne s hs) (hα s hs) hs
  -- `‖(σ^{1/2})' α v‖` and `‖σ^{1/2} α v'‖` are at most `(K² / b) |s⁻¹ α|`, and
  -- `‖σ^{1/2} α' v‖ ≤ (K / b) |α'|`.
  have hA : eLpNorm A q (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal (K ^ 2 / b) * eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b)) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((aestronglyMeasurable_deriv _ _).smul (hαm.smul hvm))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        norm_deriv_sqrt_inv_norm_smul_smul_le hb (hv s hs) (hne s hs) hK hK' hs) q
  have hP : eLpNorm P q (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal (K / b) * eLpNorm (deriv α) q (volume.restrict (Ioi b)) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hr.smul ((aestronglyMeasurable_deriv α _).smul hvm))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        norm_sqrt_inv_norm_smul_deriv_smul_le hb hK hs) q
  have hC : eLpNorm C q (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal (K ^ 2 / b) * eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b)) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hr.smul (hαm.smul (aestronglyMeasurable_deriv v _)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        norm_sqrt_inv_norm_smul_smul_deriv_le hb hK hK' hs) q
  rw [eLpNorm_congr_ae hsplit]
  calc eLpNorm (A + P + C) q (volume.restrict (Ioi b))
      ≤ eLpNorm A q (volume.restrict (Ioi b)) + eLpNorm P q (volume.restrict (Ioi b)) +
          eLpNorm C q (volume.restrict (Ioi b)) :=
        (eLpNorm_add_le hq).trans (add_le_add_left (eLpNorm_add_le hq) _)
    _ ≤ _ := by
        refine (add_le_add (add_le_add hA hP) hC).trans_eq ?_
        ring

/-- **The `W_u` terms of a longitudinal section on a tail.** Let `1 < q < ∞`, let the velocity
satisfy the decay bound `s ‖v s‖^{1/2} ≤ K` and the relative-velocity bound
`s ‖v' s‖ ≤ K ‖v s‖` on a tail `(b, ∞)` with `a + 1 ≤ b` and `0 < b`, and let the amplitude `α`
be absolutely continuous on every `[b, x]` and differentiable on `(b, ∞)`. Then the three terms
`σ^{1/2} α v`, `(σ^{1/2} α v)'` and `σ ∇_s (Π_L (α v))` of the norm of `W_u` of the longitudinal
section `α v` have `L^q(b, ∞)` norms summing to at most
`M (|α(b)| ‖s⁻¹‖_{L^q(b, ∞)} + ‖α'‖_{L^q(b, ∞)})`, with
`M = 1 + K / b + 2 (K + K² / b) (1 + q / (q - 1))`. Here `‖α'‖_{L^q(b, ∞)}` is the `L_u` term
`‖σ Π_L (α' v)‖_{L^q(b, ∞)}` of the image `α' v` of `α v` under the linearized operator
(`TauCeti.eLpNorm_tailWeight_smul_starProjection_smul`). -/
theorem eLpNorm_longitudinal_tailWeight_le [CompleteSpace E] (hq : 1 < q)
    (hq' : q ≠ ∞) (hab : a + 1 ≤ b) (hb : 0 < b) (hv : ∀ s ∈ Ioi b, DifferentiableAt ℝ v s)
    (hne : ∀ s ∈ Ioi b, v s ≠ 0) (hK : ∀ s ∈ Ioi b, s * √‖v s‖ ≤ K)
    (hK' : ∀ s ∈ Ioi b, s * ‖deriv v s‖ ≤ K * ‖v s‖)
    (hαac : ∀ x, b ≤ x → AbsolutelyContinuousOnInterval α b x)
    (hα : ∀ s ∈ Ioi b, DifferentiableAt ℝ α s) :
    eLpNorm (fun s ↦ √(tailWeight v c a s) • (α s • v s)) q (volume.restrict (Ioi b)) +
        eLpNorm (deriv fun s ↦ √(tailWeight v c a s) • (α s • v s)) q
          (volume.restrict (Ioi b)) +
        eLpNorm
          (fun s ↦ tailWeight v c a s • deriv (fun s ↦ (ℝ ∙ v s).starProjection (α s • v s)) s)
          q (volume.restrict (Ioi b)) ≤
      (1 + ENNReal.ofReal (K / b) + 2 * (ENNReal.ofReal K + ENNReal.ofReal (K ^ 2 / b)) *
          (1 + ENNReal.ofReal (q.toReal / (q.toReal - 1)))) *
        (‖α b‖ₑ * eLpNorm (fun s : ℝ ↦ s⁻¹) q (volume.restrict (Ioi b)) +
          eLpNorm (deriv α) q (volume.restrict (Ioi b))) := by
  -- Hardy's inequality bounds `X = ‖s⁻¹ α‖` by `N + c D`, for `N = |α(b)| ‖s⁻¹‖` and `D = ‖α'‖`.
  have hX : eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b)) ≤
      ‖α b‖ₑ * eLpNorm (fun s : ℝ ↦ s⁻¹) q (volume.restrict (Ioi b)) +
        ENNReal.ofReal (q.toReal / (q.toReal - 1)) *
          eLpNorm (deriv α) q (volume.restrict (Ioi b)) := by
    simpa only [smul_eq_mul] using hardy_eLpNorm_Ioi_inv_smul_le hq hq' hb.le hαac
  have h₁ := eLpNorm_sqrt_tailWeight_smul_smul_le (q := q) (c := c) hab hb
    (continuousOn_Ioi_of_differentiableAt hv) hne hK
    ((continuousOn_Ioi_of_differentiableAt hα).aestronglyMeasurable measurableSet_Ioi)
  have h₂ := eLpNorm_deriv_sqrt_tailWeight_smul_smul_le (c := c) hq.le hab hb hv hne hK hK' hα
  have h₃ := eLpNorm_tailWeight_smul_deriv_starProjection_smul_le (c := c) hq.le hab hb hv hne
    hK' hα
  generalize eLpNorm (fun s ↦ s⁻¹ * α s) q (volume.restrict (Ioi b)) = X at hX h₁ h₂ h₃
  generalize ‖α b‖ₑ * eLpNorm (fun s : ℝ ↦ s⁻¹) q (volume.restrict (Ioi b)) = N at hX ⊢
  generalize eLpNorm (deriv α) q (volume.restrict (Ioi b)) = D at hX h₂ h₃ ⊢
  generalize ENNReal.ofReal K = k at h₁ h₃ ⊢
  generalize ENNReal.ofReal (K / b) = k₁ at h₂ ⊢
  generalize ENNReal.ofReal (K ^ 2 / b) = k₂ at h₂ ⊢
  generalize ENNReal.ofReal (q.toReal / (q.toReal - 1)) = C at hX ⊢
  -- The three terms sum to at most `(1 + k₁) D + 2 (k + k₂) X`.
  calc _ ≤ k * X + (k₁ * D + 2 * (k₂ * X)) + (D + k * X) := add_le_add (add_le_add h₁ h₂) h₃
    _ = (1 + k₁) * D + 2 * (k + k₂) * X := by ring
    _ ≤ (1 + k₁) * D + 2 * (k + k₂) * (N + C * D) := by gcongr
    _ ≤ (1 + k₁) * D + 2 * (k + k₂) * (N + C * D) +
          ((1 + k₁) * N + 2 * (k + k₂) * C * N + 2 * (k + k₂) * D) := le_self_add
    _ = _ := by ring

end TauCeti
