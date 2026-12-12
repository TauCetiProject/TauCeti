/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Convex.RegularizedMinimum
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Hessian bounds for smooth finite minima

The Hessian chain rule bounds the Hessian of a regularized minimum by the weighted
average of the input Hessians. The bounds hold on `C²` manifolds with `C¹` metrics,
including at boundary points. Inputs separated from the minimum by a strict value
gap have zero weight.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Real
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {f : Fin (n + 1) → M → ℝ} {x : M} {δ : ℝ}

/-- A finite regularized minimum is smooth wherever all input functions are smooth. -/
theorem contMDiffAt_finiteRegularizedMin (hδ : 0 < δ) {k : ℕ∞}
    (hf : ∀ i, ContMDiffAt I 𝓘(ℝ) k (f i) x) :
    ContMDiffAt I 𝓘(ℝ) k (fun y ↦ finiteRegularizedMin δ hδ n (fun i ↦ f i y)) x := by
  have houter : ContDiff ℝ k (finiteRegularizedMin δ hδ n) :=
    (contDiff_finiteRegularizedMin δ hδ n).of_le (WithTop.coe_le_coe.2 le_top)
  exact houter.comp_contMDiffAt (contMDiffAt_pi_module_iff.2 hf)

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private theorem hessian_sub_at {a b : M → ℝ}
    (ha : ContMDiffAt I 𝓘(ℝ) 2 a x) (hb : ContMDiffAt I 𝓘(ℝ) 2 b x)
    (v : TangentSpace I x) :
    hessian I (a - b) x v v = hessian I a x v v - hessian I b x v v :=
  I.hessian_sub_of_mdifferentiableAt_mgradient
    (ha.eventually_mdifferentiableAt two_ne_zero) (hb.eventually_mdifferentiableAt two_ne_zero)
    (mdifferentiableAt_mgradient ha) (mdifferentiableAt_mgradient hb) v v

/-- The convex regularized absolute value contributes a nonpositive Hessian term
to the binary minimum. -/
private theorem hessian_regularizedMin_le (hδ : 0 < δ) {a b : M → ℝ}
    (ha : ContMDiffAt I 𝓘(ℝ) 2 a x) (hb : ContMDiffAt I 𝓘(ℝ) 2 b x)
    (v : TangentSpace I x) :
    hessian I (fun y ↦ regularizedMin δ hδ (a y) (b y)) x v v ≤
      (1 - deriv (regularizedAbs δ hδ) (a x - b x)) / 2 * hessian I a x v v +
      (1 + deriv (regularizedAbs δ hδ) (a x - b x)) / 2 * hessian I b x v v := by
  have hab := ha.sub hb
  have hρ : ContDiffAt ℝ 2 (regularizedAbs δ hδ) ((a - b) x) :=
    ((contDiff_regularizedAbs δ hδ).of_le (by simp)).contDiffAt
  have hρab := hρ.contMDiffAt.comp x hab
  have hs : ContMDiffAt I 𝓘(ℝ) 2 (a + b - (regularizedAbs δ hδ ∘ (a - b))) x :=
    (ha.add hb).sub hρab
  have hadd : hessian I (a + b) x v v = hessian I a x v v + hessian I b x v v :=
    I.hessian_add_of_mdifferentiableAt_mgradient
      (ha.eventually_mdifferentiableAt two_ne_zero) (hb.eventually_mdifferentiableAt two_ne_zero)
      (mdifferentiableAt_mgradient ha) (mdifferentiableAt_mgradient hb) v v
  have hhalf : (fun y ↦ regularizedMin δ hδ (a y) (b y)) =
      (2⁻¹ : ℝ) • (a + b - (regularizedAbs δ hδ ∘ (a - b))) := by
    funext y
    simp only [regularizedMin_def, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
      Function.comp_apply, div_eq_mul_inv, mul_comm]
  have hsub := hessian_sub_at (a := a + b) (b := regularizedAbs δ hδ ∘ (a - b))
    (ha.add hb) hρab v
  rw [hhalf, I.hessian_smul_of_mdifferentiableAt_mgradient _
    (mdifferentiableAt_mgradient hs), hsub, hadd, hessian_comp hρ hab v v, hessian_sub_at ha hb]
  simp only [Pi.sub_apply]
  have hpos := mul_nonneg (deriv2_regularizedAbs_nonneg δ hδ (a x - b x))
    (sq_nonneg (mvfderiv I (a - b) x v))
  nlinarith only [hpos]

/-- The diagonal Hessian of the finite smooth minimum is bounded above by the derivative
weights applied to the input Hessians. -/
theorem hessian_finiteRegularizedMin_le_sum (hδ : 0 < δ)
    (hf : ∀ i, ContMDiffAt I 𝓘(ℝ) 2 (f i) x) (v : TangentSpace I x) :
    hessian I (fun y ↦ finiteRegularizedMin δ hδ n (fun i ↦ f i y)) x v v ≤
      ∑ i, finiteRegularizedMinWeight δ hδ n (fun j ↦ f j x) i * hessian I (f i) x v v := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t (y : M) := finiteRegularizedMin δ hδ n (fun i ↦ f i.succ y)
    let d := deriv (regularizedAbs δ hδ) (f 0 x - t x)
    have ht : ContMDiffAt I 𝓘(ℝ) 2 t x :=
      contMDiffAt_finiteRegularizedMin hδ (fun i ↦ hf i.succ)
    have hd : 0 ≤ (1 + d) / 2 := by
      rw [← (hasDerivAt_regularizedMin_right δ hδ (f 0 x) (t x)).deriv]
      exact (regularizedMin_partial_derivatives δ hδ _ _).2.1
    calc
      _ ≤ (1 - d) / 2 * hessian I (f 0) x v v + (1 + d) / 2 * hessian I t x v v := by
        simpa only [finiteRegularizedMin_succ, Fin.tail_def, t, d] using
          hessian_regularizedMin_le hδ (hf 0) ht v
      _ ≤ (1 - d) / 2 * hessian I (f 0) x v v +
          (1 + d) / 2 * ∑ i : Fin (n + 1),
            finiteRegularizedMinWeight δ hδ n (fun j ↦ f j.succ x) i *
              hessian I (f i.succ) x v v :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (fun i ↦ hf i.succ)) hd)
      _ = _ := by
        rw [Finset.mul_sum, Fin.sum_univ_succ (f := fun i : Fin (n + 2) ↦
          finiteRegularizedMinWeight δ hδ (n + 1) (fun j ↦ f j x) i * hessian I (f i) x v v)]
        simp only [finiteRegularizedMinWeight_succ_zero, finiteRegularizedMinWeight_succ_succ,
          Fin.tail_def, ← mul_assoc, d, t]

/-- A common Hessian bound is preserved if it holds for every input with nonzero weight. -/
theorem hessian_finiteRegularizedMin_le (hδ : 0 < δ)
    (hf : ∀ i, ContMDiffAt I 𝓘(ℝ) 2 (f i) x) (v : TangentSpace I x) {B : ℝ}
    (hB : ∀ i, finiteRegularizedMinWeight δ hδ n (fun j ↦ f j x) i ≠ 0 →
      hessian I (f i) x v v ≤ B) :
    hessian I (fun y ↦ finiteRegularizedMin δ hδ n (fun i ↦ f i y)) x v v ≤ B := by
  refine (hessian_finiteRegularizedMin_le_sum hδ hf v).trans ?_
  calc
    _ ≤ ∑ i, finiteRegularizedMinWeight δ hδ n (fun j ↦ f j x) i * B := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : finiteRegularizedMinWeight δ hδ n (fun j ↦ f j x) i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_left (hB i hi) (finiteRegularizedMinWeight_nonneg δ hδ n _ i)
    _ = B := by simp only [← Finset.sum_mul, sum_finiteRegularizedMinWeight, one_mul]

/-- The pointwise minimum of finitely many `Cᵏ` functions admits a uniform `Cᵏ` approximation
from below for `k ≥ 2`. On a prescribed set it retains the common Hessian bound of inputs whose
values lie within a fixed positive distance of the minimum. -/
theorem exists_contMDiff_hessian_le_approx_iInf {k : ℕ∞} (hk : 2 ≤ k)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ) k (f i))
    {S : Set M} {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {B : (y : M) → TangentSpace I y → ℝ}
    (hB : ∀ y ∈ S, ∀ i, f i y ≤ (⨅ j, f j y) + a →
      ∀ v, hessian I (f i) y v v ≤ B y v) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) k u ∧
      (∀ y, (⨅ j, f j y) - ε ≤ u y ∧ u y ≤ ⨅ j, f j y) ∧
      ∀ y ∈ S, ∀ v, hessian I u y v v ≤ B y v := by
  let b : ℝ := (n : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let w := min ε a / (2 * b)
  have hw : 0 < w := div_pos (lt_min hε ha) (mul_pos zero_lt_two hb)
  have hbε : w * (2 * b) ≤ ε :=
    (div_mul_cancel₀ _ (by positivity : 2 * b ≠ 0)).trans_le (min_le_left _ _)
  have hba : w * (2 * b) ≤ a :=
    (div_mul_cancel₀ _ (by positivity : 2 * b ≠ 0)).trans_le (min_le_right _ _)
  have herror : (n : ℝ) * w / 2 ≤ ε := by
    dsimp [b] at hbε
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hw.le]
  have hgap : 2 * (n : ℝ) * w ≤ a := by
    dsimp [b] at hba
    nlinarith
  refine ⟨fun y ↦ finiteRegularizedMin w hw n (fun i ↦ f i y),
    fun y ↦ contMDiffAt_finiteRegularizedMin hw (fun i ↦ (hf i).contMDiffAt), ?_, ?_⟩
  · intro y
    exact ⟨(sub_le_sub_left herror _).trans (iInf_sub_le_finiteRegularizedMin w hw n _),
      finiteRegularizedMin_le_iInf w hw n _⟩
  · intro y hy v
    refine hessian_finiteRegularizedMin_le hw
      (fun i ↦ (hf i).contMDiffAt.of_le (WithTop.coe_le_coe.2 hk)) v ?_
    intro i hi
    refine hB y hy i (le_of_not_gt fun h ↦ hi ?_) v
    exact finiteRegularizedMinWeight_eq_zero_of_iInf_gap w hw n _ i (by linarith only [hgap, h])

end TauCeti.Manifold
