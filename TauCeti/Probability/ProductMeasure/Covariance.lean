/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.Chebyshev

/-!
# Monotone functions of independent coordinates are nonnegatively correlated

Let `μ` be a finite product of probability measures on totally preordered spaces, for instance the
law of a vector of independent real random variables. Two functions that are monotone for the
coordinatewise order have nonnegative covariance under `μ`.

## Main results

* `ProbabilityTheory.covariance_nonneg_of_monotone`: **Harris's inequality**, `0 ≤ Cov(f, g)` for
  monotone `f` and `g` under a finite product measure.
* `ProbabilityTheory.integral_mul_integral_le_integral_mul_of_monotone`: the same inequality as
  `(∫ f) (∫ g) ≤ ∫ f g`.
* `ProbabilityTheory.covariance_nonpos_of_monotone_of_antitone`: the covariance of a monotone and
  an antitone function is nonpositive.

## Implementation notes

For bounded functions the proof is by induction on the number of coordinates. Condition on all
coordinates but one: the conditional covariance is nonnegative by induction, and the conditional
means are increasing functions of the remaining coordinate, to which Chebyshev's association
inequality `MeasureTheory.integral_mul_integral_le_of_ae_prod` applies. A coordinatewise monotone
function need not be measurable, and its sections are known to be measurable only for almost every
value of the remaining coordinate, so the conditional means are known to be increasing only on a set
of full measure. This is why Chebyshev's inequality has an almost sure hypothesis. General
functions are truncated to `[-n, n]`, which keeps them monotone.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960), Lemma 4.1.
* J. D. Esary, F. Proschan and D. W. Walkup, *Association of random variables, with applications*,
  Ann. Math. Statist. 38 (1967), 1466–1474, Theorem 2.1, p. 1467.
-/

public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-! ### Bounded functions -/

section Bounded

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Preorder α] [Preorder β]

/-- Bounded monotone functions are nonnegatively correlated under `μ`. -/
private def BoundedHarris (μ : Measure α) : Prop :=
  ∀ ⦃f g : α → ℝ⦄, Monotone f → Monotone g → AEStronglyMeasurable f μ →
    AEStronglyMeasurable g μ → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) → (∀ x, ‖g x‖ ≤ C) →
      (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ

/-- The inductive step: one totally preordered coordinate is added. -/
private theorem BoundedHarris.prod [Std.Total (α := α) (· ≤ ·)] (μ : Measure α)
    [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν] (hν : BoundedHarris ν) :
    BoundedHarris (μ.prod ν) := by
  intro f g hf hg hfm hgm C hfC hgC
  have hfi : Integrable f (μ.prod ν) := .of_bound hfm C (ae_of_all _ hfC)
  have hgi : Integrable g (μ.prod ν) := .of_bound hgm C (ae_of_all _ hgC)
  have hfgi : Integrable (fun p ↦ f p * g p) (μ.prod ν) := hgi.bdd_mul hfm (ae_of_all _ hfC)
  have hbound {k : α × β → ℝ} (hk : ∀ p, ‖k p‖ ≤ C) (x : α) : ‖∫ y, k (x, y) ∂ν‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ fun y ↦ hk (x, y))
  -- The conditional means are increasing wherever the sections are measurable.
  have hmono {k : α × β → ℝ} (hk : Monotone k) (hkC : ∀ p, ‖k p‖ ≤ C) {x x' : α}
      (hx : AEStronglyMeasurable (fun y ↦ k (x, y)) ν)
      (hx' : AEStronglyMeasurable (fun y ↦ k (x', y)) ν) (hxx' : x ≤ x') :
      ∫ y, k (x, y) ∂ν ≤ ∫ y, k (x', y) ∂ν :=
    integral_mono (.of_bound hx C (ae_of_all _ fun y ↦ hkC _))
      (.of_bound hx' C (ae_of_all _ fun y ↦ hkC _)) fun y ↦ hk ⟨hxx', le_rfl⟩
  have hsec := hfm.prodMk_left.and hgm.prodMk_left
  rw [integral_prod _ hfi, integral_prod _ hgi, integral_prod _ hfgi]
  have hFG := hgi.integral_prod_left.bdd_mul hfi.integral_prod_left.aestronglyMeasurable
    (ae_of_all _ (hbound hfC))
  refine ((integral_mul_integral_le_of_ae_prod hfi.integral_prod_left hgi.integral_prod_left hFG
    ?_).trans_eq (by rw [probReal_univ, one_mul])).trans
      (integral_mono_ae hFG hfgi.integral_prod_left ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsec,
      Measure.quasiMeasurePreserving_snd.ae hsec] with p hp hp'
    rcases Std.Total.total (r := (· ≤ ·)) p.1 p.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hf hfC hp.1 hp'.1 h))
        (sub_nonpos.mpr (hmono hg hgC hp.2 hp'.2 h))
    · exact mul_nonneg (sub_nonneg.mpr (hmono hf hfC hp'.1 hp.1 h))
        (sub_nonneg.mpr (hmono hg hgC hp'.2 hp.2 h))
  · filter_upwards [hsec] with x hx
    exact hν (fun _ _ h ↦ hf ⟨le_rfl, h⟩) (fun _ _ h ↦ hg ⟨le_rfl, h⟩) hx.1 hx.2 C
      (fun _ ↦ hfC _) fun _ ↦ hgC _

/-- The inequality passes to the image under a monotone equivalence with monotone inverse. -/
private theorem BoundedHarris.of_measurePreserving {μ : Measure α} {ν : Measure β}
    (hν : BoundedHarris ν) (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (hmono : Monotone e.symm) :
    BoundedHarris μ := by
  intro f g hf hg hfm hgm C hfC hgC
  have he' := he.symm e
  have h := hν (hf.comp hmono) (hg.comp hmono) (hfm.comp_measurePreserving he')
    (hgm.comp_measurePreserving he') C (fun _ ↦ hfC _) fun _ ↦ hgC _
  simpa only [Function.comp_apply, he'.integral_comp' (g := f), he'.integral_comp' (g := g),
    he'.integral_comp' (g := fun x ↦ f x * g x)] using h

private theorem boundedHarris_pi_fin : ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Preorder (α i)] [∀ i, Std.Total (α := α i) (· ≤ ·)] (ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (ν i)], BoundedHarris (Measure.pi ν)
  | 0, α, _, _, _, ν, _ => fun f g _ _ _ _ _ _ _ ↦ by
    have h (k : (∀ i, α i) → ℝ) : k = fun _ ↦ k finZeroElim :=
      funext fun _ ↦ congrArg k (Subsingleton.elim _ _)
    rw [h f, h g]
    simp
  | n + 1, _, _, _, _, ν, _ =>
    ((boundedHarris_pi_fin n fun j ↦ ν (Fin.succAbove 0 j)).prod (ν 0)).of_measurePreserving
      _ (measurePreserving_piFinSuccAbove ν 0) fun _ _ h ↦
        Fin.forall_fin_succ.mpr ⟨h.1, fun j ↦ h.2 j⟩

end Bounded

/-! ### Harris's inequality -/

/-- The truncation of `t` to `[-n, n]`. -/
private noncomputable def clamp (n : ℕ) (t : ℝ) : ℝ := max (-n) (min t n)

private theorem monotone_clamp (n : ℕ) : Monotone (clamp n) := fun _ _ h ↦
  max_le_max le_rfl (min_le_min h le_rfl)

private theorem continuous_clamp (n : ℕ) : Continuous (clamp n) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem norm_clamp_le (n : ℕ) (t : ℝ) : ‖clamp n t‖ ≤ n :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [n.cast_nonneg (α := ℝ)]) (min_le_right _ _)⟩

private theorem norm_clamp_le_norm (n : ℕ) (t : ℝ) : ‖clamp n t‖ ≤ ‖t‖ := by
  refine abs_le.mpr ⟨le_max_of_le_right (le_min (neg_abs_le t) ?_),
    max_le ?_ ((min_le_left _ _).trans (le_abs_self t))⟩ <;>
  linarith [n.cast_nonneg (α := ℝ), norm_nonneg t]

private theorem tendsto_clamp (t : ℝ) : Tendsto (fun n ↦ clamp n t) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|] with n hn
  rw [clamp, min_eq_left ((le_abs_self t).trans hn), max_eq_right (abs_le.mp hn).1]

section Pi

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, Preorder (α i)]

section Total

variable [∀ i, Std.Total (α := α i) (· ≤ ·)] (ν : ∀ i, Measure (α i))
  [∀ i, IsProbabilityMeasure (ν i)] {f g : (∀ i, α i) → ℝ}

private theorem boundedHarris_pi : BoundedHarris (Measure.pi ν) := by
  let e := (Fintype.equivFin ι).symm
  exact (boundedHarris_pi_fin _ fun j ↦ ν (e j)).of_measurePreserving
    (MeasurableEquiv.piCongrLeft α e).symm
    ((measurePreserving_piCongrLeft ν e).symm _) fun x y h i ↦ by
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa [MeasurableEquiv.coe_piCongrLeft] using h j

/-- The inequality for a bounded and an integrable function, by truncating the second. -/
private theorem integral_mul_integral_le_of_bounded (hf : Monotone f) (hg : Monotone g)
    (hfm : AEStronglyMeasurable f (Measure.pi ν)) (hgi : Integrable g (Measure.pi ν)) (m : ℕ)
    (hfC : ∀ x, ‖f x‖ ≤ m) :
    (∫ x, f x ∂Measure.pi ν) * ∫ x, g x ∂Measure.pi ν ≤ ∫ x, f x * g x ∂Measure.pi ν := by
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul
    (tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ (continuous_clamp n).comp_aestronglyMeasurable hgi.aestronglyMeasurable) hgi.norm
      (fun n ↦ ae_of_all _ fun x ↦ norm_clamp_le_norm n _) (ae_of_all _ fun x ↦ tendsto_clamp _)))
    (tendsto_integral_of_dominated_convergence (fun x ↦ m * ‖g x‖)
      (fun n ↦ hfm.mul ((continuous_clamp n).comp_aestronglyMeasurable hgi.aestronglyMeasurable))
      (hgi.norm.const_mul _) (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.mul (tendsto_clamp _))) fun n ↦ ?_
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hfC x) (norm_clamp_le_norm n _) (norm_nonneg _) m.cast_nonneg
  · exact boundedHarris_pi ν hf ((monotone_clamp n).comp hg) hfm
      ((continuous_clamp n).comp_aestronglyMeasurable hgi.aestronglyMeasurable) (max m n)
      (fun x ↦ (hfC x).trans (le_max_left _ _))
      fun x ↦ (norm_clamp_le n _).trans (le_max_right _ _)

/-- **Harris's inequality**: under a finite product of probability measures on totally preordered
spaces, two monotone functions have nonnegative covariance. One of them has to be integrable.

If the integral that defines the covariance diverges, the covariance is `0` by convention. -/
theorem covariance_nonneg_of_monotone (hf : Monotone f) (hg : Monotone g)
    (hfm : AEStronglyMeasurable f (Measure.pi ν)) (hgi : Integrable g (Measure.pi ν)) :
    0 ≤ cov[f, g; Measure.pi ν] := by
  set μ := Measure.pi ν
  rw [covariance]
  by_cases hint : Integrable (fun x ↦ (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ)) μ
  swap
  · rw [integral_undef hint]
  have hgc : Integrable (fun x ↦ g x - ∫ y, g y ∂μ) μ := hgi.sub (integrable_const _)
  have hgc0 : ∫ x, g x - ∫ y, g y ∂μ ∂μ = 0 := by
    rw [integral_sub hgi (integrable_const _)]
    simp
  have hfgc : Integrable (fun x ↦ f x * (g x - ∫ y, g y ∂μ)) μ :=
    (hint.add (hgc.const_mul (∫ y, f y ∂μ))).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.add_apply]
      ring)
  have heq : ∫ x, (f x - ∫ y, f y ∂μ) * (g x - ∫ y, g y ∂μ) ∂μ =
      ∫ x, f x * (g x - ∫ y, g y ∂μ) ∂μ := by
    simp only [sub_mul (f _)]
    rw [integral_sub hfgc (hgc.const_mul _), integral_const_mul, hgc0, mul_zero, sub_zero]
  rw [heq]
  -- Truncate `f`.
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    (F := fun n x ↦ clamp n (f x) * (g x - ∫ y, g y ∂μ)) _
    (fun n ↦ ((continuous_clamp n).comp_aestronglyMeasurable hfm).mul hgc.aestronglyMeasurable)
    hfgc.norm (fun n ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ (tendsto_clamp _).mul_const _)) fun n ↦ ?_
  · rw [norm_mul, norm_mul]
    gcongr
    exact norm_clamp_le_norm n _
  · have hfn := (continuous_clamp n).comp_aestronglyMeasurable hfm
    have h := integral_mul_integral_le_of_bounded ν ((monotone_clamp n).comp hf) hg hfn hgi n
      fun x ↦ norm_clamp_le n _
    simp only [mul_sub, Function.comp_apply] at h ⊢
    rw [integral_sub (hgi.bdd_mul hfn (ae_of_all _ fun x ↦ norm_clamp_le n _))
      ((Integrable.of_bound hfn n (ae_of_all _ fun x ↦ norm_clamp_le n _)).mul_const _),
      integral_mul_const]
    exact sub_nonneg.mpr h

/-- **Harris's inequality** as `(∫ f) (∫ g) ≤ ∫ f g`, for monotone functions under a finite product
of probability measures on totally preordered spaces. -/
theorem integral_mul_integral_le_integral_mul_of_monotone (hf : Monotone f) (hg : Monotone g)
    (hfi : Integrable f (Measure.pi ν)) (hgi : Integrable g (Measure.pi ν))
    (hfg : Integrable (fun x ↦ f x * g x) (Measure.pi ν)) :
    (∫ x, f x ∂Measure.pi ν) * ∫ x, g x ∂Measure.pi ν ≤ ∫ x, f x * g x ∂Measure.pi ν := by
  have h := covariance_nonneg_of_monotone ν hf hg hfi.aestronglyMeasurable hgi
  rw [TauCeti.covariance_eq_integral_mul_add hfi hgi hfg, probReal_univ] at h
  simp only [Pi.mul_apply] at h
  linarith

/-- Under a finite product of probability measures on totally preordered spaces, a monotone and an
antitone function have nonpositive covariance. -/
theorem covariance_nonpos_of_monotone_of_antitone (hf : Monotone f) (hg : Antitone g)
    (hfm : AEStronglyMeasurable f (Measure.pi ν)) (hgi : Integrable g (Measure.pi ν)) :
    cov[f, g; Measure.pi ν] ≤ 0 := by
  have h := covariance_nonneg_of_monotone ν (g := -g) hf hg.neg hfm hgi.neg
  rwa [covariance_neg_right, neg_nonneg] at h

end Total

end Pi

end ProbabilityTheory
