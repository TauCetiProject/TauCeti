/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.CharacteristicFunction
public import TauCeti.Combinatorics.Tiling.Lozenge.GoodTorusSizes
public import TauCeti.Combinatorics.Tiling.Lozenge.KernelAngles
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.LocalLimit
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Basic
public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Boltzmann
import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Correlation
import TauCeti.Combinatorics.Tiling.Lozenge.Torus.RiemannSum
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift
import TauCeti.Probability.Gibbs.Dimer.Lozenge.Torus.Limit
import TauCeti.Analysis.Normed.Module.AffineCombination
import Mathlib.Topology.Instances.Matrix

/-!
# The determinantal Gibbs measure of liquid weights

For liquid type weights `w = (w₁, w₂, w₃)` there is a unique probability measure `μ^w` on
configurations `TriEdge → Bool` (`TauCeti.lozengeLiquidMeasure`) under which pairwise distinct
lozenges `ℓ_i = (W(u_i), B(v_i))` with inner edges `e_i` all occur with probability

`(∏ i, w(ℓ_i)) * det [G_w(v_i − u_j)]`,

where `G_w` is the infinite inverse Kasteleyn kernel `TauCeti.lozengeKernel`. It is carried by plane
tilings, it is a translation-invariant lozenge Gibbs measure, and its slope is `(θ₁/π, θ₂/π)`, with
`θ_k` the angle opposite the side `w_k` in the triangle with sides `w₁, w₂, w₃`.

The measure is a torus limit. Let `n₁ → ∞` in the good torus sizes of the zero angle `θ₀` of the
characteristic function, with `n₁ / n₂` bounded. The torus Boltzmann measures `μ^w_{n₁,n₂}` are
translation invariant, so given lozenges may be moved to a fixed place inside the fundamental
domain, away from its seams, where all twist signs are `1`. The probability that they all occur is
then a combination of the four products `(∏ i, w(ℓ_i)) * det [K_{ab}⁻¹(B(v_i), W(u_j))]`. Its
coefficients are bounded and sum to `1`, and each product converges to the same limit, by the
convergence `K_{ab}⁻¹ → G_w` (`TauCeti.IsLiquidWeights.tendsto_inv_twistedKasteleyn`). By weak
compactness the measures have a local limit, its probabilities are these limits, and they determine
it.

The determinant is a complex number because `G_w` is defined by a complex integral; its entries are
real (`TauCeti.lozengeKernel_im`), and the correlation formula is also given with a real
determinant.

## Main definitions

* `TauCeti.lozengeLiquidMeasure w hw`: the determinantal probability measure `μ^w` of the liquid
  weights `w`.

## Main statements

* `TauCeti.IsLiquidWeights.tendsto_torusBoltzmannMeasure_real_setOf_forall_eq`: the limit of the
  torus correlations.
* `TauCeti.lozengeLiquidMeasure_real_setOf_forall_eq`,
  `TauCeti.lozengeLiquidMeasure_real_setOf_forall_eq_re`: the correlations of `μ^w`.
* `TauCeti.eq_lozengeLiquidMeasure`,
  `TauCeti.IsLiquidWeights.existsUnique_probabilityMeasure`: these correlations determine `μ^w`.
* `TauCeti.lozengeLiquidMeasure_const_mul`: `μ^w` does not change when `w` is multiplied by a
  positive constant.
* `TauCeti.localConvergence_lozengeLiquidMeasure`, `TauCeti.tendsto_lozengeLiquidMeasure`: `μ^w` is
  the local limit, equivalently the weak limit, of the torus Boltzmann measures `μ^w_{n₁,n₂}` as
  `n₁ → ∞` in the good torus sizes of the zero angle with `n₁ / n₂` bounded.
* `TauCeti.lozengeLiquidMeasure_mem_lozengeGibbsInvariant`: `μ^w` is a translation-invariant
  lozenge Gibbs measure.
* `TauCeti.lozengeEdgeDensity_lozengeLiquidMeasure_zero`,
  `TauCeti.lozengeEdgeDensity_lozengeLiquidMeasure_one`,
  `TauCeti.lozengeEdgeDensity_lozengeLiquidMeasure_two`: the densities of the three types of
  lozenges under `μ^w`.
* `TauCeti.lozengeSlope_lozengeLiquidMeasure`: the slope of `μ^w`.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Theorem 4.11 and Corollary 13.14.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Theorem 4.3.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 6.1.
* R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997), Section 4.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace TauCeti

variable {w : Fin 3 → ℝ}

/-! ### The limit of the torus correlations -/

/-- **The limit of the torus correlations.** For liquid weights `w`, let `n₁ → ∞` in the good torus
sizes of the zero angle of the characteristic function, with `n₁ / n₂` bounded. For pairwise
distinct edges `e i`, with white faces `W(u_i)` and black faces `B(v_i)`, the probability under the
torus Boltzmann measure `μ^w_{n₁,n₂}` that every `e i` occurs converges to
`(∏ i, w(e i)) * det [G_w(v_i − u_j)]`. -/
theorem IsLiquidWeights.tendsto_torusBoltzmannMeasure_real_setOf_forall_eq
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) {α : Type*} {l : Filter α} {n₁ n₂ : α → ℕ}
    [∀ k, NeZero (n₁ k)] [∀ k, NeZero (n₂ k)] (hn₁ : Tendsto n₁ l atTop)
    (hgood : ∀ᶠ k in l, n₁ k ∈ goodTorusSizes (lozengeZeroAngleFst (w 0) (w 1) (w 2))) {R : ℝ}
    (hR : ∀ᶠ k in l, (n₁ k : ℝ) ≤ R * n₂ k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → TriEdge} (he : Function.Injective e) :
    Tendsto (fun k => (((torusBoltzmannMeasure (n₁ k) (n₂ k) fun e => w e.k).real
        {ω | ∀ i, ω (e i) = true} : ℝ) : ℂ)) l
      (𝓝 ((∏ i, (w (e i).k : ℂ)) * (Matrix.of fun i j =>
        lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).det)) := by
  have hn₂ : Tendsto n₂ l atTop := by
    refine tendsto_natCast_atTop_iff.1 (Tendsto.atTop_of_const_mul₀ (by positivity : 0 < |R| + 1)
      (tendsto_atTop_mono' l ?_ (tendsto_natCast_atTop_iff (R := ℝ).2 hn₁)))
    filter_upwards [hR] with k hk
    exact hk.trans (mul_le_mul_of_nonneg_right ((le_abs_self R).trans (by linarith))
      (by positivity))
  obtain ⟨c, hdom⟩ := exists_vadd_eventually_mem_torusDomain hn₁ hn₂ e
  have hper (k : α) (m₁ m₂ : ℤ) (e : TriEdge) :
      w (((m₁ * n₁ k, m₂ * n₂ k) : ℤ × ℤ) +ᵥ e).k = w e.k := by
    rw [TriEdge.vadd_k]
  -- The coefficient of `K_{ab}⁻¹` and its minor at the translated edges, for `p = (a, b)`.
  let C : Fin 2 × Fin 2 → α → ℝ := fun p k => torusDetSign (n₁ k) (n₂ k) p.1 p.2 *
    (twistedKasteleyn (n₁ k) (n₂ k) (fun e => w e.k) p.1 p.2).det /
      (2 * torusPartitionFunction (n₁ k) (n₂ k) fun e => w e.k)
  let A : Fin 2 × Fin 2 → α → Matrix ι ι ℝ := fun p k =>
    (twistedKasteleyn (n₁ k) (n₂ k) (fun e => w e.k) p.1 p.2)⁻¹.submatrix
      (fun i => torusIndex (n₁ k) (n₂ k) (c +ᵥ e i).blackFace.v)
      (fun i => torusIndex (n₁ k) (n₂ k) (c +ᵥ e i).whiteFace.v)
  -- Every minor converges to the determinant of `G_w`, so their combination does.
  have hlim : Tendsto (fun k => ∑ p, C p k • ((∏ i, (w (e i).k : ℂ)) * ((A p k).det : ℂ))) l
      (𝓝 ((∏ i, (w (e i).k : ℂ)) * (Matrix.of fun i j =>
        lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).det)) := by
    refine tendsto_sum_smul_of_sum_eq_one (fun p _ => isBoundedUnder_of ⟨1 / 2, fun k => ?_⟩)
      (.of_forall fun k => ?_) fun p _ => Tendsto.const_mul _ ?_
    · exact abs_torusDetSign_mul_det_div_le (hper k) (fun e => (hw.pos e.k).le) p.1 p.2
    · rw [Fintype.sum_prod_type]
      exact sum_torusDetSign_mul_det_div_eq_one (hper k)
        (torusPartitionFunction_pos (NeZero.pos _) (NeZero.pos _) fun e => hw.pos e.k).ne'
    · simp only [← Complex.ofRealHom_eq_coe, Complex.ofRealHom.map_det]
      refine (continuous_id.matrix_det.tendsto _).comp
        (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
      refine hw.tendsto_inv_twistedKasteleyn hn₁ hgood hR p.1 p.2 _ ?_
      filter_upwards [hdom] with k hk
      rw [torusPoint_torusIndex_of_mem (hk i).2.1, torusPoint_torusIndex_of_mem (hk j).1,
        TriEdge.blackFace_vadd, TriEdge.whiteFace_vadd, TriFace.vadd_v, TriFace.vadd_v,
        add_sub_add_left_eq_sub]
  refine hlim.congr' ?_
  filter_upwards [hdom, hgood] with k hk hgk
  -- Translate the lozenges into the fundamental domain.
  rw [measureReal_def, ← Measure.measure_setOf_forall_vadd_eq _ c, ← measureReal_def,
    torusBoltzmannMeasure_real_setOf_forall_eq_sum_det_inv_of_mem_torusDomain (hper k)
    (fun e => (hw.pos e.k).le) (fun a b => det_twistedKasteleyn_ne_zero_of_mem_goodTorusSizes
      hw.pos_snd.ne' hw.pos_thd.ne' hgk a b) (e := fun i => c +ᵥ e i)
    ((AddAction.injective c).comp he)
    (fun i => (hk i).1) (fun i _ => (hk i).2.2.1) (fun i _ => (hk i).2.2.2), Fintype.sum_prod_type]
  simp [C, A]

/-! ### The determinantal measure -/

/-- **Existence of the determinantal measure**, as a local limit of torus Boltzmann measures. -/
private theorem IsLiquidWeights.exists_probabilityMeasure
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    ∃ μ : ProbabilityMeasure (TriEdge → Bool), ∀ (n : ℕ) (e : Fin n → TriEdge),
      Function.Injective e →
        (((μ : Measure (TriEdge → Bool)).real {ω | ∀ i, ω (e i) = true} : ℝ) : ℂ) =
          (∏ i, (w (e i).k : ℂ)) * (Matrix.of fun i j =>
            lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).det := by
  obtain ⟨n, hn₀, hn, hgood⟩ := exists_tendsto_goodTorusSizes hw.lozengeZeroAngleFst_ne_pi_mul
  have (k : ℕ) : NeZero (n k) := ⟨hn₀ k⟩
  obtain ⟨U, ν, hU, hν⟩ := exists_localConvergence (l := atTop)
    (fun k => ⟨torusBoltzmannMeasure (n k) (n k) fun e => w e.k,
      isProbabilityMeasure_torusBoltzmannMeasure (fun e => (hw.pos e.k).le)
        (torusPartitionFunction_pos (NeZero.pos _) (NeZero.pos _) fun e => hw.pos e.k)⟩)
    fun _ => 0
  refine ⟨ν, fun m e he => tendsto_nhds_unique
    ((Complex.continuous_ofReal.tendsto _).comp (hν.tendsto_real_setOf_forall_eq_true e)) ?_⟩
  simpa only [zero_vadd, Function.comp_def, ProbabilityMeasure.coe_mk] using
    hw.tendsto_torusBoltzmannMeasure_real_setOf_forall_eq (hn.mono_left hU)
      (hgood.filter_mono hU) (R := 1) (.of_forall fun k => (one_mul _).ge) he

/-- **The determinantal measure `μ^w` of liquid weights** `w`: the probability measure on
configurations under which pairwise distinct edges `e i`, with white faces `W(u_i)` and black faces
`B(v_i)`, all occur with probability `(∏ i, w(e i)) * det [G_w(v_i − u_j)]`
(`TauCeti.lozengeLiquidMeasure_real_setOf_forall_eq`). It is the only such measure
(`TauCeti.eq_lozengeLiquidMeasure`), and the limit of the torus Boltzmann measures `μ^w_{n₁,n₂}` as
`n₁ → ∞` in the good torus sizes of the zero angle with `n₁ / n₂` bounded
(`TauCeti.localConvergence_lozengeLiquidMeasure`). -/
def lozengeLiquidMeasure (w : Fin 3 → ℝ) (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    ProbabilityMeasure (TriEdge → Bool) :=
  hw.exists_probabilityMeasure.choose

/-- **The correlations of `μ^w`.** Pairwise distinct edges `e i`, with white faces `W(u_i)` and
black faces `B(v_i)`, all occur with probability `(∏ i, w(e i)) * det [G_w(v_i − u_j)]`. -/
theorem lozengeLiquidMeasure_real_setOf_forall_eq (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → TriEdge} (he : Function.Injective e) :
    (((lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real
        {ω | ∀ i, ω (e i) = true} : ℝ) : ℂ) =
      (∏ i, (w (e i).k : ℂ)) * (Matrix.of fun i j =>
        lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).det := by
  let f := (Fintype.equivFin ι).symm
  have h := hw.exists_probabilityMeasure.choose_spec _ (e ∘ f) (he.comp f.injective)
  simp only [Function.comp_apply, f.forall_congr_left, Equiv.apply_symm_apply] at h
  rw [f.prod_comp fun i => (w (e i).k : ℂ)] at h
  rw [lozengeLiquidMeasure, h, ← Matrix.det_submatrix_equiv_self f (Matrix.of fun i j =>
    lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v))]
  refine congrArg (_ * Matrix.det ·) (Matrix.ext fun i j => ?_)
  simp only [Matrix.submatrix_apply, Matrix.of_apply]

/-- **The correlations of `μ^w` as real numbers.** The probability that the pairwise distinct edges
`e i` all occur is `(∏ i, w(e i)) * det [G_w(v_i − u_j)]`, a real determinant because `G_w` is
real. -/
theorem lozengeLiquidMeasure_real_setOf_forall_eq_re (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → TriEdge} (he : Function.Injective e) :
    (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real {ω | ∀ i, ω (e i) = true} =
      (∏ i, w (e i).k) * (Matrix.of fun i j =>
        (lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).re).det := by
  have h := lozengeLiquidMeasure_real_setOf_forall_eq hw he
  have hdet : (((Matrix.of fun i j => (lozengeKernel (w 0) (w 1) (w 2)
      ((e i).blackFace.v - (e j).whiteFace.v)).re).det : ℝ) : ℂ) = (Matrix.of fun i j =>
        lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).det := by
    rw [← Complex.ofRealHom_eq_coe, Complex.ofRealHom.map_det]
    congr 1
    ext i j
    simp
  rw [← hdet] at h
  exact_mod_cast h

/-- **The correlations determine `μ^w`**: a measure under which any pairwise distinct edges `e i`
all occur with probability `(∏ i, w(e i)) * det [G_w(v_i − u_j)]` is `μ^w`. The empty family of
edges makes it a probability measure. -/
theorem eq_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    {μ : Measure (TriEdge → Bool)}
    (h : ∀ (n : ℕ) (e : Fin n → TriEdge), Function.Injective e →
      ((μ.real {ω | ∀ i, ω (e i) = true} : ℝ) : ℂ) = (∏ i, (w (e i).k : ℂ)) * (Matrix.of fun i j =>
        lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).det) :
    μ = lozengeLiquidMeasure w hw := by
  have hμ : IsFiniteMeasure μ := by
    have h₀ := h 0 Fin.elim0 fun i => i.elim0
    simp only [IsEmpty.forall_iff, ofPred_true, Finset.univ_eq_empty, Finset.prod_empty,
      Matrix.det_isEmpty, mul_one, Complex.ofReal_eq_one] at h₀
    refine ⟨lt_top_iff_ne_top.2 fun htop => ?_⟩
    rw [measureReal_def, htop] at h₀
    simp at h₀
  refine measure_ext_of_cylinder_true fun F => ?_
  -- Enumerate the edges of `F`.
  let f := F.equivFin.symm
  have hset : SymbolicDynamics.FullShift.cylinder F (fun _ : TriEdge => true) =
      {ω | ∀ i, ω (f i : TriEdge) = true} := by
    ext ω
    simp only [SymbolicDynamics.FullShift.mem_cylinder, mem_ofPred_eq]
    exact ⟨fun hω i => hω _ (f i).property, fun hω e he => by simpa using hω (f.symm ⟨e, he⟩)⟩
  have hf : Function.Injective fun i => (f i : TriEdge) := Subtype.val_injective.comp f.injective
  rw [hset, ← measureReal_eq_measureReal_iff]
  exact_mod_cast (h _ _ hf).trans (lozengeLiquidMeasure_real_setOf_forall_eq hw hf).symm

/-- **The determinantal measure of liquid weights exists and is unique**: there is exactly one
probability measure on configurations under which any pairwise distinct edges `e i`, with white
faces `W(u_i)` and black faces `B(v_i)`, all occur with probability
`(∏ i, w(e i)) * det [G_w(v_i − u_j)]`. -/
theorem IsLiquidWeights.existsUnique_probabilityMeasure
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    ∃! μ : ProbabilityMeasure (TriEdge → Bool), ∀ (n : ℕ) (e : Fin n → TriEdge),
      Function.Injective e →
        (((μ : Measure (TriEdge → Bool)).real {ω | ∀ i, ω (e i) = true} : ℝ) : ℂ) =
          (∏ i, (w (e i).k : ℂ)) * (Matrix.of fun i j =>
            lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)).det :=
  ⟨lozengeLiquidMeasure w hw, fun _ _ he => lozengeLiquidMeasure_real_setOf_forall_eq hw he,
    fun _ hμ => ProbabilityMeasure.toMeasure_injective (eq_lozengeLiquidMeasure hw hμ)⟩

/-- **`μ^w` depends only on the ratios of the weights**: multiplying `w` by a positive constant does
not change it, because each edge contributes the constant once to `∏ w(e i)` and its inverse once
to the determinant. -/
theorem lozengeLiquidMeasure_const_mul (hw : IsLiquidWeights (w 0) (w 1) (w 2)) {c : ℝ}
    (hc : 0 < c) :
    lozengeLiquidMeasure (fun k => c * w k) (hw.const_mul hc) = lozengeLiquidMeasure w hw := by
  refine ProbabilityMeasure.toMeasure_injective (eq_lozengeLiquidMeasure hw fun n e he => ?_)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hsmul : (Matrix.of fun i j => (c : ℂ)⁻¹ *
      lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v)) =
      (c : ℂ)⁻¹ • Matrix.of fun i j =>
        lozengeKernel (w 0) (w 1) (w 2) ((e i).blackFace.v - (e j).whiteFace.v) :=
    Matrix.ext fun i j => by simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [lozengeLiquidMeasure_real_setOf_forall_eq (hw.const_mul hc) he]
  simp only [lozengeKernel_const_mul, Complex.ofReal_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsmul, Matrix.det_smul, Fintype.card_fin, mul_mul_mul_comm, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero n hc'), one_mul]

/-! ### The torus limit -/

/-- **`μ^w` is the weak limit of the torus Boltzmann measures.** For liquid weights `w`, let
`n₁ → ∞` in the good torus sizes of the zero angle of the characteristic function, with `n₁ / n₂`
bounded, and let `μ_k` be probability measures equal to the Boltzmann measures `μ^w_{n₁ k, n₂ k}`
eventually. Then the `μ_k` converge weakly to `μ^w`. -/
theorem tendsto_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2)) {α : Type*}
    {l : Filter α} {n₁ n₂ : α → ℕ} [∀ k, NeZero (n₁ k)] [∀ k, NeZero (n₂ k)]
    (hn₁ : Tendsto n₁ l atTop)
    (hgood : ∀ᶠ k in l, n₁ k ∈ goodTorusSizes (lozengeZeroAngleFst (w 0) (w 1) (w 2))) {R : ℝ}
    (hR : ∀ᶠ k in l, (n₁ k : ℝ) ≤ R * n₂ k) {μ : α → ProbabilityMeasure (TriEdge → Bool)}
    (hμ : ∀ᶠ k in l, (μ k : Measure (TriEdge → Bool)) =
      torusBoltzmannMeasure (n₁ k) (n₂ k) fun e => w e.k) :
    Tendsto μ l (𝓝 (lozengeLiquidMeasure w hw)) := by
  classical
  refine localConvergence_zero_iff_tendsto.1
    (localConvergence_iff_forall_tendsto_true.2 fun F => ?_)
  simp only [zero_vadd]
  have hset : {ω : TriEdge → Bool | ∀ e ∈ F, ω e = true} =
      {ω | ∀ i : F, ω (i : TriEdge) = true} := by
    ext ω
    simp
  have h := hw.tendsto_torusBoltzmannMeasure_real_setOf_forall_eq hn₁ hgood hR
    (e := fun i : F => (i : TriEdge)) Subtype.val_injective
  rw [← lozengeLiquidMeasure_real_setOf_forall_eq hw Subtype.val_injective] at h
  have h' := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at h'
  rw [hset]
  refine (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).1
    (h'.congr' ?_)
  filter_upwards [hμ] with k hk
  rw [hk, measureReal_def]

/-- **`μ^w` is the local limit of the torus Boltzmann measures** `μ^w_{n₁,n₂}` around the origin,
for `n₁ → ∞` in the good torus sizes of the zero angle of the characteristic function with `n₁ / n₂`
bounded: the probabilities of all cylinders converge. -/
theorem localConvergence_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    {α : Type*} {l : Filter α} {n₁ n₂ : α → ℕ} [∀ k, NeZero (n₁ k)] [∀ k, NeZero (n₂ k)]
    (hn₁ : Tendsto n₁ l atTop)
    (hgood : ∀ᶠ k in l, n₁ k ∈ goodTorusSizes (lozengeZeroAngleFst (w 0) (w 1) (w 2))) {R : ℝ}
    (hR : ∀ᶠ k in l, (n₁ k : ℝ) ≤ R * n₂ k) :
    LocalConvergence l (fun k => torusBoltzmannMeasure (n₁ k) (n₂ k) fun e => w e.k) (fun _ => 0)
      (lozengeLiquidMeasure w hw) :=
  localConvergence_zero_iff_tendsto.2 (tendsto_lozengeLiquidMeasure hw hn₁ hgood hR
    (μ := fun k => ⟨torusBoltzmannMeasure (n₁ k) (n₂ k) fun e => w e.k,
      isProbabilityMeasure_torusBoltzmannMeasure (fun e => (hw.pos e.k).le)
        (torusPartitionFunction_pos (NeZero.pos _) (NeZero.pos _) fun e => hw.pos e.k)⟩)
    (.of_forall fun _ => rfl))

/-- **`μ^w` is a translation-invariant lozenge Gibbs measure.** -/
theorem lozengeLiquidMeasure_mem_lozengeGibbsInvariant
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant := by
  obtain ⟨n, hn₀, hn, hgood⟩ := exists_tendsto_goodTorusSizes hw.lozengeZeroAngleFst_ne_pi_mul
  have (k : ℕ) : NeZero (n k) := ⟨hn₀ k⟩
  exact mem_lozengeGibbsInvariant_of_localConvergence_torusBoltzmannMeasure hn hn
    hw.pos
    (localConvergence_lozengeLiquidMeasure hw hn hgood (R := 1)
      (.of_forall fun k => (one_mul _).ge))

/-- `μ^w` is invariant under the translations of the lattice. -/
instance instVAddInvariantMeasureLozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool)
      (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)) :=
  (mem_lozengeGibbsInvariant_iff.1 (lozengeLiquidMeasure_mem_lozengeGibbsInvariant hw)).2

/-! ### Densities and slope -/

/-- The probability of a single edge `e` with faces `W(u)` and `B(v)` under `μ^w` is
`w(e) G_w(v − u)`. -/
theorem lozengeLiquidMeasure_real_setOf_apply_eq (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    (e : TriEdge) :
    (((lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real {ω | ω e = true} : ℝ) : ℂ) =
      w e.k * lozengeKernel (w 0) (w 1) (w 2) (e.blackFace.v - e.whiteFace.v) := by
  simpa using lozengeLiquidMeasure_real_setOf_forall_eq hw
    (Function.injective_of_subsingleton fun _ : Unit => e)

/-- **The density of the lozenges of type `1` (direction `0`) under `μ^w`** is `θ/π`, with `θ` the
angle opposite the side `w 0` in the triangle with sides `w 0, w 1, w 2`. -/
theorem lozengeEdgeDensity_lozengeLiquidMeasure_zero (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    lozengeEdgeDensity (lozengeLiquidMeasure w hw) 0 =
      lozengeTriangleAngle (w 0) (w 1) (w 2) / Real.pi := by
  have h := lozengeLiquidMeasure_real_setOf_apply_eq hw ⟨0, 0⟩
  simp only [TriEdge.blackFace_mk, TriEdge.whiteFace_mk, ↓reduceIte, zero_ne_one, sub_zero,
    zero_sub, Prod.neg_mk, neg_zero] at h
  rw [mul_lozengeKernel_zero_neg_one hw.pos_fst hw.pos_snd hw.pos_thd
    hw.integrableOn_inv_lozengeCharFun] at h
  rw [lozengeEdgeDensity_def]
  exact_mod_cast h

/-- **The density of the lozenges of type `2` (direction `1`) under `μ^w`** is `θ/π`, with `θ` the
angle opposite the side `w 1` in the triangle with sides `w 0, w 1, w 2`. -/
theorem lozengeEdgeDensity_lozengeLiquidMeasure_one (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    lozengeEdgeDensity (lozengeLiquidMeasure w hw) 1 =
      lozengeTriangleAngle (w 1) (w 0) (w 2) / Real.pi := by
  have h := lozengeLiquidMeasure_real_setOf_apply_eq hw ⟨0, 1⟩
  simp only [TriEdge.blackFace_mk, TriEdge.whiteFace_mk, ↓reduceIte, one_ne_zero, zero_sub,
    sub_neg_eq_add, zero_add] at h
  rw [mul_lozengeKernel_one_zero hw.pos_fst hw.pos_snd hw.pos_thd
    hw.integrableOn_inv_lozengeCharFun] at h
  rw [lozengeEdgeDensity_def]
  exact_mod_cast h

/-- **The density of the lozenges of type `3` (direction `2`) under `μ^w`** is `θ/π`, with `θ` the
angle opposite the side `w 2` in the triangle with sides `w 0, w 1, w 2`. -/
theorem lozengeEdgeDensity_lozengeLiquidMeasure_two (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    lozengeEdgeDensity (lozengeLiquidMeasure w hw) 2 =
      lozengeTriangleAngle (w 2) (w 0) (w 1) / Real.pi := by
  have h := lozengeLiquidMeasure_real_setOf_apply_eq hw ⟨0, 2⟩
  simp only [TriEdge.blackFace_mk, TriEdge.whiteFace_mk, Fin.reduceEq, ↓reduceIte, sub_self] at h
  rw [mul_lozengeKernel_zero hw.pos_fst hw.pos_snd hw.pos_thd
    hw.integrableOn_inv_lozengeCharFun] at h
  rw [lozengeEdgeDensity_def]
  exact_mod_cast h

/-- **The slope of `μ^w` is `(θ₁/π, θ₂/π)`**, with `θ_k` the angle opposite the side `w_k` in the
triangle with sides `w₁, w₂, w₃`. -/
theorem lozengeSlope_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    lozengeSlope (lozengeLiquidMeasure w hw) =
      (lozengeTriangleAngle (w 0) (w 1) (w 2) / Real.pi,
        lozengeTriangleAngle (w 1) (w 0) (w 2) / Real.pi) :=
  Prod.ext (by simp [lozengeEdgeDensity_lozengeLiquidMeasure_zero])
    (by simp [lozengeEdgeDensity_lozengeLiquidMeasure_one])

end TauCeti
