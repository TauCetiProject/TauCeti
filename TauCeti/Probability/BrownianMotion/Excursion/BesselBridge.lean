/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Radial
public import TauCeti.Probability.BrownianMotion.Excursion
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Composition.WithDensity
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The normalized Brownian excursion is a three-dimensional Bessel bridge

The Euclidean norm of a vector of three independent Brownian bridges is a normalized Brownian
excursion, in the sense of `TauCeti.IsNormalizedExcursion`. In particular a normalized excursion
exists.

The proof compares the marginals at times `0 < t₀ < ⋯ < t_p < 1`, by induction on `p`. The norm is
a Markov process with the transition kernels `TauCeti.Probability.besselBridgeKernel 3`. From time
`s` to time `u`, for `s < u < 1` and `x > 0`, this kernel has the density
`p*_{u-s}(x, y) q_{1-u}(y) / q_{1-s}(x)`: it is Brownian motion killed at `0` and conditioned, by
the hitting density `q`, to hit `0` at time `1`.
In the product of the one-time marginal and of these densities the exit densities `q` telescope,
and what remains is the Itô–McKean density `TauCeti.excursionDensity`.

## Main results

* `TauCeti.map_coe_besselBridgeKernel_three_eq_withDensity`: the density of the transition kernels
  of the three-dimensional Bessel bridge.
* `ProbabilityTheory.iIndepFun.isNormalizedExcursion_norm_brownianBridge`: the norm of three
  independent Brownian bridges is a normalized excursion.
* `TauCeti.exists_isNormalizedExcursion`: a normalized excursion exists.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter XII, Theorem 4.2.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.ContinuumTrees.StandardBrownianExcursion`: an earlier Lean formalization, which defines the
  excursion as the norm of three independent Brownian bridges and computes the same marginals
  (`Identification.map_eval_law_eq_withDensity`) from the density of the three bridges.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, Proposition 2.9 and (1), p. 11,
  for the densities.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability unitInterval
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The transition density of the three-dimensional Bessel bridge -/

/-- **The transition densities of the three-dimensional Bessel bridge.** For `s < u < 1` and
`r > 0`, the kernel `besselBridgeKernel 3 s u` started at `r` has the density
`p*_{u-s}(r, y) q_{1-u}(y) / q_{1-s}(r)` on `(0, ∞)`. -/
theorem map_coe_besselBridgeKernel_three_eq_withDensity {s u : I} (hsu : s < u) (hu : u < 1)
    {r : ℝ≥0} (hr : r ≠ 0) :
    (besselBridgeKernel 3 s u r).map (↑) = (volume.restrict (Ioi (0 : ℝ))).withDensity fun y ↦
      ENNReal.ofReal
        (killedHeatKernel (u - s) r y * hittingDensity (1 - u) y / hittingDensity (1 - s) r) := by
  have hs' : 0 < 1 - (s : ℝ) := sub_pos.2 (coe_lt_one.2 (hsu.trans hu))
  have hu' : 0 < 1 - (u : ℝ) := sub_pos.2 (coe_lt_one.2 hu)
  have hsu' : 0 < (u : ℝ) - s := sub_pos.2 hsu
  have hr' : 0 < (r : ℝ) := by positivity
  have hv : (((toNNReal u - toNNReal s) * toNNReal (σ u) / toNNReal (σ s) : ℝ≥0) : ℝ) =
      (u - s) * (1 - u) / (1 - s) := by
    simp [NNReal.coe_sub (toNNReal_le_toNNReal.2 hsu.le)]
  have hc : ((toNNReal (σ u) / toNNReal (σ s) * r : ℝ≥0) : ℝ) = (1 - u) / (1 - s) * r := by simp
  rw [besselBridgeKernel_apply, map_coe_besselTransitionKernel_three_eq_withDensity
    (by rw [← NNReal.coe_ne_zero, hv]; positivity) (by rw [← NNReal.coe_ne_zero, hc]; positivity)]
  congr 1 with y
  have h := killedHeatKernel_mul_hittingDensity (u - s) (1 - u) r y
  rw [sub_add_sub_cancel'] at h
  rw [h, mul_div_cancel_left₀ _ (hittingDensity_pos hs' hr').ne', killedHeatKernel_def, hc, ← hv,
    Real.toNNReal_coe]

/-! ### The marginals of the Bessel bridge -/

variable {p : ℕ}

/-- The transition kernel of the three-dimensional Bessel bridge from time `t_p` to time `u`, read
on real tuples: it depends on the last entry only. -/
private noncomputable def lastKernel (t : Fin (p + 1) → I) (u : I) :
    Kernel (Fin (p + 1) → ℝ) ℝ :=
  ((besselBridgeKernel 3 (t (Fin.last p)) u).map (↑)).comap (fun x ↦ (x (Fin.last p)).toNNReal)
    (by fun_prop)

private theorem lastKernel_apply (t : Fin (p + 1) → I) (u : I) (x : Fin (p + 1) → ℝ) :
    lastKernel t u x =
      (besselBridgeKernel 3 (t (Fin.last p)) u (x (Fin.last p)).toNNReal).map (↑) := by
  rw [lastKernel, Kernel.comap_apply, Kernel.map_apply _ measurable_coe_nnreal_real]

private instance (t : Fin (p + 1) → I) (u : I) : IsMarkovKernel (lastKernel t u) := by
  have := Kernel.IsMarkovKernel.map (besselBridgeKernel 3 (t (Fin.last p)) u)
    measurable_coe_nnreal_real
  unfold lastKernel
  infer_instance

/-- The excursion densities at the times `t` factor into the density at all times but the last and
the transition density of the three-dimensional Bessel bridge to the last time. -/
private theorem excursionDensity_eq_init_mul {t x : Fin (p + 2) → ℝ}
    (h : hittingDensity (1 - t (Fin.last p).castSucc) (x (Fin.last p).castSucc) ≠ 0) :
    excursionDensity t x = excursionDensity (Fin.init t) (Fin.init x) *
      (killedHeatKernel (t (Fin.last (p + 1)) - t (Fin.last p).castSucc)
          (x (Fin.last p).castSucc) (x (Fin.last (p + 1))) *
        hittingDensity (1 - t (Fin.last (p + 1))) (x (Fin.last (p + 1))) /
          hittingDensity (1 - t (Fin.last p).castSucc) (x (Fin.last p).castSucc)) := by
  simp only [excursionDensity_def, Fin.prod_univ_castSucc, Fin.succ_last, Fin.succ_castSucc,
    Fin.init, ← Fin.castSucc_zero]
  field_simp

/-- The measures with the excursion densities are the laws of a Markov chain: the measure at the
times `t`, split at the last time, is the composition-product of the measure at the other times and
of the transition kernel of the three-dimensional Bessel bridge. The last entry comes first in
`MeasurableEquiv.piFinSuccAbove`, whence the swap. -/
private theorem map_withDensity_excursionDensity {t : Fin (p + 2) → I} (ht : StrictMono t)
    (h1 : t (Fin.last (p + 1)) < 1) :
    ((volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (excursionDensity (fun i ↦ (t i : ℝ)) x)).map
          (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (p + 1))) =
      ((volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (excursionDensity (fun i ↦ (Fin.init t i : ℝ)) x)) ⊗ₘ
          lastKernel (Fin.init t) (t (Fin.last (p + 1)))).map Prod.swap := by
  set s := t (Fin.last p).castSucc
  set u := t (Fin.last (p + 1))
  have hsu : s < u := ht (Fin.castSucc_lt_last _)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hν (n : ℕ) : volume.restrict (univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) = .pi fun _ ↦ ν := by
    rw [volume_pi, Measure.restrict_pi_pi]
  let g : (Fin (p + 1) → ℝ) → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal
    (killedHeatKernel (u - s) (x (Fin.last p)) y * hittingDensity (1 - u) y /
      hittingDensity (1 - s) (x (Fin.last p)))
  have hg : Measurable (Function.uncurry g) := by fun_prop
  have hκ : ∀ᵐ x ∂(Measure.pi fun _ : Fin (p + 1) ↦ ν),
      lastKernel (Fin.init t) u x = ν.withDensity (g x) := by
    rw [← hν]
    filter_upwards [ae_restrict_mem (.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
    have hx0 : 0 < x (Fin.last p) := hx _ (mem_univ _)
    have h := map_coe_besselBridgeKernel_three_eq_withDensity hsu h1 (Real.toNNReal_pos.2 hx0).ne'
    rw [Real.coe_toNNReal _ hx0.le] at h
    rw [lastKernel_apply]
    simpa only [Fin.init_def] using h
  -- The density of the right-hand side, on the pairs of the last entry and of the other entries.
  let G : ℝ × (Fin (p + 1) → ℝ) → ℝ≥0∞ := fun z ↦
    g z.2 z.1 * ENNReal.ofReal (excursionDensity (fun i ↦ (Fin.init t i : ℝ)) z.2)
  have hG : Measurable G := (hg.comp measurable_swap).mul (by fun_prop)
  have hswap : (((Measure.pi fun _ ↦ ν).withDensity
      (fun x ↦ ENNReal.ofReal (excursionDensity (fun i ↦ (Fin.init t i : ℝ)) x))) ⊗ₘ
        lastKernel (Fin.init t) u).map Prod.swap = (ν.prod (.pi fun _ ↦ ν)).withDensity G := by
    rw [Measure.withDensity_compProd (by fun_prop),
      Measure.compProd_eq_withDensity_prod hg.aemeasurable hκ, ← withDensity_mul _ hg (by fun_prop)]
    exact (Measure.measurePreserving_swap.withDensity_comp hG.aemeasurable).map_eq
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (p + 2) ↦ ν) (Fin.last (p + 1))
  rw [hν, hν, hswap, ← (he.withDensity_comp hG.aemeasurable).map_eq]
  refine congrArg (Measure.map _) (withDensity_congr_ae ?_)
  rw [← hν]
  filter_upwards [ae_restrict_mem (.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
  have hx0 (i : Fin (p + 2)) : 0 < x i := hx i (mem_univ _)
  have hq : 0 < hittingDensity (1 - s) (x (Fin.last p).castSucc) :=
    hittingDensity_pos (sub_pos.2 (coe_lt_one.2 (hsu.trans h1))) (hx0 _)
  have hg0 : 0 ≤ killedHeatKernel (u - s) (x (Fin.last p).castSucc) (x (Fin.last (p + 1))) *
      hittingDensity (1 - u) (x (Fin.last (p + 1))) /
        hittingDensity (1 - s) (x (Fin.last p).castSucc) :=
    div_nonneg (mul_nonneg (killedHeatKernel_pos (sub_pos.2 hsu) (hx0 _) (hx0 _)).le
      (hittingDensity_pos (sub_pos.2 (coe_lt_one.2 h1)) (hx0 _)).le) hq.le
  rw [excursionDensity_eq_init_mul hq.ne', mul_comm, ENNReal.ofReal_mul hg0]
  simp [G, g, Fin.init_def]

variable {Ω : Type*} [MeasurableSpace Ω] {b : Fin 3 → Ω → C(I, ℝ)} {P : Measure Ω}

/-- The norm of a vector of Brownian bridges at the time `s` is almost everywhere measurable. -/
private theorem aemeasurable_norm (hb : ∀ i, IsBrownianBridge (b i) P) (s : I) :
    AEMeasurable (fun ω ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω s : EuclideanSpace ℝ (Fin 3))‖) P := by
  have h (i : Fin 3) := (ContinuousMap.measurable_eval s).comp_aemeasurable (hb i).aemeasurable
  simp only [Function.comp_def] at h
  fun_prop

/-- The norm of three independent Brownian bridges at the times `t` and at a later time `u`: the
joint law is the composition-product of the law at the times `t` and of the transition kernel of the
three-dimensional Bessel bridge. -/
private theorem map_norm_prodMk_eq_compProd (hindep : iIndepFun b P)
    (hb : ∀ i, IsBrownianBridge (b i) P) {t : Fin (p + 1) → I} (ht : Monotone t) {u : I}
    (hu : t (Fin.last p) ≤ u) :
    P.map (fun ω ↦ (fun i ↦ ‖(WithLp.toLp 2 fun j ↦ b j ω (t i) : EuclideanSpace ℝ (Fin 3))‖,
        ‖(WithLp.toLp 2 fun j ↦ b j ω u : EuclideanSpace ℝ (Fin 3))‖)) =
      P.map (fun ω i ↦ ‖(WithLp.toLp 2 fun j ↦ b j ω (t i) : EuclideanSpace ℝ (Fin 3))‖) ⊗ₘ
        lastKernel t u := by
  have := hindep.isProbabilityMeasure
  set s := t (Fin.last p)
  have hle (i : Fin (p + 1)) : t i ≤ s := ht (Fin.le_last i)
  let R : I → Ω → ℝ≥0 := fun r ω ↦ ‖(WithLp.toLp 2 fun j ↦ b j ω r : EuclideanSpace ℝ (Fin 3))‖₊
  let f : (Iic s → ℝ≥0) → Fin (p + 1) → ℝ := fun x i ↦ x ⟨t i, hle i⟩
  have hf : Measurable f := by fun_prop
  have hpast : AEMeasurable (fun ω (r : Iic s) ↦ R r ω) P :=
    (by fun_prop : Measurable fun (x : Fin 3 → I → ℝ) (r : Iic s) ↦
      ‖(WithLp.toLp 2 fun j ↦ x j r : EuclideanSpace ℝ (Fin 3))‖₊).comp_aemeasurable <|
        .of_eval fun j ↦ ContinuousMap.measurable_coeFun.comp_aemeasurable (hb j).aemeasurable
  have hjoint := hindep.map_prodMk_nnNorm_brownianBridge hb hu
  rw [Fintype.card_fin, Nat.cast_ofNat] at hjoint
  have hu' : AEMeasurable (R u) P := by
    simpa [R] using (aemeasurable_norm hb u).real_toNNReal
  have hbase : MeasurePreserving f (P.map fun ω (r : Iic s) ↦ R r ω)
      (P.map fun ω i ↦ (R (t i) ω : ℝ)) :=
    ⟨hf, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hpast⟩
  have hpush : MeasurePreserving (Prod.map f (↑))
      ((P.map fun ω (r : Iic s) ↦ R r ω) ⊗ₘ
        (besselBridgeKernel 3 s u).comap (fun x ↦ x ⟨s, le_rfl⟩) (measurable_pi_apply _))
      ((P.map fun ω i ↦ (R (t i) ω : ℝ)) ⊗ₘ lastKernel t u) :=
    hbase.compProd measurable_coe_nnreal_real <| .of_forall fun x ↦
      ⟨measurable_coe_nnreal_real, by rw [Kernel.comap_apply, lastKernel_apply, Real.toNNReal_coe]⟩
  have h := hpush.map_eq
  rw [← hjoint, AEMeasurable.map_map_of_aemeasurable hpush.measurable.aemeasurable
    (hpast.prodMk hu')] at h
  simpa only [R, f, Function.comp_def, Prod.map_apply, coe_nnNorm] using h

/-- The case of one time: for `0 < s < 1`, the norm of three independent Brownian bridges at the
time `s` has the one-time excursion density. Both are a chi law with three degrees of freedom. -/
private theorem map_norm_fin_one (hindep : iIndepFun b P) (hb : ∀ i, IsBrownianBridge (b i) P)
    {s : I} (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1) :
    P.map (fun ω (_ : Fin 1) ↦
        ‖(WithLp.toLp 2 fun i ↦ b i ω s : EuclideanSpace ℝ (Fin 3))‖) =
      (volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (excursionDensity (fun _ ↦ (s : ℝ)) x) := by
  have hv : toNNReal s * toNNReal (σ s) ≠ 0 := by
    simp [← NNReal.coe_ne_zero, h0.ne', sub_ne_zero.2 h1.ne']
  have h := (hindep.comp (fun _ x ↦ x s) fun _ ↦
    ContinuousMap.measurable_eval s).hasLaw_norm_gaussianReal hv fun i ↦
      (hasLaw_eval_standardBrownianBridgeMeasure s).fun_comp (hb i).hasLaw
  have hlaw : P.map (fun ω ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω s : EuclideanSpace ℝ (Fin 3))‖) =
      chiMeasure 3 √(s * (1 - s)) := by simpa using h.map_eq
  rw [Real.withDensity_excursionDensity_fin_one, ← hlaw,
    AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable
      (aemeasurable_norm hb s)]
  exact congrArg (P.map ·) (funext₂ fun ω i ↦ by simp [MeasurableEquiv.funUnique])

/-- **The normalized Brownian excursion is a three-dimensional Bessel bridge**: the Euclidean norm
of a vector of three independent Brownian bridges is a normalized Brownian excursion. -/
theorem _root_.ProbabilityTheory.iIndepFun.isNormalizedExcursion_norm_brownianBridge
    (hindep : iIndepFun b P) (hb : ∀ i, IsBrownianBridge (b i) P) :
    IsNormalizedExcursion (fun ω ↦
      ⟨fun s ↦ ‖(WithLp.toLp 2 fun i ↦ b i ω s : EuclideanSpace ℝ (Fin 3))‖, by fun_prop⟩) P := by
  rw [isNormalizedExcursion_iff]
  simp only [ContinuousMap.coe_mk]
  intro p
  induction p with
  | zero =>
    intro t _ h0 h1
    have ht (i : Fin 1) : t i = t 0 := by rw [Subsingleton.elim i 0]
    simp only [ht]
    exact map_norm_fin_one hindep hb h0 h1
  | succ p ih =>
    intro t ht h0 h1
    have hinit : StrictMono (Fin.init t) := ht.comp Fin.strictMono_castSucc
    have hlt : t (Fin.last p).castSucc < t (Fin.last (p + 1)) := ht (Fin.castSucc_lt_last _)
    have h := ih (Fin.init t) hinit h0 (lt_trans hlt h1)
    refine (MeasurableEquiv.piFinSuccAbove _ (Fin.last (p + 1))).map_measurableEquiv_injective ?_
    have hm (s : I) := aemeasurable_norm hb s
    rw [map_withDensity_excursionDensity ht h1, ← h,
      ← map_norm_prodMk_eq_compProd hindep hb hinit.monotone hlt.le,
      AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable
        (.of_eval fun i ↦ hm (t i)),
      AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (by fun_prop)]
    simp [Function.comp_def, Fin.init_def]

/-- **A normalized Brownian excursion exists**: the coordinate process of a probability measure on
the space `C(I, ℝ)` of continuous paths. -/
theorem exists_isNormalizedExcursion :
    ∃ P : Measure C(I, ℝ), IsNormalizedExcursion (fun ω : C(I, ℝ) ↦ ω) P := by
  have he := (iIndepFun_pi (μ := fun _ : Fin 3 ↦ standardBrownianBridgeMeasure)
    (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).isNormalizedExcursion_norm_brownianBridge
      fun i ↦ isBrownianBridge_iff_hasLaw.2
        (measurePreserving_eval (fun _ : Fin 3 ↦ standardBrownianBridgeMeasure) i).hasLaw
  exact ⟨_, (isNormalizedExcursion_id_map_iff he.aemeasurable).2 he⟩

end TauCeti
