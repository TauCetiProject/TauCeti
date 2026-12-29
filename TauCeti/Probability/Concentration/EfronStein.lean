/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The Efron–Stein inequality

This file proves the Efron–Stein inequality for a square-integrable measurable function of
independent coordinates, stated on `Measure.pi` over an arbitrary finite index type. If `X` has law
`Measure.pi μ`, then `Var f(X) ≤ ∑ i, E[Var_i f(X)]`, where `Var_i f(x)` is the variance of
`y ↦ f (Function.update x i y)` under `μ i`, i.e. the variance of `f` in the `i`-th coordinate
with all other coordinates frozen.

The two-factor law of total variance `evariance_prod_eq` and Jensen bound
`MeasureTheory.Integrable.evariance_integral_prod_le` yield the two-factor Efron–Stein inequality
`evariance_prod_le`. The finite-coordinate proof is by induction on the number of coordinates,
followed by transport along an equivalence `Fin n ≃ ι`.

## Main results

* `TauCeti.Probability.efronStein`: the Efron–Stein inequality on `Measure.pi` over a finite index
  type, with arbitrary (dependent) coordinate spaces.
* `TauCeti.Probability.variance_pi_le_sum_integral_variance`: its real-valued form.
* `TauCeti.Probability.variance_pi_le_sum_integral_sub_update_sq`: the variance is at most the sum
  over `i` of the mean squared change of `f` when its `i`-th coordinate is replaced by a constant,
  if `f` and the functions obtained from it by such a replacement are square integrable.
* `ProbabilityTheory.iIndepFun.integral_norm_sub_integral_sq_le_sum_update`: the same bound for a
  real or complex function of finitely many independent random variables.

## References

* B. Efron and C. Stein, *The jackknife estimate of variance*, Ann. Statist. 9 (1981), 586–596.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 3.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TauCeti.Probability

universe u

/-- The Efron–Stein inequality on `Measure.pi` over `Fin 0`. -/
private theorem efronStein_zero {α : Fin 0 → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} :
    evariance f (Measure.pi μ) ≤
      ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ := by
  have hc : ∀ ω, ∫ x, f x ∂Measure.pi μ = f ω := fun ω => by
    have hconst : f = fun _ => f ω := funext fun x => by rw [Subsingleton.elim x ω]
    rw [hconst]
    simp
  have h0 : ∀ ω, ‖f ω - f default‖ₑ ^ 2 = 0 := fun ω => by
    rw [Subsingleton.elim ω default]
    simp
  rw [evariance, hc default]
  simp [h0]

/-- The average, over the remaining coordinates, of the variance in coordinate `0` is the `i = 0`
term of the Efron–Stein sum. -/
private theorem lintegral_evariance_piFinSuccAbove_symm_zero {n : ℕ} {α : Fin (n + 1) → Type u}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    ∫⁻ w, evariance (fun a => f ((MeasurableEquiv.piFinSuccAbove α 0).symm (a, w))) (μ 0)
        ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) =
      ∫⁻ x, evariance (fun y => f (Function.update x 0 y)) (μ 0) ∂Measure.pi μ := by
  have hGp : Measurable fun p => evariance (fun y => f (Function.update
      ((MeasurableEquiv.piFinSuccAbove α 0).symm p) 0 y)) (μ 0) :=
    (measurable_evariance_update μ 0 hf).comp (MeasurableEquiv.piFinSuccAbove α 0).symm.measurable
  rw [← ((measurePreserving_piFinSuccAbove μ 0).symm _).lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove α 0).symm.measurableEmbedding,
    lintegral_prod _ hGp.aemeasurable]
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.update_insertNth]
  rw [lintegral_const, measure_univ, mul_one]

/-- The Efron–Stein inequality on `Measure.pi` over `Fin n`. -/
private theorem efronStein_fin : ∀ {n : ℕ} {α : Fin n → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ},
    Measurable f → MemLp f 2 (Measure.pi μ) →
    evariance f (Measure.pi μ) ≤
      ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ
  | 0, _, _, μ, _, _, _, _ => efronStein_zero μ
  | n + 1, α, _, μ, _, f, hf, hL => by
    -- Split off coordinate `0`: `e` identifies `∀ i, α i` with
    -- `α 0 × ∀ j, α (succAbove 0 j)`.
    set e := MeasurableEquiv.piFinSuccAbove α 0 with he
    have mp : MeasurePreserving e (Measure.pi μ)
        ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) :=
      measurePreserving_piFinSuccAbove μ 0
    have mps := mp.symm e
    set F : α 0 × (∀ j, α (Fin.succAbove 0 j)) → ℝ := fun p => f (e.symm p) with hFdef
    have hFm : Measurable F := hf.comp e.symm.measurable
    have hFL : MemLp F 2 ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) :=
      hL.comp_measurePreserving mps
    set G : Fin (n + 1) → (∀ i, α i) → ℝ≥0∞ :=
      fun i x => evariance (fun y => f (Function.update x i y)) (μ i) with hGdef
    have hGm : ∀ i, Measurable (G i) := fun i => measurable_evariance_update μ i hf
    have hEv : evariance f (Measure.pi μ) =
        evariance F ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) :=
      (mps.evariance_fun_comp e.symm.measurableEmbedding f).symm
    have hG : ∀ (j : Fin n) (a : α 0) (w : ∀ j, α (Fin.succAbove 0 j)),
        evariance (fun y => F (a, Function.update w j y)) (μ (Fin.succAbove 0 j)) =
          G (Fin.succAbove 0 j) (e.symm (a, w)) := fun j a w => by
      simp only [hFdef, hGdef, he, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_update]
    have hslice := hFL.ae_memLp_prod_right
    have hGp : ∀ j, Measurable fun p => G j (e.symm p) := fun j =>
      (hGm j).comp e.symm.measurable
    -- Step 2: the induction hypothesis handles the remaining coordinates, slice by slice.
    have h1 : ∫⁻ a, evariance (fun w => F (a, w)) (Measure.pi fun j => μ (Fin.succAbove 0 j))
          ∂(μ 0) ≤ ∑ j : Fin n, ∫⁻ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ := by
      calc _ ≤ ∫⁻ a, ∑ j : Fin n, ∫⁻ w, G (Fin.succAbove 0 j) (e.symm (a, w))
              ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) ∂(μ 0) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hslice] with a ha
            have := efronStein_fin (α := fun j => α (Fin.succAbove 0 j))
              (fun j => μ (Fin.succAbove 0 j)) (f := fun w => F (a, w))
              (hFm.comp measurable_prodMk_left) ha
            simpa only [hG] using this
        _ = ∑ j : Fin n, ∫⁻ a, ∫⁻ w, G (Fin.succAbove 0 j) (e.symm (a, w))
              ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) ∂(μ 0) :=
            lintegral_finsetSum' _ fun j _ =>
              (Measurable.lintegral_prod_right' (hGp _)).aemeasurable
        _ = _ := Finset.sum_congr rfl fun j _ => by
            rw [← mps.lintegral_comp_emb e.symm.measurableEmbedding,
              lintegral_prod _ (hGp _).aemeasurable]
    -- Step 3: the first-coordinate term is the `i = 0` summand.
    have h2 := lintegral_evariance_piFinSuccAbove_symm_zero μ hf
    calc evariance f (Measure.pi μ) = evariance F _ := hEv
      _ ≤ _ := evariance_prod_le hFL.aestronglyMeasurable
      _ ≤ (∑ j : Fin n, ∫⁻ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ) +
          ∫⁻ x, G 0 x ∂Measure.pi μ := add_le_add h1 h2.le
      _ = ∑ i, ∫⁻ x, G i x ∂Measure.pi μ := by rw [Fin.sum_univ_succAbove _ 0, add_comm]

/-- **The Efron–Stein inequality** on `Measure.pi` over a finite index type: for a square
integrable measurable function `f` of independent coordinates, the variance of `f` is at most the
sum over `i` of the average variance of `f` in coordinate `i` with the other coordinates frozen. -/
theorem efronStein {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type u}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hL : MemLp f 2 (Measure.pi μ)) :
    evariance f (Measure.pi μ) ≤
      ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ := MeasurableEquiv.piCongrLeft α e
  have mp : MeasurePreserving Φ (Measure.pi fun k => μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hupd : ∀ (k : Fin (Fintype.card ι)) (y : ∀ k, α (e k)) (v : α (e k)),
      Φ (Function.update y k v) = Function.update (Φ y) (e k) v := by
    intro k y v
    simpa [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using
      Function.piCongrLeft'_symm_update α e.symm y k v
  have hEv : evariance (fun x => f (Φ x)) (Measure.pi fun k => μ (e k)) =
      evariance f (Measure.pi μ) := mp.evariance_fun_comp Φ.measurableEmbedding f
  have hterm : ∀ k : Fin (Fintype.card ι),
      ∫⁻ y, evariance (fun v => f (Φ (Function.update y k v))) (μ (e k))
          ∂Measure.pi (fun k => μ (e k)) =
        ∫⁻ x, evariance (fun v => f (Function.update x (e k) v)) (μ (e k)) ∂Measure.pi μ := by
    intro k
    simp_rw [hupd]
    exact mp.lintegral_comp_emb Φ.measurableEmbedding
      (fun x => evariance (fun v => f (Function.update x (e k) v)) (μ (e k)))
  calc evariance f (Measure.pi μ)
      = evariance (fun x => f (Φ x)) (Measure.pi fun k => μ (e k)) := hEv.symm
    _ ≤ ∑ k, ∫⁻ y, evariance (fun v => f (Φ (Function.update y k v))) (μ (e k))
          ∂Measure.pi (fun k => μ (e k)) :=
        efronStein_fin (α := fun k => α (e k)) (fun k => μ (e k)) (f := fun x => f (Φ x))
          (hf.comp Φ.measurable) (hL.comp_measurePreserving mp)
    _ = ∑ k, ∫⁻ x, evariance (fun v => f (Function.update x (e k) v)) (μ (e k)) ∂Measure.pi μ :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = ∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ :=
        Equiv.sum_comp e fun i =>
          ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ

/-- **The Efron–Stein inequality** on `Measure.pi` over a finite index type, in real form: for a
square integrable measurable function `f` of independent coordinates, the variance of `f` is at
most the sum over `i` of the average variance of `f` in coordinate `i` with the other coordinates
frozen. -/
theorem variance_pi_le_sum_integral_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤
      ∑ i, ∫ x, Var[fun y => f (Function.update x i y); μ i] ∂Measure.pi μ := by
  have hG (i : ι) := measurable_evariance_update μ i hf
  -- Each section variance is at most the section second moment, which integrates to that of `f`.
  have hfin (i : ι) :
      ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (hL.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.mp hL).ne ?_
    calc _ ≤ ∫⁻ x, ∫⁻ y, ‖f (Function.update x i y)‖ₑ ^ 2 ∂μ i ∂Measure.pi μ :=
          lintegral_mono fun x => by
            have hx : Measurable fun y => f (Function.update x i y) :=
              hf.comp (measurable_update x)
            rw [evariance_def' hx.aestronglyMeasurable]
            exact tsub_le_self
      _ = _ := TauCeti.lintegral_pi_update μ (hf.eNorm.pow_const 2) i
  calc Var[f; Measure.pi μ] = (evariance f (Measure.pi μ)).toReal := rfl
    _ ≤ (∑ i, ∫⁻ x, evariance (fun y => f (Function.update x i y)) (μ i) ∂Measure.pi μ).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) (efronStein μ hf hL)
    _ = _ := by
      rw [ENNReal.toReal_sum fun i _ => hfin i]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_toReal (hG i).aemeasurable (ae_lt_top (hG i) (hfin i))).symm

/-- **The Efron–Stein inequality with frozen coordinates.** Let `f` be a square integrable
measurable function of independent coordinates and let `c i` be constants, such that each function
obtained from `f` by replacing its coordinate `i` by `c i` is also square integrable. Then the
variance of `f` is at most the sum over `i` of the mean square of the change of `f` when its
coordinate `i` is replaced by `c i`. -/
theorem variance_pi_le_sum_integral_sub_update_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hL : MemLp f 2 (Measure.pi μ)) (c : ∀ i, α i)
    (hc : ∀ i, MemLp (fun x ↦ f (Function.update x i (c i))) 2 (Measure.pi μ)) :
    Var[f; Measure.pi μ] ≤
      ∑ i, ∫ x, (f x - f (Function.update x i (c i))) ^ 2 ∂Measure.pi μ := by
  refine (variance_pi_le_sum_integral_variance μ hf hL).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hint : Integrable (fun x ↦ (f x - f (Function.update x i (c i))) ^ 2) (Measure.pi μ) :=
    (hL.sub (hc i)).integrable_sq
  rw [← integral_integral_update_pi μ i hint]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ variance_nonneg _ _)
    (integrable_comp_update_prod μ i hint).integral_prod_left (.of_forall fun x ↦ ?_)
  have hx : Measurable fun y ↦ f (Function.update x i y) := hf.comp (measurable_update x)
  have h := variance_le_expectation_sq (μ := μ i)
    (hx.sub_const (f (Function.update x i (c i)))).aestronglyMeasurable
  rw [variance_sub_const hx.aestronglyMeasurable] at h
  simpa only [Function.update_idem, Pi.pow_apply] using h

end TauCeti.Probability

/-- **The Efron–Stein inequality for independent random variables, with frozen coordinates.** Let
`X i` be finitely many independent random variables, `F` a real or complex measurable function of
them and `c i` constants, such that `F(X)` and each function obtained from it by replacing `X i` by
`c i` are square integrable. Then the mean squared deviation of `F(X)` from its expectation is at
most the sum over `i` of the mean squared change of `F(X)` when `X i` is replaced by `c i`. -/
theorem ProbabilityTheory.iIndepFun.integral_norm_sub_integral_sq_le_sum_update
    {𝕜 Ω ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {α : ι → Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i} (hX : iIndepFun X P)
    (hm : ∀ i, AEMeasurable (X i) P) {F : (∀ i, α i) → 𝕜} (hF : Measurable F)
    (hL : MemLp (fun ω ↦ F fun i ↦ X i ω) 2 P) (c : ∀ i, α i)
    (hc : ∀ i, MemLp (fun ω ↦ F (Function.update (fun j ↦ X j ω) i (c i))) 2 P) :
    ∫ ω, ‖F (fun i ↦ X i ω) - ∫ ω', F (fun i ↦ X i ω') ∂P‖ ^ 2 ∂P ≤
      ∑ i, ∫ ω, ‖F (fun j ↦ X j ω) - F (Function.update (fun j ↦ X j ω) i (c i))‖ ^ 2 ∂P := by
  have := hX.isProbabilityMeasure
  have (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).2 inferInstance
  have hXm : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.2 hm
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map hm).1 hX
  have hupd (i : ι) : Measurable fun x : ∀ i, α i ↦ Function.update x i (c i) :=
    measurable_update_left
  -- The bound for a real function, transported to the product of the laws.
  have key (g : (∀ i, α i) → ℝ) (hg : Measurable g) (hgL : MemLp (fun ω ↦ g fun i ↦ X i ω) 2 P)
      (hgc : ∀ i, MemLp (fun ω ↦ g (Function.update (fun j ↦ X j ω) i (c i))) 2 P) :
      ∫ ω, (g (fun i ↦ X i ω) - ∫ ω', g (fun i ↦ X i ω') ∂P) ^ 2 ∂P ≤
        ∑ i, ∫ ω, (g (fun j ↦ X j ω) - g (Function.update (fun j ↦ X j ω) i (c i))) ^ 2 ∂P := by
    have h := TauCeti.Probability.variance_pi_le_sum_integral_sub_update_sq
      (fun i ↦ P.map (X i)) hg
      (by rw [← hmap]; exact (memLp_map_measure_iff hg.aestronglyMeasurable hXm).2 hgL) c
      fun i ↦ by
        rw [← hmap]
        exact (memLp_map_measure_iff (hg.comp (hupd i)).aestronglyMeasurable hXm).2 (hgc i)
    rw [← hmap, variance_eq_integral hg.aemeasurable,
      integral_map hXm hg.aestronglyMeasurable, integral_map hXm (by fun_prop)] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact integral_map hXm ((hg.sub (hg.comp (hupd i))).pow_const 2).aestronglyMeasurable
  have hre := key (fun x ↦ RCLike.re (F x)) (RCLike.continuous_re.measurable.comp hF) hL.re
    fun i ↦ (hc i).re
  have him := key (fun x ↦ RCLike.im (F x)) (RCLike.continuous_im.measurable.comp hF) hL.im
    fun i ↦ (hc i).im
  have hsplit {Y : Ω → 𝕜} (hY : MemLp Y 2 P) :
      ∫ ω, ‖Y ω‖ ^ 2 ∂P = ∫ ω, RCLike.re (Y ω) ^ 2 ∂P + ∫ ω, RCLike.im (Y ω) ^ 2 ∂P := by
    rw [← integral_add hY.re.integrable_sq hY.im.integrable_sq]
    exact integral_congr_ae (.of_forall fun ω ↦ RCLike.norm_sq_eq_def.trans (by ring))
  have hi := hL.integrable one_le_two
  have h₀ := hsplit (hL.sub (memLp_const (∫ ω, F (fun i ↦ X i ω) ∂P)))
  have h₁ (i : ι) := hsplit (hL.sub (hc i))
  simp only [Pi.sub_apply, map_sub] at h₀ h₁
  rw [h₀, Finset.sum_congr rfl fun i _ ↦ h₁ i, Finset.sum_add_distrib, ← integral_re hi,
    ← integral_im hi]
  exact add_le_add hre him
