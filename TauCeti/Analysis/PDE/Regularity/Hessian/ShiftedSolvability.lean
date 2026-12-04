/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.ShiftedSegment
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Solvability and regularity of Krylov's shifted whole-space equation in `W^{2,p}`

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation, and let `1 < p < ∞`. This file proves that there is `λ₀ > 0` such that for every
`μ ≥ λ₀` and every `f ∈ Lᵖ(ℝ^{n+1})` the equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere in `ℝ^{n+1}`

has exactly one strong solution `u ∈ W^{2,p}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`). Together with the
a priori estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`,

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`,

this is Krylov's whole-space theorem for `1 < p < ∞`: for `μ` above both thresholds,
`u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bijection from `W^{2,p}(ℝ^{n+1})` onto `Lᵖ(ℝ^{n+1})` whose inverse
obeys the estimate.

These inverses agree across exponents. For `1 < p, r < ∞` there is `λ₀ > 0` such that for
`μ ≥ λ₀`, solutions `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` of the same equation are
equal almost everywhere
(`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`). So the
equation improves integrability: if `u ∈ W^{2,p}(ℝ^{n+1})` and `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u ∈ L^r`, then
`u ∈ W^{2,r}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO`). The a
priori estimate alone gives no such conclusion, since it assumes `u ∈ W^{2,r}`. A local strong
solution multiplied by a cutoff solves the shifted equation on the whole space, with the
lower-order terms of the cutoff on the right, which is the form in which this regularity applies
to local solutions.

Without the shift this is the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation: a strong solution `u ∈ W^{2,p}(ℝ^{n+1})` of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with
`u, f ∈ Lʳ(ℝ^{n+1})` lies in `W^{2,r}(ℝ^{n+1})`, with the same weak Hessian
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`). For coefficients uniformly
close to a constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`; coefficients of
vanishing mean oscillation are close to constants only in mean, so the solution operator of `Δ - μ`
alone does not give a contraction.

## The argument

* **The segment.** The coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`, are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1`, and have vanishing mean oscillation. So the a priori
  estimate holds for each of them with one constant `C`, above a threshold `λ₀(t)` that depends on
  `t` through the radius below which the mean oscillation of `aₜ` is small.
* **One threshold.** The operators `Lₜ u = ∑ᵢⱼ (aₜ)ᵢⱼ ∂ᵢ∂ⱼu - μ u` satisfy
  `Lₜ u - Lₛ u = (t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, which is at most `K |t - s| ‖D²u‖`. The a priori
  estimate controls `‖D²u‖` by `C ‖Lₜ u‖` with no factor of `μ`, so for `C K |t - s| ≤ 1 / 2`
  the estimate passes from `t` to `s` with the constant `2 C`, at every `μ ≥ λ₀(t)`: the radius
  does not depend on `μ`. Finitely many such neighbourhoods cover `[0, 1]`, and the largest of
  their thresholds serves the whole segment (`TauCeti.PDE.exists_forall_norm_le_lineMap_of_memVMO`,
  for the whole space).
* **The method of continuity.** For `μ ≥ 1` this bounds the `W^{2,p}` norm of `u` by `2 C ‖Lₜ u‖`
  uniformly in `t`. At `t = 0` the operator is `Δ - μ`, which is onto
  (`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`), so the method of continuity
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`, on
  the whole space where every function vanishes on the empty boundary) makes `L₁` onto, and the
  bound makes it injective.
* **Agreement across exponents.** At `t = 0` the solutions in `W^{2,p}` and in `W^{2,r}` agree,
  since both are convolutions with the heat resolvent kernel
  (`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`). Along the segment, agreement passes
  from one parameter to the next by a contraction whose iterates agree in both spaces, since equal
  values have equal weak Hessians
  (`TauCeti.Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap`).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16 (agreement of solutions across exponents
  by the same iterates, for continuous coefficients).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The segment from `Δ - μ` -/

/-- **The segment with one bound.** For `1 < p < ∞` and `a` uniformly elliptic with vanishing mean
oscillation there are constants `K, C ≥ 0` and `λ₀ ≥ 1` such that for every `μ ≥ λ₀` the operators
`L₀ u = tr D²u - μ u` and `L₁ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(ℝ^{n+1})` to `Lᵖ(ℝ^{n+1})`
satisfy `‖(L₁ - L₀) u‖ ≤ K ‖u‖` and `‖u‖ ≤ C ‖(1 - t) L₀ u + t L₁ u‖` for every `t ∈ [0, 1]`. -/
private theorem exists_segment_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ K C lam₀ : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⊤ p →
          ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO (n := n)
      hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨K, C', lam₀, hK, hC', hlam₀, hseg⟩ := exists_forall_norm_le_lineMap_of_memVMO
    (𝒪 := fun Ω => Ω = ⊤) hvmo hell fun hb hbell => by
      obtain ⟨lam₁, -, h⟩ := hC hb hbell
      refine ⟨lam₁, fun μ hμ Ω hΩ u _ f heq => ?_⟩
      subst hΩ
      exact h μ hμ u f (by rwa [Measure.ae_restrict_coe_opens_top] at heq)
  exact ⟨K, C', lam₀, hK, hC', hlam₀, fun μ hμ => hseg μ hμ ⊤ rfl⟩

/-- **`Δ - μ` is onto.** If `L₀ u = tr D²u - μ u` on `W^{2,p}(ℝ^{n+1})`, `μ > 0`, then every
`g ∈ Lᵖ(ℝ^{n+1})` is `L₀ u` for some `u ∈ W^{2,p}(ℝ^{n+1})`. -/
private theorem surjective_trace_sub_mul (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ} (hμ : 0 < μ)
    {L₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) (g) :
    ∃ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⊤ p ∧ L₀ u = g := by
  obtain ⟨w, hw⟩ := Wkp.smul_valueL_sub_laplacianL_surjective hp hp_top hμ (-g)
  refine ⟨w, W1p.mem_w1p0Submodule_top hp_top _, Lp.ext ?_⟩
  have hf := Lp.coeFn_neg g
  rw [← hw] at hf
  filter_upwards [hf, ae_restrict_of_ae (Wkp.smul_valueL_sub_laplacianL_ae μ w), hL₀ w]
    with x h₁ h₂ h₃
  rw [h₂, Pi.neg_apply] at h₁
  rw [h₃]
  linarith

/-! ### Solvability -/

/-- **Krylov's shifted whole-space equation is uniquely solvable in `W^{2,p}`.** Let `1 < p < ∞`,
and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for every
`μ ≥ λ₀` and every `f ∈ Lᵖ(ℝ^{n+1})` there is exactly one `u ∈ W^{2,p}(ℝ^{n+1})` with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere.

The solution satisfies the a priori estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`
once `μ` is also above the threshold of that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, C, lam₀, -, -, hlam₀, hseg⟩ := exists_segment_of_memVMO hp hp_top hvmo hell
  refine ⟨lam₀, zero_lt_one.trans_le hlam₀, fun μ hμ f => ?_⟩
  obtain ⟨L₀, L₁, hL₀, hL₁, -, hnorm⟩ := hseg μ hμ
  have hiff : ∀ v, (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔
        L₁ v = f := fun v => by
    rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      filter_upwards [h, (hL₁ v).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
        with x hx hx'
    · rw [hx', contraction_apply, hx]
    · rw [← hx, hx', contraction_apply]
  -- `Δ - μ` is onto, hence so is `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ`, by the method of continuity.
  obtain ⟨u, ⟨-, hu⟩, huniq⟩ :=
    Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => ⟨C, hnorm t ht⟩)
      (surjective_trace_sub_mul hp hp_top (zero_lt_one.trans_le (hlam₀.trans hμ)) hL₀) f
  exact ⟨u, (hiff u).2 hu, fun v hv => huniq v ⟨W1p.mem_w1p0Submodule_top hp_top _, (hiff v).1 hv⟩⟩

/-! ### Agreement of solutions across exponents -/

/-- **Solutions of Krylov's shifted equation agree across exponents.** Let `1 < p, r < ∞`, and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`,
if `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere,

then `u = w` almost everywhere. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨K₁, C₁, lam₁, hK₁, hC₁, hlam₁, hseg₁⟩ := exists_segment_of_memVMO hp hp_top hvmo hell
  obtain ⟨K₂, C₂, lam₂, hK₂, hC₂, -, hseg₂⟩ := exists_segment_of_memVMO hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, zero_lt_one.trans_le (hlam₁.trans (le_max_left _ _)),
    fun μ hμ u w h => ?_⟩
  have hμ0 : 0 < μ := zero_lt_one.trans_le (hlam₁.trans ((le_max_left _ _).trans hμ))
  obtain ⟨L₀, L₁, hL₀, hL₁, hLK, hnorm⟩ := hseg₁ μ ((le_max_left _ _).trans hμ)
  obtain ⟨L₀', L₁', hL₀', hL₁', hLK', hnorm'⟩ := hseg₂ μ ((le_max_right _ _).trans hμ)
  have hn := fun t ht u hu => (hnorm t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (norm_nonneg _))
  have hn' := fun t ht u hu => (hnorm' t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (norm_nonneg _))
  have hcompat : ∀ z z', (Wkp.value 2 z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))] Wkp.value 2 z' →
      ((L₁ - L₀) z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))] (L₁' - L₀') z' :=
    fun z z' hz => by
      filter_upwards [coeFn_sub_ae_eq_contraction_sub_one hL₀ hL₁ z,
        coeFn_sub_ae_eq_contraction_sub_one hL₀' hL₁' z',
        Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hz] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
  -- At `t = 0` both solutions are convolutions with the heat resolvent kernel.
  have h₀ := fun (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
      (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2)
      (_ : Wkp.firstOrder 1 v ∈ w1p0Submodule volume ⊤ p)
      (_ : Wkp.firstOrder 1 w ∈ w1p0Submodule volume ⊤ r)
      (h₀ : (L₀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))] L₀' w) =>
    ae_restrict_of_ae (s := ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _))
      (Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq (v := v) (w := w) hp_top hr_top hμ0 (by
      rw [← Measure.ae_restrict_coe_opens_top (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))]
      filter_upwards [h₀, hL₀ v, hL₀' w] with x hx h₁ h₂
      rw [h₁, h₂] at hx
      linarith))
  rw [Filter.EventuallyEq, ← Measure.ae_restrict_coe_opens_top]
  refine Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap (add_nonneg hC₁ hC₂)
    (add_nonneg hK₁ hK₂) hn hn' (surjective_trace_sub_mul hp hp_top hμ0 hL₀)
    (surjective_trace_sub_mul hr hr_top hμ0 hL₀')
    (fun z => (hLK z).trans (by gcongr; linarith)) (fun z => (hLK' z).trans (by gcongr; linarith))
    hcompat h₀ (W1p.mem_w1p0Submodule_top hp_top _) (W1p.mem_w1p0Submodule_top hr_top _) ?_
  filter_upwards [ae_restrict_of_ae h, hL₁ u, hL₁' w] with x hx h₁ h₂
  rw [h₁, h₂, contraction_apply, contraction_apply, hx]

/-- **`W^{2,r}` regularity for Krylov's shifted equation.** Let `1 < p, r < ∞`, and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)`
have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`, if
`u ∈ W^{2,p}(ℝ^{n+1})` satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere with
`f ∈ L^r(ℝ^{n+1})`, then `u ∈ W^{2,r}(ℝ^{n+1})`: some `w ∈ W^{2,r}(ℝ^{n+1})` equals `u` almost
everywhere. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨lam₁, hlam₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO hp hp_top hr hr_top hvmo
      hell
  obtain ⟨lam₂, -, h₂⟩ := exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO hr hr_top
    hvmo hell
  refine ⟨max lam₁ lam₂, lt_max_of_lt_left hlam₁, fun μ hμ u f hu => ?_⟩
  obtain ⟨w, hw, -⟩ := h₂ μ ((le_max_right _ _).trans hμ) f
  refine ⟨w, (h₁ μ ((le_max_left _ _).trans hμ) u w ?_).symm⟩
  filter_upwards [hu, hw] with x h₁ h₂
  rw [h₁, h₂]

/-- **Integrability gain for coefficients of vanishing mean oscillation** (the counterpart of
Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let `1 < p, r < ∞` and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither symmetric nor
continuous in general, whose operators `a(x)` have vanishing mean oscillation. Let
`u ∈ W^{2,p}(ℝ^{n+1})` solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, where `u, f ∈ Lʳ(ℝ^{n+1})`.

Then `u ∈ W^{2,r}(ℝ^{n+1})`: its value is the value of an element `v` of `W^{2,r}(ℝ^{n+1})`, and
the weak Hessians of `u` and `v` agree almost everywhere. For coefficients uniformly close to a
constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f r volume)
    (hur : MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r volume)
    (heq : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
        Wkp.iteratedGradient 1 u := by
  obtain ⟨lam₀, -, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO hp hp_top hr hr_top
      hvmo hell
  have hg : MemLp (fun x => f x - lam₀ * Wkp.value 2 u x) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hf.sub (hur.const_mul lam₀)).mono_measure Measure.restrict_le_self
  obtain ⟨v, hv⟩ := h lam₀ le_rfl u (hg.toLp _) (by
    have hgv : (hg.toLp _ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
        fun x => f x - lam₀ * Wkp.value 2 u x := by
      rw [← Measure.ae_restrict_coe_opens_top]
      exact hg.coeFn_toLp
    filter_upwards [heq, hgv] with x hx hx'
    rw [hx, hx'])
  refine ⟨v, hv, ?_⟩
  rw [← Measure.ae_restrict_coe_opens_top] at hv ⊢
  exact Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv

end PDE

end TauCeti
