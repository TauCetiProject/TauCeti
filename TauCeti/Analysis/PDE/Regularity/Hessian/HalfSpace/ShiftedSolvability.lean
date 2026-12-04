/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
public import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Resolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.ShiftedSegment
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.MeasureTheory.Function.Lp.Trace

/-!
# Krylov's shifted equation on a half-space: solvability and regularity in `W^{2,p}`

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation, and let `2 < p < ∞`. Let `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, be a half-space. This file
proves that there is `λ₀ > 0`, not depending on `H`, such that for every `μ ≥ λ₀` and every
`f ∈ Lᵖ(H)` the Dirichlet problem

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere in `H`, `u = 0` on `∂H`,

has exactly one strong solution `u ∈ W^{2,p}(H)`, the boundary condition meaning that the
first-order part of `u` lies in `W^{1,p}_0(H)` (in the `TauCeti.PDE` namespace,
`exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`). With the a priori
estimate
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`
this is Krylov's theorem on a half-space: the shifted operator is an isomorphism from
`W^{2,p}(H) ∩ W^{1,p}_0(H)` onto `Lᵖ(H)`.

The solutions agree across exponents: for `2 < p, r < ∞` and `μ` above a threshold, solutions
`u ∈ W^{2,p}(H)` and `w ∈ W^{2,r}(H)`, both vanishing on `∂H`, of the same equation are equal
almost everywhere
(`exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt`). So the
equation improves integrability up to the boundary: a solution `u ∈ W^{2,p}(H)` vanishing on `∂H`
whose right-hand side lies in `L^r(H)` lies in `W^{2,r}(H)`
(`exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt`), and
without the shift, a solution of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with `u, f ∈ L^r(H)` lies in `W^{2,r}(H)`
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt`). This is the
half-space counterpart of the whole-space integrability gain
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`. Localized by a cutoff, it
gives Gilbarg–Trudinger's Lemma 9.16 near a flat boundary portion for coefficients of vanishing
mean oscillation, as the whole-space statement gives the interior form.

The exponents are restricted to `p > 2` because the half-space a priori estimate is.

## The argument

* **The segment.** The coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`, are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1` and have vanishing mean oscillation, so the
  half-space estimate holds for each of them with one constant `C`, above a threshold `λ₀(t)`
  that does not depend on the half-space. The operators `Lₜ u - μ u` differ by
  `(t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, which is at most `K |t - s| ‖D²u‖`, and the estimate controls
  `‖D²u‖` with no factor of `μ`; so the estimate passes from `t` to its neighbours with the
  constant `2 C`, and by compactness one threshold serves the whole segment
  (`TauCeti.PDE.exists_forall_norm_le_lineMap_of_memVMO`, for the family of half-spaces).
* **Solvability.** At `t = 0` the operator is `Δ - μ`, which maps the functions vanishing on `∂H`
  onto `Lᵖ(H)`: the solution is the restriction of the whole-space solution with the odd extension
  of the datum
  (`TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt`).
  The method of continuity on `W^{2,p}(H) ∩ W^{1,p}_0(H)`
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`)
  carries surjectivity to `t = 1`, and the estimate gives injectivity.
* **Agreement across exponents.** At `t = 0`, solutions in `W^{2,p}(H)` and in `W^{2,r}(H)` are
  both the convolution of the heat resolvent kernel with the odd extension of the datum, since they
  are unique. Along the segment, agreement passes from one parameter to the next by a contraction
  whose iterates agree in both spaces
  (`TauCeti.Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap`).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6 and its half-space counterpart.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal InnerProductSpace Convolution

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-! ### The segment from `Δ - μ` -/

/-- **The segment with one bound.** For `2 < p < ∞` and `a` uniformly elliptic with vanishing mean
oscillation there are constants `K, C ≥ 0` and `λ₀ ≥ 1` such that for every `μ ≥ λ₀` and every
half-space `H = {x | c₀ < ⟪x, ν⟫}` the operators `L₀ u = tr D²u - μ u` and
`L₁ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(H)` to `Lᵖ(H)` satisfy `‖(L₁ - L₀) u‖ ≤ K ‖u‖`, and
`‖u‖ ≤ C ‖(1 - t) L₀ u + t L₁ u‖` for every `t ∈ [0, 1]` and every `u` vanishing on `∂H`. -/
private theorem exists_segment_of_memVMO_of_inner_lt (hp : 2 < p) (hp_top : p ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ K C lam₀ : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∃ L₀ L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
          Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
          L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
          L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) ∧
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
          ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
      (n := n) hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨K, C', lam₀, hK, hC', hlam₀, hseg⟩ := exists_forall_norm_le_lineMap_of_memVMO
    (𝒪 := fun H => ∃ ν c₀, ν ≠ 0 ∧ ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) hvmo hell fun hb hbell => by
      obtain ⟨lam₁, -, h⟩ := hC hb hbell
      exact ⟨lam₁, fun μ hμ _ ⟨_, _, hν, hH⟩ => h μ hμ hν hH⟩
  exact ⟨K, C', lam₀, hK, hC', hlam₀, fun μ hμ H ν c₀ hν hH => hseg μ hμ H ⟨ν, c₀, hν, hH⟩⟩

/-! ### The operator `Δ - μ` at the start of the segment -/

/-- **`Δ - μ` is onto on a half-space.** If `L₀ u = tr D²u - μ u` on `H = {x | c₀ < ⟪x, ν⟫}`,
`μ > 0`, then every `g ∈ Lᵖ(H)` is `L₀ u` for some `u ∈ W^{2,p}(H)` vanishing on `∂H`. -/
private theorem surjective_trace_sub_mul_of_inner_lt (hp : 1 < p) (hp_top : p ≠ ⊤) {μ : ℝ}
    (hμ : 0 < μ) {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ν : EuclideanSpace ℝ (Fin (n + 1))}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {L₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) (g) :
    ∃ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧ L₀ u = g := by
  obtain ⟨u, hu0, hu, -⟩ :=
    Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt hp hp_top
      hμ hν hH (Lp.memLp (-g))
  refine ⟨u, hu0, Lp.ext ?_⟩
  filter_upwards [hu, hL₀ u, Lp.coeFn_neg g] with x h₁ h₂ h₃
  rw [h₃, Pi.neg_apply] at h₁
  rw [h₂]
  linarith

/-- **Agreement across exponents for `Δ - μ` on a half-space.** Let `L₀ u = tr D²u - μ u` on
`W^{2,p}(H)` and `L₀' w = tr D²w - μ w` on `W^{2,r}(H)`, `μ > 0`, both injective on the functions
vanishing on `∂H`. If `L₀ v = L₀' w` almost everywhere on `H` for such `v` and `w`, then `v = w`
almost everywhere on `H`: both are the convolution of the heat resolvent kernel with the odd
extension of the common right-hand side. -/
private theorem value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {μ : ℝ} (hμ : 0 < μ)
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {L₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    {L₀' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2 →L[ℝ]
      Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₀ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀ u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hL₀' : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₀' u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (hinj : ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p → L₀ u = 0 → u = 0)
    (hinj' : ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H r → L₀' u = 0 → u = 0)
    {v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2}
    {w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2}
    (hv : Wkp.firstOrder 1 v ∈ w1p0Submodule volume H p)
    (hw : Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r)
    (h : (L₀ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] L₀' w) :
    (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 w := by
  -- The solution in `W^{2,q}` with datum `L₀ u` is `u` itself, with the explicit value.
  have hsol : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], 1 < q → q ≠ ⊤ →
      ∀ {L : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2 →L[ℝ]
        Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)},
      (∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
        L u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) →
      (∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q → L u = 0 → u = 0) →
      ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H]
          heatResolventKernel μ ⋆ fun x => (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (⇑(-L u)) x - (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L u))
              (hyperplaneReflection ν c₀ x) := by
    intro q _ hq hq_top L hL hLinj u hu
    obtain ⟨u', hu'0, hu', hval⟩ :=
      Wkp.exists_firstOrder_mem_w1p0Submodule_and_smul_value_sub_trace_ae_eq_of_inner_lt hq hq_top
        hμ hν hH (Lp.memLp (-L u))
    have hLu : L (u' - u) = 0 := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (L u') (L u), hL u', hu', Lp.coeFn_neg (L u),
        Lp.coeFn_zero ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)]
        with x h₁ h₂ h₃ h₄ h₅
      rw [map_sub, h₁, Pi.sub_apply, h₂, h₅, Pi.zero_apply]
      rw [h₄, Pi.neg_apply] at h₃
      linarith
    have hm : Wkp.firstOrder 1 (u' - u) ∈ w1p0Submodule volume H q := by
      rw [Wkp.firstOrder_sub, ← ClosedSubmodule.mem_toSubmodule_iff]
      exact Submodule.sub_mem _ hu'0 hu
    rw [sub_eq_zero.1 (hLinj _ hm hLu)] at hval
    exact hval
  have hHm : MeasurableSet (H : Set (EuclideanSpace ℝ (Fin (n + 1)))) := H.isOpen.measurableSet
  have hρm : MeasurePreserving (hyperplaneReflection ν c₀) volume volume :=
    measurePreserving_hyperplaneReflection volume ν c₀
  -- The odd extensions of the two data agree almost everywhere.
  have hI := (ae_eq_restrict_iff_indicator_ae_eq hHm).1
    (((Lp.coeFn_neg (L₀ v)).trans (h.neg)).trans (Lp.coeFn_neg (L₀' w)).symm)
  have hF : (fun x => (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀ v)) x -
      (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀ v))
        (hyperplaneReflection ν c₀ x)) =ᵐ[volume]
      fun x => (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀' w)) x -
        (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (⇑(-L₀' w))
          (hyperplaneReflection ν c₀ x) := by
    filter_upwards [hI, hρm.quasiMeasurePreserving.ae_eq_comp hI] with x h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂]
  refine (hsol hp hp_top hL₀ hinj v hv).trans ?_
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hF]
  exact (hsol hr hr_top hL₀' hinj' w hw).symm

/-! ### Solvability -/

/-- The equation `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` holds almost everywhere on `H` exactly when `L₁ u = f`,
for an operator `L₁` given by the left-hand side. -/
private theorem forall_sum_mul_inner_sub_mul_eq_iff {q : ℝ≥0∞} [Fact (1 ≤ q)] {μ : ℝ}
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {L₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2 →L[ℝ]
      Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)}
    (hL₁ : ∀ u, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H,
      L₁ u x = contraction (a x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) ↔
      (L₁ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] f := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h, hL₁ u] with x hx hx'
  · rw [hx', contraction_apply, hx]
  · rw [← hx, hx', contraction_apply]

/-- **Krylov's shifted equation on a half-space is uniquely solvable in `W^{2,p}`.** Let
`2 < p < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ, Λ`, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that
for every `μ ≥ λ₀`, every half-space `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0` and every
`f ∈ Lᵖ(H)` there is exactly one `u ∈ W^{2,p}(H)` whose first-order part lies in `W^{1,p}_0(H)`
with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on `H`.

The threshold does not depend on `H`. This is the half-space counterpart of
`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt (hp : 2 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p ∧
          ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
              EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, C, lam₀, -, -, hlam₀, hseg⟩ :=
    exists_segment_of_memVMO_of_inner_lt hp hp_top hvmo hell
  refine ⟨lam₀, zero_lt_one.trans_le hlam₀, fun μ hμ H ν c₀ hν hH f => ?_⟩
  obtain ⟨L₀, L₁, hL₀, hL₁, -, hnorm⟩ := hseg μ hμ hν hH
  have hiff : ∀ v, (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔ L₁ v = f := fun v => by
    rw [forall_sum_mul_inner_sub_mul_eq_iff hL₁, Lp.ext_iff]
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => ⟨C, hnorm t ht⟩)
      (surjective_trace_sub_mul_of_inner_lt (ENNReal.one_lt_two.trans hp) hp_top
        (zero_lt_one.trans_le (hlam₀.trans hμ)) hν hH hL₀) f
  exact ⟨u, ⟨hu0, (hiff u).2 hu⟩, fun v ⟨hv0, hv⟩ => huniq v ⟨hv0, (hiff v).1 hv⟩⟩

/-! ### Agreement of solutions across exponents -/

/-- An operator `T₀` at the start of a segment along which `‖u‖ ≤ C ‖T_t u‖` on the functions
vanishing on `∂H` is injective on them. -/
private theorem eq_zero_of_lineMap_zero {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {T₀ T₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H q 2 →L[ℝ]
      Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)} {C : ℝ}
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖) :
    ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume H q → T₀ u = 0 → u = 0 := by
  intro u hu hT
  have h0 := hn 0 (left_mem_Icc.2 zero_le_one) u hu
  rw [AffineMap.lineMap_apply_zero, hT, norm_zero, mul_zero] at h0
  exact norm_le_zero_iff.1 h0

/-- **Solutions of Krylov's shifted equation on a half-space agree across exponents.** Let
`2 < p, r < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `λ, Λ`, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0`
such that for `μ ≥ λ₀` and every half-space `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, if
`u ∈ W^{2,p}(H)` and `w ∈ W^{2,r}(H)` have first-order parts in `W^{1,p}_0(H)` and `W^{1,r}_0(H)`
and satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere on `H`,

then `u = w` almost everywhere on `H`. This is the half-space counterpart of
`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt
    (hp : 2 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 w := by
  obtain ⟨K₁, C₁, lam₁, hK₁, hC₁, hlam₁, hseg₁⟩ :=
    exists_segment_of_memVMO_of_inner_lt hp hp_top hvmo hell
  obtain ⟨K₂, C₂, lam₂, hK₂, hC₂, -, hseg₂⟩ :=
    exists_segment_of_memVMO_of_inner_lt hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, zero_lt_one.trans_le (hlam₁.trans (le_max_left _ _)),
    fun μ hμ H ν c₀ hν hH u w hu hw h => ?_⟩
  have hμ0 : 0 < μ := zero_lt_one.trans_le (hlam₁.trans ((le_max_left _ _).trans hμ))
  obtain ⟨L₀, L₁, hL₀, hL₁, hLK, hnorm⟩ := hseg₁ μ ((le_max_left _ _).trans hμ) hν hH
  obtain ⟨L₀', L₁', hL₀', hL₁', hLK', hnorm'⟩ := hseg₂ μ ((le_max_right _ _).trans hμ) hν hH
  have hn := fun t ht u hu => (hnorm t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) (norm_nonneg _))
  have hn' := fun t ht u hu => (hnorm' t ht u hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (norm_nonneg _))
  have hcompat : ∀ z z', (Wkp.value 2 z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 z' →
      ((L₁ - L₀) z : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] (L₁' - L₀') z' :=
    fun z z' hz => by
      filter_upwards [coeFn_sub_ae_eq_contraction_sub_one hL₀ hL₁ z,
        coeFn_sub_ae_eq_contraction_sub_one hL₀' hL₁' z',
        Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hz] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃]
  have h₀ := fun v w hv hw h₀ => value_ae_eq_of_trace_sub_mul_ae_eq_of_inner_lt
    (ENNReal.one_lt_two.trans hp) hp_top (ENNReal.one_lt_two.trans hr) hr_top hμ0 hν hH hL₀ hL₀'
    (eq_zero_of_lineMap_zero hn) (eq_zero_of_lineMap_zero hn') (v := v) (w := w) hv hw h₀
  refine Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap (add_nonneg hC₁ hC₂)
    (add_nonneg hK₁ hK₂) hn hn'
    (surjective_trace_sub_mul_of_inner_lt (ENNReal.one_lt_two.trans hp) hp_top hμ0 hν hH hL₀)
    (surjective_trace_sub_mul_of_inner_lt (ENNReal.one_lt_two.trans hr) hr_top hμ0 hν hH hL₀')
    (fun z => (hLK z).trans (by gcongr; linarith)) (fun z => (hLK' z).trans (by gcongr; linarith))
    hcompat h₀ hu hw ?_
  filter_upwards [h, hL₁ u, hL₁' w] with x hx h₁ h₂
  rw [h₁, h₂, contraction_apply, contraction_apply, hx]

/-- **`W^{2,r}` regularity for Krylov's shifted equation on a half-space.** Let `2 < p, r < ∞`,
and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`
and every half-space `H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, if `u ∈ W^{2,p}(H)` has first-order part
in `W^{1,p}_0(H)` and satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere on `H` with
`f ∈ L^r(H)`, then `u ∈ W^{2,r}(H)` with first-order part in `W^{1,r}_0(H)`: some such
`w ∈ W^{2,r}(H)` equals `u` almost everywhere on `H`. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt
    (hp : 2 < p) (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤)
    {lam Lam : ℝ} (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}, ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H)),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
        (∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
          Wkp.firstOrder 1 w ∈ w1p0Submodule volume H r ∧
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u := by
  obtain ⟨lam₁, hlam₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO_of_inner_lt hp hp_top hr
      hr_top hvmo hell
  obtain ⟨lam₂, -, h₂⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, lt_max_of_lt_left hlam₁, fun μ hμ H ν c₀ hν hH u f hu heq => ?_⟩
  obtain ⟨w, ⟨hw0, hw⟩, -⟩ := h₂ μ ((le_max_right _ _).trans hμ) hν hH f
  refine ⟨w, hw0, (h₁ μ ((le_max_left _ _).trans hμ) hν hH u w hu hw0 ?_).symm⟩
  filter_upwards [heq, hw] with x hx hx'
  rw [hx, hx']

/-- **Integrability gain on a half-space for coefficients of vanishing mean oscillation** (the
counterpart of Gilbarg–Trudinger, Lemma 9.16, near a flat boundary). Let `2 < p, r < ∞` and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither
symmetric nor continuous in general, whose operators `a(x)` have vanishing mean oscillation. Let
`H = {x | c₀ < ⟪x, ν⟫}`, `ν ≠ 0`, and let `u ∈ W^{2,p}(H)` have first-order part in
`W^{1,p}_0(H)` and solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `H`, where `u, f ∈ Lʳ(H)`.

Then `u ∈ W^{2,r}(H)` with first-order part in `W^{1,r}_0(H)`: its value is the value of such an
element `v` of `W^{2,r}(H)`, and the weak Hessians of `u` and `v` agree almost everywhere. This is
the half-space counterpart of `TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`.
-/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_inner_lt (hp : 2 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H p 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H))
    (hur : MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H))
    (heq : ∀ᵐ x ∂volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) H r 2,
      Wkp.firstOrder 1 v ∈ w1p0Submodule volume H r ∧
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict H]
          Wkp.iteratedGradient 1 u := by
  obtain ⟨lam₀, -, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO_of_inner_lt hp hp_top
      hr hr_top hvmo hell
  have hg := hf.sub (hur.const_mul lam₀)
  obtain ⟨v, hv0, hv⟩ := h lam₀ le_rfl hν hH u (hg.toLp _) hu (by
    filter_upwards [heq, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx', Pi.sub_apply])
  exact ⟨v, hv0, hv, Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩

end PDE

end TauCeti
