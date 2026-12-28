/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.PDE.Ellipticity.AlmostEverywhere
import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
import TauCeti.Analysis.PDE.Regularity.Hessian.Shifted.Segment
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.FirstOrderZero
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Solvability and regularity of Krylov's shifted whole-space equation in `W^{2,p}`

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic almost everywhere with constants
`0 < λ ≤ Λ`, neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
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

The threshold depends on `a` only through `λ`, `Λ` and its VMO modulus: there are `K` and
`δ > 0`, depending only on `n`, `p`, `λ` and `Λ`, such that `λ₀ = K r₀⁻²` serves for every
locally integrable field `a`, uniformly elliptic almost everywhere, and every radius `r₀ > 0` with
`η_a(16 r₀) ≤ δ`
(`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`). This is the
form of the threshold in the a priori estimate
(`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`, in
the `TauCeti.PDE` namespace), and the statement for coefficients of vanishing mean oscillation
follows by choosing such a radius.

These inverses agree across exponents. For `1 < p, r < ∞` there is `λ₀ > 0` such that for
`μ ≥ λ₀`, solutions `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` of the same equation are
equal almost everywhere
(`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`). So the
equation improves integrability: if `u ∈ W^{2,p}(ℝ^{n+1})` and `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u ∈ L^r`, then
`u ∈ W^{2,r}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO`). The a
priori estimate alone gives no such conclusion, since it assumes `u ∈ W^{2,r}`. Both thresholds
have the form `λ₀ = K r₀⁻²` as well, with `K` and `δ` depending only on `n`, `p`, `r`, `λ` and
`Λ`, for every radius `r₀ > 0` with `η_a(16 r₀) ≤ δ`
(`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le` and
`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`). A
local strong solution multiplied by a cutoff solves the shifted equation on the whole space, with
the lower-order terms of the cutoff on the right, which is the form in which this regularity
applies to local solutions.

Without the shift this is the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation: a strong solution `u ∈ W^{2,p}(ℝ^{n+1})` of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with
`u, f ∈ Lʳ(ℝ^{n+1})` lies in `W^{2,r}(ℝ^{n+1})`, with the same weak Hessian
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`). For coefficients uniformly
close to a constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`; coefficients of
vanishing mean oscillation are close to constants only in mean, so the solution operator of `Δ - μ`
alone does not give a contraction. The mean oscillation need only be small at one radius:
`η_a(16 r₀) ≤ δ` for some `r₀ > 0`, with `δ` depending only on `n`, `p`, `r`, `λ` and `Λ`,
suffices (`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le`).

## The argument

Changing `a` on a null set does not affect the equation or the VMO modulus, so `a` may be assumed
elliptic everywhere (`TauCeti.PDE.exists_uniformlyEllipticOn_univ_ae_eq`).

* **The segment.** The coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`, are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1`. Each `aₜ` differs from `t a` by a constant, so its
  VMO modulus is `t η_a ≤ η_a`, and the a priori estimate stated in terms of the VMO modulus holds
  for every `aₜ` with one constant above the one threshold `K r₀⁻²`
  (`TauCeti.PDE.exists_forall_norm_le_lineMap_of_vmoModulus_le`). No compactness argument along
  the segment is needed.
* **The method of continuity.** For `μ > 0` this bounds the `W^{2,p}` norm of `u` by
  `(1 + μ⁻¹) C ‖Lₜ u‖` uniformly in `t`. At `t = 0` the operator is `Δ - μ`, which is onto
  (`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`), so the method of continuity
  (`TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`, on
  the whole space where every function vanishes on the empty boundary) makes `L₁` onto, and the
  bound makes it injective.
* **Agreement across exponents.** At `t = 0` the solutions in `W^{2,p}` and in `W^{2,r}` agree,
  since both are convolutions with the heat resolvent kernel
  (`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`). Along the segment, agreement passes
  from one parameter to the next by a contraction whose iterates agree in both spaces, since equal
  values have equal weak Hessians
  (`TauCeti.Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap`, through
  `TauCeti.PDE.value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap`).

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

/-- **The segment with one bound, explicit in the VMO modulus.** For `1 < p < ∞` and constants
`λ, Λ` there are `K, δ > 0` with the following property. Let `a` be locally integrable and uniformly
elliptic with constants `λ, Λ`, let `r₀ > 0` satisfy `η_a(16 r₀) ≤ δ`, and let `μ ≥ K r₀⁻²`. Then
there are constants `K', C ≥ 0` such that the operators `L₀ u = tr D²u - μ u` and
`L₁ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` from `W^{2,p}(ℝ^{n+1})` to `Lᵖ(ℝ^{n+1})` satisfy
`‖(L₁ - L₀) u‖ ≤ K' ‖u‖` and `‖u‖ ≤ C ‖(1 - t) L₀ u + t L₁ u‖` for every `t ∈ [0, 1]`. -/
private theorem exists_segment_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        UniformlyEllipticOn univ a lam Lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∃ K' C : ℝ, 0 ≤ K' ∧ 0 ≤ C ∧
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
        (∀ u, ‖(L₁ - L₀) u‖ ≤ K' * ‖u‖) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Wkp.firstOrder 1 u ∈ w1p0Submodule volume ⊤ p →
          ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖ := by
  -- The a priori estimate for every field with the constants `min λ 1` and `max Λ 1`, which
  -- covers the segment from `Δ - μ`.
  obtain ⟨C, K, δ, hK, hδ, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le
      (n := n) hp hp_top (min lam 1) (max Lam 1)
  refine ⟨K, δ, hK, hδ, fun {a r₀} hloc hell hr₀ hη μ hμ => ?_⟩
  have hμ0 : 0 < μ := (by positivity : 0 < K * (r₀ ^ 2)⁻¹).trans_le hμ
  obtain ⟨K', hK', hseg⟩ := exists_forall_norm_le_lineMap_of_vmoModulus_le (p := p)
    (𝒪 := fun Ω => Ω = ⊤) hloc hell hη fun hb hbell hbη μ hμ Ω hΩ u _ f heq => by
      subst hΩ
      exact hC hb hbell.ae hr₀ hbη μ hμ u f (by rwa [Measure.ae_restrict_coe_opens_top] at heq)
  exact ⟨K', (1 + μ⁻¹) * C, hK', by positivity, hseg μ hμ hμ0 ⊤ rfl⟩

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
  filter_upwards [hf, Wkp.smul_valueL_sub_laplacianL_ae μ w, hL₀ w]
    with x h₁ h₂ h₃
  rw [h₂, Pi.neg_apply] at h₁
  rw [h₃]
  linarith

/-! ### Solvability -/

/-- **Krylov's shifted whole-space equation is uniquely solvable in `W^{2,p}`, above a threshold
explicit in the VMO modulus.** Let `1 < p < ∞` and `0 < λ ≤ Λ`. There are `K > 0` and `δ > 0`,
depending only on `n`, `p`, `λ` and `Λ`, with the following property. Let `a` be a coefficient
matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)` are locally
integrable and uniformly elliptic with constants `λ, Λ` almost everywhere, and let `r₀ > 0` be a
radius at which the VMO modulus satisfies `η_a(16 r₀) ≤ δ`. Then for every `μ ≥ K r₀⁻²` and every
`f ∈ Lᵖ(ℝ^{n+1})` there is exactly one `u ∈ W^{2,p}(ℝ^{n+1})` with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere.

So the threshold `λ₀ = K r₀⁻²` depends on `a` only through `λ`, `Λ` and its VMO modulus. The a
priori estimate (in the `TauCeti.PDE` namespace)
`exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le` has a
threshold of the same form, so above the larger of the two thresholds, and for `r₀` below
both radii, `u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bijection from `W^{2,p}(ℝ^{n+1})` onto `Lᵖ(ℝ^{n+1})`
whose inverse obeys that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, hseg⟩ := exists_segment_of_vmoModulus_le (n := n) hp hp_top lam Lam
  refine ⟨K, δ, hK, hδ, fun {a₀ r₀} hloc₀ hell₀ hr₀ hη₀ μ hμ f => ?_⟩
  -- Replace the coefficient by one elliptic everywhere, equal to it almost everywhere.
  obtain ⟨a, hell, haa₀, hloc, hη⟩ := exists_uniformlyEllipticOn_univ_ae_eq hell₀ hloc₀
  replace hη := (hη _).trans_le hη₀
  have hμ0 : 0 < μ := (by positivity : 0 < K * (r₀ ^ 2)⁻¹).trans_le hμ
  obtain ⟨_, _, -, -, L₀, L₁, hL₀, hL₁, -, hnorm⟩ := hseg hloc hell hr₀ hη μ hμ
  have hiff : ∀ v, (∀ᵐ x, ∑ i, ∑ j, a₀ x i j * ⟪Wkp.iteratedGradient 1 v x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔
        L₁ v = f := fun v => by
    have hv : (∀ᵐ x, ∑ i, ∑ j, a₀ x i j * ⟪Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔
        ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x :=
      Filter.eventually_congr (haa₀.mono fun x hx => by rw [hx])
    rw [hv, ← Measure.ae_restrict_coe_opens_top, ae_sum_mul_inner_sub_mul_eq_iff_coeFn_ae_eq hL₁,
      Lp.ext_iff]
  -- `Δ - μ` is onto, hence so is `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ - μ`, by the method of continuity.
  obtain ⟨u, ⟨-, hu⟩, huniq⟩ :=
    Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (fun t ht => ⟨_, hnorm t ht⟩) (surjective_trace_sub_mul hp hp_top hμ0 hL₀) f
  exact ⟨u, (hiff u).2 hu, fun v hv => huniq v ⟨W1p.mem_w1p0Submodule_top hp_top _, (hiff v).1 hv⟩⟩

/-- **Krylov's shifted whole-space equation is uniquely solvable in `W^{2,p}`.** Let `1 < p < ∞`,
and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ` almost
everywhere, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that
for every `μ ≥ λ₀` and every `f ∈ Lᵖ(ℝ^{n+1})` there is exactly one `u ∈ W^{2,p}(ℝ^{n+1})` with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere.

The threshold depends on `a` through the radius below which its mean oscillation is small, as
`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le` states. The
solution satisfies the a priori estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`
once `μ` is also above the threshold of that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : ∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-! ### Agreement of solutions across exponents -/

/-- **Solutions of Krylov's shifted equation agree across exponents, above a threshold explicit in
the VMO modulus.** Let `1 < p, r < ∞` and `0 < λ ≤ Λ`. There are `K > 0` and `δ > 0`, depending only
on `n`, `p`, `r`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on
`ℝ^{n+1}` whose operators `a(x)` are locally integrable and uniformly elliptic with constants `λ, Λ`
almost everywhere, and let `r₀ > 0` be a radius at which the VMO modulus satisfies `η_a(16 r₀) ≤ δ`.
Then for `μ ≥ K r₀⁻²`, if `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere,

then `u = w` almost everywhere. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨K₁, δ₁, hK₁, hδ₁, hseg₁⟩ := exists_segment_of_vmoModulus_le (n := n) hp hp_top lam Lam
  obtain ⟨K₂, δ₂, -, hδ₂, hseg₂⟩ := exists_segment_of_vmoModulus_le (n := n) hr hr_top lam Lam
  refine ⟨max K₁ K₂, min δ₁ δ₂, lt_max_of_lt_left hK₁, lt_min hδ₁ hδ₂,
    fun {a₀ r₀} hloc₀ hell₀ hr₀ hη₀ μ hμ u w h₀ => ?_⟩
  -- Replace the coefficient by one elliptic everywhere, equal to it almost everywhere.
  obtain ⟨a, hell, haa₀, hloc, hη⟩ := exists_uniformlyEllipticOn_univ_ae_eq hell₀ hloc₀
  replace hη := (hη _).trans_le hη₀
  have h : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x := by
    filter_upwards [h₀, haa₀] with x hx hax
    rw [hax, hx]
  have hr₀' : 0 < (r₀ ^ 2)⁻¹ := by positivity
  have hμ0 : 0 < μ := (mul_pos (lt_max_of_lt_left hK₁) hr₀').trans_le hμ
  obtain ⟨K₁', C₁, hK₁', hC₁, L₀, L₁, hL₀, hL₁, hLK, hnorm⟩ := hseg₁ hloc hell hr₀
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀'.le).trans hμ)
  obtain ⟨K₂', C₂, hK₂', hC₂, L₀', L₁', hL₀', hL₁', hLK', hnorm'⟩ := hseg₂ hloc hell hr₀
    (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀'.le).trans hμ)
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
  exact value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_forall_norm_le_lineMap hK₁' hK₂' hC₁ hC₂ hL₀
    hL₁ hL₀' hL₁' hLK hLK' hnorm hnorm' (surjective_trace_sub_mul hp hp_top hμ0 hL₀)
    (surjective_trace_sub_mul hr hr_top hμ0 hL₀') h₀ (W1p.mem_w1p0Submodule_top hp_top _)
    (W1p.mem_w1p0Submodule_top hr_top _) (ae_restrict_of_ae h)

/-- **Solutions of Krylov's shifted equation agree across exponents.** Let `1 < p, r < ∞`, and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ` almost
everywhere, whose operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that
for `μ ≥ λ₀`, if `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere,

then `u = w` almost everywhere. The threshold depends on `a` through the radius below which its
mean oscillation is small, as
`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le` states. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : ∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le (n := n) hp hp_top hr
      hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- **`W^{2,r}` regularity for Krylov's shifted equation, above a threshold explicit in the VMO
modulus.** Let `1 < p, r < ∞` and `0 < λ ≤ Λ`. There are `K > 0` and `δ > 0`, depending only on `n`,
`p`, `r`, `λ` and `Λ`, with the following property. Let `a` be a coefficient matrix on `ℝ^{n+1}`
whose operators `a(x)` are locally integrable and uniformly elliptic with constants `λ, Λ` almost
everywhere, and let `r₀ > 0` be a radius at which the VMO modulus satisfies `η_a(16 r₀) ≤ δ`. Then
for `μ ≥ K r₀⁻²`, if `u ∈ W^{2,p}(ℝ^{n+1})` satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere
with `f ∈ L^r(ℝ^{n+1})`, then `u ∈ W^{2,r}(ℝ^{n+1})`: some `w ∈ W^{2,r}(ℝ^{n+1})` equals `u` almost
everywhere. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ μ : ℝ, K * (r₀ ^ 2)⁻¹ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨K₁, δ₁, hK₁, hδ₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_vmoModulus_le (n := n) hp hp_top hr
      hr_top lam Lam
  obtain ⟨K₂, δ₂, -, hδ₂, h₂⟩ :=
    exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hr hr_top lam Lam
  refine ⟨max K₁ K₂, min δ₁ δ₂, lt_max_of_lt_left hK₁, lt_min hδ₁ hδ₂,
    fun {a r₀} hloc hell hr₀ hη μ hμ u f hu => ?_⟩
  have hr₀' : 0 ≤ (r₀ ^ 2)⁻¹ := by positivity
  obtain ⟨w, hw, -⟩ := h₂ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀').trans hμ) f
  refine ⟨w, (h₁ hloc hell hr₀ (hη.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) μ
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀').trans hμ) u w ?_).symm⟩
  filter_upwards [hu, hw] with x h₁ h₂
  rw [h₁, h₂]

/-- **`W^{2,r}` regularity for Krylov's shifted equation.** Let `1 < p, r < ∞`, and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ` almost everywhere, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`, if
`u ∈ W^{2,p}(ℝ^{n+1})` satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere with
`f ∈ L^r(ℝ^{n+1})`, then `u ∈ W^{2,r}(ℝ^{n+1})`: some `w ∈ W^{2,r}(ℝ^{n+1})` equals `u` almost
everywhere. The threshold depends on `a` through the radius below which its mean oscillation is
small, as stated by
`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le`. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : ∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨K, δ, hK, hδ, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp
      hp_top hr hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact ⟨K * (r₀ ^ 2)⁻¹, by positivity, h hvmo.memBMO.locallyIntegrable hell hr₀ hη⟩

/-- **Integrability gain for coefficients of small mean oscillation** (the counterpart of
Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let `1 < p, r < ∞` and `0 < λ ≤ Λ`. There is
`δ > 0`, depending only on `n`, `p`, `r`, `λ` and `Λ`, with the following property. Let `a` be a
coefficient matrix on `ℝ^{n+1}`, neither symmetric nor continuous in general, whose operators `a(x)`
are locally integrable and uniformly elliptic with constants `λ, Λ` almost everywhere, and whose VMO
modulus satisfies `η_a(16 r₀) ≤ δ` at some radius `r₀ > 0`. Let `u ∈ W^{2,p}(ℝ^{n+1})` solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, where `u, f ∈ Lʳ(ℝ^{n+1})`.

Then `u ∈ W^{2,r}(ℝ^{n+1})`: its value is the value of an element `v` of `W^{2,r}(ℝ^{n+1})`, and
the weak Hessians of `u` and `v` agree almost everywhere. Coefficients of vanishing mean
oscillation satisfy the hypothesis at a small enough radius
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`). -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) (lam Lam : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        (∀ᵐ x, UniformlyEllipticOn {x} a lam Lam) → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal δ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, MemLp f r volume →
        MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r volume →
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f x) →
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨K, δ, -, hδ, h⟩ :=
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_vmoModulus_le (n := n) hp
      hp_top hr hr_top lam Lam
  refine ⟨δ, hδ, fun {a r₀} hloc hell hr₀ hη u f hf hur heq => ?_⟩
  -- Shift by `μ = K r₀⁻²`: then `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f - μ u ∈ Lʳ`.
  set μ := K * (r₀ ^ 2)⁻¹
  have hg : MemLp (fun x => f x - μ * Wkp.value 2 u x) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hf.sub (hur.const_mul μ)).mono_measure Measure.restrict_le_self
  obtain ⟨v, hv⟩ := h hloc hell hr₀ hη μ le_rfl u (hg.toLp _) (by
    have hgv : (hg.toLp _ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
        fun x => f x - μ * Wkp.value 2 u x := by
      rw [← Measure.ae_restrict_coe_opens_top]
      exact hg.coeFn_toLp
    filter_upwards [heq, hgv] with x hx hx'
    rw [hx, hx'])
  refine ⟨v, hv, ?_⟩
  rw [← Measure.ae_restrict_coe_opens_top] at hv ⊢
  exact Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv

/-- **Integrability gain for coefficients of vanishing mean oscillation** (the counterpart of
Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let `1 < p, r < ∞` and let `a` be a coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ` almost everywhere, neither symmetric
nor continuous in general, whose operators `a(x)` have vanishing mean oscillation. Let
`u ∈ W^{2,p}(ℝ^{n+1})` solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, where `u, f ∈ Lʳ(ℝ^{n+1})`.

Then `u ∈ W^{2,r}(ℝ^{n+1})`: its value is the value of an element `v` of `W^{2,r}(ℝ^{n+1})`, and
the weak Hessians of `u` and `v` agree almost everywhere. For coefficients uniformly close to a
constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`; for
coefficients whose mean oscillation is small at one radius it is
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : ∀ᵐ x, UniformlyEllipticOn {x} a lam Lam)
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
  obtain ⟨δ, hδ, h⟩ :=
    exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le (n := n) hp hp_top hr hr_top lam Lam
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 hδ)
    (by norm_num : (0 : ℝ) < 16)
  exact h hvmo.memBMO.locallyIntegrable hell hr₀ hη u hf hur heq

end PDE

end TauCeti
