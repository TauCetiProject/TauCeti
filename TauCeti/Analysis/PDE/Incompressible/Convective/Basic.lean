/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
public import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv

/-!
# Antisymmetry and divergence of the convective form

Let `u : E → E` be a velocity field on a finite-dimensional real inner product space `E`, and let
`v, w : E → F` have weak derivatives `V, W`. The convective term `(u · ∇) v` is `V x (u x)`, and
the convective trilinear form of the Navier–Stokes equations is

`b(u, v, w) = ∫ ⟪(u · ∇) v, w⟫ = ∫ ⟪V x (u x), w x⟫`.

Integrating `div (⟪v, w⟫ u) = ⟪(u · ∇) v, w⟫ + ⟪v, (u · ∇) w⟫ + ⟪v, w⟫ div u` over the whole
space gives

`b(u, v, w) + b(u, w, v) = -∫ (div u) ⟪v, w⟫`

(`TauCeti.HasWeakDivergenceOn.integral_inner_apply_add_integral_inner_apply`), for `u ∈ Lᵃ`,
`v ∈ L² ∩ Lᵇ`, `w ∈ Lᵇ`, `V, W ∈ L²` and `div u ∈ Lᶜ` with `1/2 + 1/b + 1/a = 1` and
`2/b + 1/c = 1`. The energy class in dimensions two and three, where `H¹ ⊆ L⁴`, has
`a = b = 4` and `c = 2`: `u, v, w ∈ L⁴`, `v ∈ L²`, and `V, W` and `div u` in `L²`. For a
divergence-free field `u ∈ L⁴` the form is antisymmetric in its last two arguments
(`TauCeti.IsSolenoidalOn.integral_inner_apply_eq_neg_integral_inner_apply`), so
`b(u, v, v) = 0` (`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero`); this cancellation
is what makes the nonlinear term disappear from the energy identity. For a general `u`,
`b(u, v, v) = -½ ∫ (div u) ‖v‖²` (`TauCeti.HasWeakDivergenceOn.integral_inner_apply_self`).
For a bounded divergence-free field `u` (`a = c = ∞`, `b = 2`), the same antisymmetry and
cancellation hold for all `v, w` in `H¹`, with no integrability beyond `L²`
(`TauCeti.IsSolenoidalOn.integral_inner_apply_eq_neg_integral_inner_apply_of_memLp_top`,
`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero_of_memLp_top`); this is the case of a
mollified advecting velocity, as in Leray's regularized equations.
Tested against a test field `φ`, antisymmetry is the divergence form `(u · ∇) v = div (v ⊗ u)`
of the convective term in the sense of distributions
(`TauCeti.IsSolenoidalOn.integral_inner_apply_eq_neg_integral_inner_fderiv_apply`). For a
divergence-free `C¹` field `u`, the divergence of the convective term is
`div ((u · ∇) u) = tr ((∇u)²)` in distributions
(`ContDiff.integral_inner_gradient_fderiv_apply_eq_neg_integral_mul_trace`): this is the right side
of the pressure Poisson equation, and it follows from
`TauCeti.HasWeakFDerivOn.integral_trace_comp_eq_integral_trace_mul_trace` applied to `φ u` and a
cutoff of `u`, so it needs only one derivative of `u`. Pointwise, the divergence of `u ⊗ u` is
`(u · ∇) u + (div u) u` (`DifferentiableAt.sum_fderiv_rankOne_self_apply`), so it is the
convective term when `u` is divergence-free.

The identity is `TauCeti.HasWeakDivergenceOn.integral_apply_eq_neg_integral_mul` applied to the
scalar function `⟪v, w⟫`, whose weak derivative is given by the bilinear Leibniz rule
`TauCeti.HasWeakFDerivOn.bilin_of_memLp`; every pairing is controlled by Hölder's inequality with
the exponents `1/2 + 1/b + 1/a = 1`.

## References

R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, Chapter II, §1, where the
trilinear form `b` and its antisymmetry are introduced on bounded domains.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Distributions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {u : E → E} {g : E → ℝ} {v w : E → F} {V W : E → E →L[ℝ] F}

/-- **The convective form against a divergence.** Let `u` have weak divergence `g` on the whole
space, and let `v, w` have weak derivatives `V, W ∈ L²`. Let `u ∈ Lᵃ`, `v, w ∈ Lᵇ` with `b < ∞`,
`v ∈ L²` and `g ∈ Lᶜ`, where `1/2 + 1/b + 1/a = 1` and `1/b + 1/b + 1/c = 1`. Then

`∫ ⟪(u · ∇) v, w⟫ + ∫ ⟪v, (u · ∇) w⟫ = -∫ g ⟪v, w⟫`.

The exponents `a = b = 4`, `c = 2` give the energy class in dimensions two and three, and
`a = c = ∞`, `b = 2` a bounded field `u`. -/
theorem HasWeakDivergenceOn.integral_inner_apply_add_integral_inner_apply {a b c : ℝ≥0∞}
    (hu : HasWeakDivergenceOn μ ⊤ u g) (hv : HasWeakFDerivOn μ ⊤ v V)
    (hw : HasWeakFDerivOn μ ⊤ w W) (hb : b ≠ ∞) (hab : 2⁻¹ + b⁻¹ + a⁻¹ = 1)
    (hbc : b⁻¹ + b⁻¹ + c⁻¹ = 1) (hua : MemLp u a μ) (hv2 : MemLp v 2 μ) (hvb : MemLp v b μ)
    (hwb : MemLp w b μ) (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) (hg : MemLp g c μ) :
    ∫ x, ⟪V x (u x), w x⟫_ℝ ∂μ + ∫ x, ⟪v x, W x (u x)⟫_ℝ ∂μ =
      -∫ x, g x * ⟪v x, w x⟫_ℝ ∂μ := by
  -- Hölder exponents: `Dψ ∈ Lˢ` and `ψ ∈ Lᵗ` for `ψ = ⟪v, w⟫`, `V (u) ∈ Lᵉ`, with
  -- `1/s = 1/2 + 1/b`, `1/t = 2/b` and `1/e = 1/2 + 1/a`.
  let s : ℝ≥0∞ := (2⁻¹ + b⁻¹)⁻¹
  let t : ℝ≥0∞ := (b⁻¹ + b⁻¹)⁻¹
  let e : ℝ≥0∞ := (2⁻¹ + a⁻¹)⁻¹
  have : ENNReal.HolderTriple 2 b s := ENNReal.HolderTriple.of 2 b
  have : ENNReal.HolderTriple b b t := ENNReal.HolderTriple.of b b
  have : ENNReal.HolderTriple 2 a e := ENNReal.HolderTriple.of 2 a
  have : s.HolderConjugate a := ENNReal.holderConjugate_iff.2 (by rw [inv_inv, hab])
  have : t.HolderConjugate c := ENNReal.holderConjugate_iff.2 (by rw [inv_inv, hbc])
  have : e.HolderConjugate b :=
    ENNReal.holderConjugate_iff.2 (by rw [inv_inv, add_right_comm, hab])
  have hbb : b⁻¹ + b⁻¹ ≤ 1 := hbc ▸ le_self_add
  have h2b : (2 : ℝ≥0∞)⁻¹ + b⁻¹ ≤ 1 := hab ▸ le_self_add
  have hb2 : b⁻¹ ≤ 2⁻¹ := not_lt.1 fun h ↦ (ENNReal.add_lt_add h h).not_ge
    (ENNReal.inv_two_add_inv_two ▸ hbb)
  have hst : s ≤ t := ENNReal.inv_le_inv.1 (by simp only [s, t, inv_inv]; gcongr)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact (1 ≤ b) := ⟨ENNReal.inv_le_one.1 (hb2.trans (by norm_num))⟩
  let B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hB (a b : F) : B a b = ⟪a, b⟫_ℝ := innerSL_apply_apply (𝕜 := ℝ) a b
  -- The weak derivative of `⟪v, w⟫`.
  have hψ := hv.bilin_of_memLp B (p := b) (p' := 2) (q := b) (q' := 2) hb (by simp) hb (by simp)
    hbb h2b (by rwa [add_comm]) hw (fun K _ _ ↦ hvb.restrict K) (fun K _ _ ↦ hV.restrict K)
    (fun K _ _ ↦ hwb.restrict K) (fun K _ _ ↦ hW.restrict K)
  -- The Hölder bounds on the pairings.
  have hψt : MemLp (fun x ↦ B (v x) (w x)) t μ := B.memLp_of_bilin t hvb hwb
  have hDψ : MemLp (fun x ↦ B.precompL E (V x) (w x) + B.precompR E (v x) (W x)) s μ :=
    ((B.precompL E).memLp_of_bilin s hV hwb).add ((B.precompR E).memLp_of_bilin s hvb hW)
  let A : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  have hVu : MemLp (fun x ↦ V x (u x)) e μ := A.memLp_of_bilin e hV hua
  have hWu : MemLp (fun x ↦ W x (u x)) e μ := A.memLp_of_bilin e hW hua
  have h₁ : Integrable (fun x ↦ ⟪V x (u x), w x⟫_ℝ) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hVu hwb)
  have h₂ : Integrable (fun x ↦ ⟪v x, W x (u x)⟫_ℝ) μ :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hvb hWu)
  have h₁₂ : Integrable (fun x ↦ ⟪V x (u x), w x⟫_ℝ + ⟪v x, W x (u x)⟫_ℝ) μ := h₁.add h₂
  have key := hu.integral_apply_eq_neg_integral_mul (s := s) (s' := a) (t := t) (t' := c) hψ hst
    (fun K _ ↦ hψt.restrict K) (fun K _ ↦ hDψ.restrict K) (fun K _ ↦ hua.restrict K)
    (fun K _ ↦ hg.restrict K) (by simpa [hB] using h₁₂) (hψt.integrable_mul hg)
    (memLp_one_iff_integrable.1 ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1
      (B.memLp_of_bilin s hv2 hwb) hua))
  simp only [add_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, hB] at key
  rw [integral_add h₁ h₂] at key
  simpa only [mul_comm (g _)] using key

/-- **The convective form on a diagonal.** Let `u` have weak divergence `g` on the whole space and
let `v` have a weak derivative `V`. If `u ∈ L⁴`, `v ∈ L² ∩ L⁴` and `V, g ∈ L²`, then
`∫ ⟪(u · ∇) v, v⟫ = -½ ∫ g ‖v‖²`. -/
theorem HasWeakDivergenceOn.integral_inner_apply_self (hu : HasWeakDivergenceOn μ ⊤ u g)
    (hv : HasWeakFDerivOn μ ⊤ v V) (hu4 : MemLp u 4 μ) (hv2 : MemLp v 2 μ) (hv4 : MemLp v 4 μ)
    (hV : MemLp V 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ⟪V x (u x), v x⟫_ℝ ∂μ = -(∫ x, g x * ‖v x‖ ^ 2 ∂μ) / 2 := by
  have h := hu.integral_inner_apply_add_integral_inner_apply hv hv ENNReal.ofNat_ne_top
    (by rw [add_assoc, ENNReal.inv_four_add_inv_four, ENNReal.inv_two_add_inv_two])
    (by rw [ENNReal.inv_four_add_inv_four, ENNReal.inv_two_add_inv_two]) hu4 hv2 hv4 hv4 hV hV hg
  simp only [real_inner_comm (v _) (V _ _), real_inner_self_eq_norm_sq] at h ⊢
  linarith

/-- **Antisymmetry of the convective form.** For a divergence-free field `u ∈ L⁴` on the whole
space and fields `v, w` with weak derivatives `V, W`, where `v ∈ L² ∩ L⁴`, `w ∈ L⁴` and
`V, W ∈ L²`, `∫ ⟪(u · ∇) v, w⟫ = -∫ ⟪v, (u · ∇) w⟫`. -/
theorem IsSolenoidalOn.integral_inner_apply_eq_neg_integral_inner_apply
    (hu : IsSolenoidalOn μ ⊤ u) (hv : HasWeakFDerivOn μ ⊤ v V) (hw : HasWeakFDerivOn μ ⊤ w W)
    (hu4 : MemLp u 4 μ) (hv2 : MemLp v 2 μ) (hv4 : MemLp v 4 μ) (hw4 : MemLp w 4 μ)
    (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    ∫ x, ⟪V x (u x), w x⟫_ℝ ∂μ = -∫ x, ⟪v x, W x (u x)⟫_ℝ ∂μ := by
  have h := (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hu)
    |>.integral_inner_apply_add_integral_inner_apply hv hw ENNReal.ofNat_ne_top
      (by rw [add_assoc, ENNReal.inv_four_add_inv_four, ENNReal.inv_two_add_inv_two])
      (by rw [ENNReal.inv_four_add_inv_four, ENNReal.inv_two_add_inv_two]) hu4 hv2 hv4 hw4 hV hW
      (MemLp.zero' (ε := ℝ))
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h
  linarith

/-- **The convective form vanishes on a diagonal.** For a divergence-free field `u ∈ L⁴` on the
whole space and a field `v ∈ L² ∩ L⁴` with weak derivative `V ∈ L²`,
`∫ ⟪(u · ∇) v, v⟫ = 0`. -/
theorem IsSolenoidalOn.integral_inner_apply_self_eq_zero (hu : IsSolenoidalOn μ ⊤ u)
    (hv : HasWeakFDerivOn μ ⊤ v V) (hu4 : MemLp u 4 μ) (hv2 : MemLp v 2 μ) (hv4 : MemLp v 4 μ)
    (hV : MemLp V 2 μ) :
    ∫ x, ⟪V x (u x), v x⟫_ℝ ∂μ = 0 := by
  simpa using (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hu).integral_inner_apply_self hv hu4 hv2
    hv4 hV (MemLp.zero' (ε := ℝ))

/-- **The divergence form of the convective term.** For a divergence-free field `u ∈ L⁴` on the
whole space and a field `v ∈ L⁴` with weak derivative `V ∈ L²`, the convective term
`(u · ∇) v` is the divergence of `v ⊗ u` in the sense of distributions: for every test field `φ`,
`∫ ⟪(u · ∇) v, φ⟫ = -∫ ⟪v, Dφ (u)⟫`. -/
theorem IsSolenoidalOn.integral_inner_apply_eq_neg_integral_inner_fderiv_apply
    (hu : IsSolenoidalOn μ ⊤ u) (hv : HasWeakFDerivOn μ ⊤ v V) (hu4 : MemLp u 4 μ)
    (hv4 : MemLp v 4 μ) (hV : MemLp V 2 μ) (φ : 𝓓((⊤ : Opens E), F)) :
    ∫ x, ⟪V x (u x), φ x⟫_ℝ ∂μ = -∫ x, ⟪v x, fderiv ℝ φ x (u x)⟫_ℝ ∂μ := by
  have := hv.completeSpace
  have h := hu.integral_inner_apply_eq_neg_integral_inner_apply
    ((φ.contDiff.of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv) hv hu4
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport) hv4
    ((φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv (𝕜 := ℝ))) hV
  simp only [real_inner_comm] at h ⊢
  linarith

/-- **Antisymmetry of the convective form for a bounded field.** For a divergence-free field
`u ∈ L^∞` on the whole space and fields `v, w ∈ L²` with weak derivatives `V, W ∈ L²`,
`∫ ⟪(u · ∇) v, w⟫ = -∫ ⟪v, (u · ∇) w⟫`. -/
theorem IsSolenoidalOn.integral_inner_apply_eq_neg_integral_inner_apply_of_memLp_top
    (hu : IsSolenoidalOn μ ⊤ u) (hv : HasWeakFDerivOn μ ⊤ v V) (hw : HasWeakFDerivOn μ ⊤ w W)
    (hu' : MemLp u ∞ μ) (hv2 : MemLp v 2 μ) (hw2 : MemLp w 2 μ) (hV : MemLp V 2 μ)
    (hW : MemLp W 2 μ) :
    ∫ x, ⟪V x (u x), w x⟫_ℝ ∂μ = -∫ x, ⟪v x, W x (u x)⟫_ℝ ∂μ := by
  have h22 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ + ∞⁻¹ = 1 := by
    rw [ENNReal.inv_top, add_zero, ENNReal.inv_two_add_inv_two]
  have h := (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hu)
    |>.integral_inner_apply_add_integral_inner_apply hv hw ENNReal.ofNat_ne_top h22 h22 hu' hv2
      hv2 hw2 hV hW (MemLp.zero' (ε := ℝ))
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h
  linarith

/-- **The convective form of a bounded field vanishes on a diagonal.** For a divergence-free field
`u ∈ L^∞` on the whole space and a field `v ∈ L²` with weak derivative `V ∈ L²`,
`∫ ⟪(u · ∇) v, v⟫ = 0`. -/
theorem IsSolenoidalOn.integral_inner_apply_self_eq_zero_of_memLp_top (hu : IsSolenoidalOn μ ⊤ u)
    (hv : HasWeakFDerivOn μ ⊤ v V) (hu' : MemLp u ∞ μ) (hv2 : MemLp v 2 μ) (hV : MemLp V 2 μ) :
    ∫ x, ⟪V x (u x), v x⟫_ℝ ∂μ = 0 := by
  have h := hu.integral_inner_apply_eq_neg_integral_inner_apply_of_memLp_top hv hv hu' hv2 hv2 hV hV
  simp only [real_inner_comm (v _) (V _ _)] at h ⊢
  linarith

/-- **The derivative of a rank-one operator.** If `f` and `g` are differentiable at `x`, then
`D(f ⊗ g) v = f ⊗ Dg v + Df v ⊗ g` at `x`, where `f ⊗ g = rankOne ℝ f g`. -/
theorem _root_.DifferentiableAt.fderiv_rankOne_apply {X G H : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : X → G} {g : X → H} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : X) :
    fderiv ℝ (fun y ↦ rankOne ℝ (f y) (g y)) x v =
      rankOne ℝ (f x) (fderiv ℝ g x v) + rankOne ℝ (fderiv ℝ f x v) (g x) := by
  rw [((rankOne ℝ : G →L[ℝ] H →L[ℝ] H →L[ℝ] G).hasFDerivAt_of_bilinear hf.hasFDerivAt
    hg.hasFDerivAt).fderiv]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The divergence of `u ⊗ u`.** If `u` is differentiable at `x`, then for every orthonormal
basis `b` the divergence `∑ₖ D(u ⊗ u)(bₖ) bₖ` of `u ⊗ u = rankOne ℝ u u` at `x` is
`(u · ∇) u + (div u) u`. -/
theorem _root_.DifferentiableAt.sum_fderiv_rankOne_self_apply {ι : Type*} [Fintype ι] {x : E}
    (hu : DifferentiableAt ℝ u x) (b : OrthonormalBasis ι ℝ E) :
    ∑ k, fderiv ℝ (fun y ↦ rankOne ℝ (u y) (u y)) x (b k) (b k) =
      fderiv ℝ u x (u x) + LinearMap.trace ℝ E (fderiv ℝ u x) • u x := by
  have htr : ∑ k, ⟪fderiv ℝ u x (b k), b k⟫_ℝ = LinearMap.trace ℝ E (fderiv ℝ u x) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
  calc ∑ k, fderiv ℝ (fun y ↦ rankOne ℝ (u y) (u y)) x (b k) (b k)
      = (∑ k, ⟪fderiv ℝ u x (b k), b k⟫_ℝ) • u x +
          fderiv ℝ u x (∑ k, ⟪b k, u x⟫_ℝ • b k) := by
        simp only [hu.fderiv_rankOne_apply hu, add_apply, rankOne_apply,
          Finset.sum_add_distrib, Finset.sum_smul, map_sum, map_smul, real_inner_comm (u x)]
    _ = fderiv ℝ u x (u x) + LinearMap.trace ℝ E (fderiv ℝ u x) • u x := by
        rw [htr, b.sum_repr', add_comm]

/-- **The divergence of the convective term.** For a divergence-free `C¹` field `u` on the whole
space, `div ((u · ∇) u) = tr ((∇u)²)` in the sense of distributions: for every test function `φ`,
`∫ ⟪∇φ, (u · ∇) u⟫ = -∫ φ tr ((∇u)²)`. With a pressure `p` solving `∇p = -∂ₜu - (u · ∇) u`
for a divergence-free `∂ₜu`, this is the pressure Poisson equation `-Δp = tr ((∇u)²)`. No
integrability of `u` is needed: `φ` has compact support. -/
theorem _root_.ContDiff.integral_inner_gradient_fderiv_apply_eq_neg_integral_mul_trace
    (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ u x) = 0) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ⟪∇ (φ : E → ℝ) x, fderiv ℝ u x (u x)⟫_ℝ ∂μ =
      -∫ x, (φ : E → ℝ) x * LinearMap.trace ℝ E (fderiv ℝ u x * fderiv ℝ u x : E →L[ℝ] E) ∂μ := by
  set f : E → ℝ := (φ : E → ℝ)
  have hf : ContDiff ℝ 1 f := φ.contDiff.of_le (by simp)
  -- A compactly supported `C¹` field is weakly differentiable with derivative in `L²`.
  have hW {v : E → E} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :=
    And.intro (hv.contDiffOn.hasWeakFDerivOn_fderiv : HasWeakFDerivOn μ ⊤ v (fderiv ℝ v)) <|
      And.intro (hv.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hvc)
        ((hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (μ := μ) (p := 2)
          (hvc.fderiv (𝕜 := ℝ)))
  -- `D(f u) = f ∇u + u ⊗ ∇f` vanishes off the support of `φ`.
  set U₁ : E → E →L[ℝ] E := fun x ↦ f x • fderiv ℝ u x + rankOne ℝ (u x) (∇ f x)
  have hderiv : fderiv ℝ (f • u) = U₁ := by
    funext x
    rw [((hf.differentiable one_ne_zero x).hasFDerivAt.smul
      (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    ext v
    simp [U₁, inner_gradient_left]
  have hU₁ (x : E) (hx : x ∉ tsupport f) : U₁ x = 0 := by
    simp [U₁, image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx]
  -- A cutoff `ψ` equal to `1` near the support of `φ` makes `ψ u` compactly supported.
  obtain ⟨ψ, hψ, -, hψ1, hψc, -⟩ :=
    φ.hasCompactSupport.isCompact.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
      (subset_univ _)
  have hψu (x : E) (hx : x ∈ tsupport f) : fderiv ℝ (ψ • u) x = fderiv ℝ u x :=
    Filter.EventuallyEq.fderiv_eq ((hψ1 x hx).mono fun y hy ↦ by simp [hy])
  obtain ⟨h₁, h₁₂, hD₁₂⟩ := hW (hf.smul hu) φ.hasCompactSupport.smul_right
  obtain ⟨h₂, h₂₂, hD₂₂⟩ := hW ((hψ.of_le (by simp)).smul hu) hψc.smul_right
  have key := h₁.integral_trace_comp_eq_integral_trace_mul_trace h₁₂ hD₁₂ h₂ h₂₂ hD₂₂
  -- Off the support of `φ` both integrands vanish, and on it `D(ψ u) = ∇u` is trace free.
  have hcomp (x : E) : LinearMap.trace ℝ E (U₁ x ∘L fderiv ℝ (ψ • u) x).toLinearMap =
      f x * LinearMap.trace ℝ E (fderiv ℝ u x * fderiv ℝ u x : E →L[ℝ] E) +
        ⟪∇ f x, fderiv ℝ u x (u x)⟫_ℝ := by
    by_cases hx : x ∈ tsupport f
    · rw [hψu x hx, ← trace_rankOne_mul]
      simp [U₁]
      rfl
    · simp [hU₁ x hx, image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx]
  have hmul (x : E) : LinearMap.trace ℝ E (U₁ x).toLinearMap *
      LinearMap.trace ℝ E (fderiv ℝ (ψ • u) x).toLinearMap = 0 := by
    by_cases hx : x ∈ tsupport f
    · rw [hψu x hx, hdiv x, mul_zero]
    · simp [hU₁ x hx]
  simp only [hderiv, hcomp, hmul, integral_zero] at key
  have hint₁ : Integrable (fun x ↦ ⟪∇ f x, fderiv ℝ u x (u x)⟫_ℝ) μ := by
    simpa using TestFunction.integrable_inner (((hu.continuous_fderiv one_ne_zero).clm_apply
      hu.continuous).locallyIntegrable.locallyIntegrableOn _) (TestFunction.gradientCLM φ)
  have hint₂ : Integrable (fun x ↦ f x *
      LinearMap.trace ℝ E (fderiv ℝ u x * fderiv ℝ u x : E →L[ℝ] E)) μ :=
    (φ.continuous.mul (continuous_trace.comp ((hu.continuous_fderiv one_ne_zero).mul
      (hu.continuous_fderiv one_ne_zero)))).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right
  rw [integral_add hint₂ hint₁] at key
  linarith

end TauCeti
