/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

/-!
# Harmonic replacement

Let `u ∈ H¹(Ω)`. Its **harmonic replacement** on `Ω` is the weak solution `w` of the Dirichlet
problem `Δw = 0` in `Ω`, `w = u` on `∂Ω`: the function `w ∈ H¹(Ω)` with `u - w ∈ H¹₀(Ω)` and
`∫_Ω ⟨∇w, ∇v⟩ = 0` for every `v ∈ H¹₀(Ω)`. Replacing a function by the solution of the frozen
problem with the same boundary values on each ball is the comparison step of Campanato's approach
to Schauder estimates. Two facts make it work:

* the replacement is harmonic (after modification on a null set), so the decay estimates of
  harmonic functions apply to it;
* the error `u - w` is controlled in energy by the equation `u` satisfies. If
  `∫_Ω ⟨∇u, ∇v⟩ = ⟪G, ∇v⟫_{L²}` for every `v ∈ H¹₀(Ω)`, for instance when `u` solves
  `-Δu = -div G` weakly, then `‖∇(u - w)‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)}`.

The energy estimate holds for every measurable, uniformly elliptic `a` with constants
`0 < λ ≤ Λ`, in the form `λ ‖∇(u - w)‖ ≤ ‖G‖` for any `w` with `u - w ∈ H¹₀(Ω)` and
`a(w, v) = 0` for every `v ∈ H¹₀(Ω)`, as is needed when the frozen problem has a constant
coefficient matrix other than the identity. Its proof is one line: test the equation for
`u - w ∈ H¹₀(Ω)` against itself and use ellipticity.

Harmonicity comes from Weyl's lemma. A function `w ∈ H¹(Ω)` with `∫_Ω ⟨∇w, ∇φ⟩ = 0` for every
test function `φ` on `Ω` is weakly harmonic, `∫ Δφ • w = -∫ ⟪∇φ, ∇w⟫ = 0`, so it agrees almost
everywhere on `Ω` with a harmonic function. Existence and uniqueness of the replacement on a
bounded domain are the Dirichlet problem with boundary values in `H¹(Ω)`,
`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sub_le`: the energy estimate
  `λ ‖∇(u - w)‖ ≤ ‖G‖` for the replacement relative to a general elliptic `a`.
* `TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sub_le_add`: the energy estimate
  `λ ‖∇(u - w)‖ ≤ ‖G‖ + L` when `a(u, v) = ⟪G, ∇v⟫ + ℓ v` with `|ℓ v| ≤ L ‖∇v‖`, as for an
  equation `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` with a scalar datum `f`.
* `TauCeti.PDE.UniformlyEllipticOn.norm_gradient_sub_le_of_sub_mem_w1p0Submodule`: stability of
  the replacement, `‖∇(w₁ - w)‖ ≤ (Λ/λ + 1) ‖∇(f - f₁)‖` for the replacements `w₁, w` of `f₁, f`.
* `UniformlyEllipticOn.lintegral_enorm_gradient_sq_le_of_forall_energyFormH1_eq_divergence`:
  the energy estimate `∫_Ω ‖∇u‖² ≤ ∫_Ω (‖F‖/λ)²` for the `H¹₀(Ω)` solution of
  `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`.
* `TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_two_le_of_mem_w1p0Submodule`: the same
  estimate `‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)} / λ` for `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`
  against test functions.
* `TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule`: the
  same estimate with `G ∈ Lᵖ(Ω)`, `p ≥ 2`, on `Ω` of finite measure:
  `‖∇u‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) λ⁻¹ ‖G‖_{Lᵖ(Ω)}`;
  `UniformlyEllipticOn.eLpNorm_gradient_two_le_toNNReal_mul_eLpNorm_of_mem_w1p0Submodule`
  states it with the finite factor as a nonnegative real.
* `TauCeti.PDE.UniformlyEllipticOn.lintegral_enorm_indicator_gradient_sq_le_of_mem_w1p0Submodule`:
  the same estimate, squared, as a lower integral of `‖1_Ω ∇u‖²` over the whole space.
* `TauCeti.PDE.exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero`: a function of `H¹(Ω)`
  that solves `Δw = 0` weakly agrees almost everywhere with a harmonic function.
* `TauCeti.PDE.W1p.exists_harmonicOnNhd_ae_eq_gradient`: so does its weak gradient, since the
  weak derivatives of a weakly harmonic function are weakly harmonic.
* `TauCeti.PDE.exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball`: **harmonic
  replacement** on a bounded domain, with its harmonic representative and the energy estimate.
* `TauCeti.PDE.UniformlyEllipticOn.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero`: the
  replacement relative to a general elliptic `a` on an open set contained in a ball.
* `UniformlyEllipticOn.exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le`,
  in the `TauCeti.PDE` namespace: the replacement relative to a general elliptic `a` on a ball
  inside `Ω`, for a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` on `Ω`, with its energy distance
  `∫_{B_r} ‖∇u - ∇w‖² ≤ λ⁻² ∫_{B_r} ‖G - c‖²`.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Section 5.3 (Schauder estimates by comparison with
  the frozen problem).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 6.2.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **The energy estimate for the replacement, with a further datum.** Let `a` be measurable and
uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ`, and let `u, w ∈ H¹(Ω)` have the same boundary
values, `u - w ∈ H¹₀(Ω)`, with `w` a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼw) = 0`, that is `a(w, v) = 0`
for every `v ∈ H¹₀(Ω)`. If `a(u, v) = ⟪G, ∇v⟫_{L²} + ℓ v` for every `v ∈ H¹₀(Ω)`, where
`G ∈ L²(Ω; ℝⁿ)` and `|ℓ v| ≤ L ‖∇v‖_{L²}` on `H¹₀(Ω)`, then `λ ‖∇(u - w)‖_{L²} ≤ ‖G‖_{L²} + L`.

For `u` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G`, the functional is `ℓ v = ⟪f, v⟫_{L²}`, and a Poincaré
inequality `‖v‖_{L²} ≤ P ‖∇v‖_{L²}` on `H¹₀(Ω)` gives `L = P ‖f‖_{L²}`. -/
theorem UniformlyEllipticOn.mul_norm_gradient_sub_le_add [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u w : W1p mu Omega 2}
    (huw : u - w ∈ w1p0Submodule mu Omega 2)
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) = 0)
    {G : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)} {ℓ : W1p0 mu Omega 2 → ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hℓ : ∀ v : W1p0 mu Omega 2, |ℓ v| ≤ L * ‖W1p.gradient (v : W1p mu Omega 2)‖)
    (hG : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ⟪G, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ + ℓ v) :
    lam * ‖W1p.gradient (u - w)‖ ≤ ‖G‖ + L := by
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    h.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi => h.upper_bound hx eta xi) (fun _ _ => by simp) (fun _ _ => by simp)
  have hd : u - w ∈ W1p0 mu Omega 2 := (ClosedSubmodule.mem_toSubmodule_iff _ _).2 huw
  -- Test the equation for `u - w` against `u - w` itself.
  have henergy : energyFormH1 a 0 0 (u - w) (u - w) =
      ⟪G, W1p.gradient (u - w)⟫_ℝ + ℓ ⟨u - w, hd⟩ := by
    rw [energyFormH1_sub_left hcoeff]
    have hu := hG ⟨u - w, hd⟩
    have hw := hw ⟨u - w, hd⟩
    simp only at hu hw
    rw [hu, hw, sub_zero]
  -- Ellipticity bounds the left side below by `λ ‖∇(u - w)‖²`, Cauchy–Schwarz and the bound on
  -- `ℓ` the right side above by `(‖G‖ + L) ‖∇(u - w)‖`.
  have hlower := mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0)
    (gamma := 0) h ha aestronglyMeasurable_const (fun _ _ => rfl) (fun _ _ => by simp)
    (fun _ _ => le_rfl) (u - w)
  rw [henergy] at hlower
  have hCS := (real_inner_le_norm G (W1p.gradient (u - w))).trans_eq (mul_comm _ _)
  have hℓd := (le_abs_self _).trans (hℓ ⟨u - w, hd⟩)
  simp only at hℓd
  rcases (norm_nonneg (W1p.gradient (u - w))).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    positivity
  · exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- **The energy estimate for the replacement.** Let `a` be measurable and uniformly elliptic on
`Ω` with constants `0 < λ ≤ Λ`, and let `u, w ∈ H¹(Ω)` have the same boundary values,
`u - w ∈ H¹₀(Ω)`, with `w` a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼw) = 0`, that is `a(w, v) = 0` for
every `v ∈ H¹₀(Ω)`. If the functional `v ↦ a(u, v)` on `H¹₀(Ω)` is represented by a field
`G ∈ L²(Ω; ℝⁿ)` as `a(u, v) = ⟪G, ∇v⟫_{L²}`, then `λ ‖∇(u - w)‖_{L²} ≤ ‖G‖_{L²}`. -/
theorem UniformlyEllipticOn.mul_norm_gradient_sub_le [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u w : W1p mu Omega 2}
    (huw : u - w ∈ w1p0Submodule mu Omega 2)
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) = 0)
    {G : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega)}
    (hG : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 u (v : W1p mu Omega 2) = ⟪G, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ) :
    lam * ‖W1p.gradient (u - w)‖ ≤ ‖G‖ := by
  simpa using h.mul_norm_gradient_sub_le_add ha huw hw le_rfl (ℓ := 0)
    (fun _ => by simp) fun v => by simpa using hG v

/-- **Stability of the replacement.** Let `a` be measurable and uniformly elliptic on `Ω` with
constants `0 < λ ≤ Λ`, and let `w₁, w ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼ·) = 0` weakly, with the
boundary values of `f₁` and `f`: `f₁ - w₁, f - w ∈ H¹₀(Ω)`. Then
`‖∇(w₁ - w)‖ ≤ (Λ/λ + 1) ‖∇(f - f₁)‖` in `L²(Ω)`: `w₁ + (f - f₁)` has the boundary values of `w`
and solves the equation with the bounded functional `a(f - f₁, ·)`. -/
theorem UniformlyEllipticOn.norm_gradient_sub_le_of_sub_mem_w1p0Submodule [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ham : AEStronglyMeasurable a (mu.restrict Omega))
    {f₁ f w₁ w : W1p mu Omega 2} (hw₁f : f₁ - w₁ ∈ w1p0Submodule mu Omega 2)
    (hw₁ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w₁ (v : W1p mu Omega 2) = 0)
    (hwf : f - w ∈ w1p0Submodule mu Omega 2)
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) = 0) :
    ‖W1p.gradient (w₁ - w)‖ ≤ (Lam / lam + 1) * ‖W1p.gradient (f - f₁)‖ := by
  have hlam := hA.pos
  have hLam := hA.upper_nonneg
  have hcoeff := memLp_energyIntegrand_zero_zero_of_norm_le hLam ham
    fun x hx => hA.opNorm_matrixBilinearForm_le hx
  have hmem : (w₁ + (f - f₁)) - w ∈ w1p0Submodule mu Omega 2 := by
    rw [show (w₁ + (f - f₁)) - w = -(f₁ - w₁) + (f - w) by abel,
      ← ClosedSubmodule.mem_toSubmodule_iff]
    exact add_mem (neg_mem ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw₁f))
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hwf)
  have hest := hA.mul_norm_gradient_sub_le_add ham hmem hw (G := 0)
    (ℓ := fun v => energyFormH1 a 0 0 (f - f₁) (v : W1p mu Omega 2))
    (L := Lam * ‖W1p.gradient (f - f₁)‖) (by positivity)
    (fun v => (abs_energyFormH1_zero_zero_le_of_bounds hLam
      ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx => hA.upper_bound hx) (f - f₁)
      (v : W1p mu Omega 2)).trans_eq (mul_assoc _ _ _).symm)
    (fun v => by rw [energyFormH1_add_left hcoeff, hw₁ v, inner_zero_left, zero_add])
  rw [norm_zero, zero_add] at hest
  have h1 : ‖W1p.gradient (w₁ - w)‖ ≤
      ‖W1p.gradient ((w₁ + (f - f₁)) - w)‖ + ‖W1p.gradient (f - f₁)‖ := by
    rw [show w₁ - w = ((w₁ + (f - f₁)) - w) - (f - f₁) by abel, map_sub W1p.gradient]
    exact norm_sub_le _ _
  have h2 : ‖W1p.gradient ((w₁ + (f - f₁)) - w)‖ ≤ Lam / lam * ‖W1p.gradient (f - f₁)‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam, mul_comm]
    exact hest
  linarith

/-- **The energy estimate for a divergence datum.** Let `a` be measurable and uniformly elliptic on
`Ω` with constants `0 < λ ≤ Λ`, let `F ∈ L²(Ω; ℝⁿ)`, and let `u ∈ H¹₀(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, that is `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. Then
`∫_Ω ‖∇u‖² ≤ ∫_Ω (‖F‖/λ)²`. This is the case `w = 0`, `G = -F` of
`TauCeti.PDE.UniformlyEllipticOn.mul_norm_gradient_sub_le`, written with lower integrals. -/
theorem UniformlyEllipticOn.lintegral_enorm_gradient_sq_le_of_forall_energyFormH1_eq_divergence
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F 2 (mu.restrict Omega)) {u : W1p0 mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ∫⁻ x in Omega, ‖W1p.gradient (u : W1p mu Omega 2) x‖ₑ ^ (2 : ℝ) ∂mu ≤
      ∫⁻ x in Omega, (‖F x‖ₑ / ENNReal.ofReal lam) ^ (2 : ℝ) ∂mu := by
  set g := W1p.gradient (u : W1p mu Omega 2)
  have hlam := h.pos
  have hle : lam * ‖g‖ ≤ ‖hF.toLp F‖ := by
    simpa [g] using h.mul_norm_gradient_sub_le ha (w := 0) (by simp)
      (fun v => energyFormH1_zero_left _ _ _ _) (G := -hF.toLp F) fun v => by
        rw [hu v, inner_neg_left, L2.inner_def]
        exact congrArg Neg.neg
          (integral_congr_ae (hF.coeFn_toLp.mono fun x hx => by simp only [hx]))
  have hsq : ∀ {f : EuclideanSpace ℝ ι → ENNReal}, AEMeasurable f (mu.restrict Omega) →
      ∫⁻ x in Omega, f x ^ (2 : ℝ) ∂mu = eLpNorm f 2 (mu.restrict Omega) ^ (2 : ℝ) := fun hf => by
    simpa using (eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hf).symm
  rw [hsq (Lp.aestronglyMeasurable g).eNorm, hsq (hF.aestronglyMeasurable.eNorm.div_const _)]
  gcongr
  -- Both `L²` norms are those of `g` and of `F / λ`.
  rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable g), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g),
    ← Lp.norm_def]
  calc ENNReal.ofReal ‖g‖ ≤ ENNReal.ofReal (‖hF.toLp F‖ / lam) :=
        ENNReal.ofReal_le_ofReal ((le_div_iff₀ hlam).2 (by linarith))
    _ = eLpNorm (fun x => ‖F x‖ₑ / ENNReal.ofReal lam) 2 (mu.restrict Omega) := by
        rw [ENNReal.ofReal_div_of_pos hlam, Lp.norm_toLp, ENNReal.ofReal_toReal hF.eLpNorm_ne_top,
          eLpNorm_enorm_div_const two_ne_zero hF.aestronglyMeasurable]

/-- **The energy estimate for a divergence datum, tested against test functions.** Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, and let `G ∈ L²(Ω; ℝⁿ)`. Every
`u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`, satisfies
`‖∇u‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)} / λ`. -/
theorem UniformlyEllipticOn.eLpNorm_gradient_two_le_of_mem_w1p0Submodule [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {u : W1p mu Omega 2}
    {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    (hG : MemLp G 2 (mu.restrict Omega)) :
    eLpNorm (W1p.gradient u) 2 (mu.restrict Omega) ≤
      eLpNorm G 2 (mu.restrict Omega) / ENNReal.ofReal lam := by
  -- The weak equation holds against all of `H¹₀(Ω)`.
  have hueq (v : W1p0 mu Omega 2) : energyFormH1 a 0 0 (⟨u, hu0⟩ : W1p0 mu Omega 2)
      (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪(-G) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    have h' := forall_energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_neg_inner le_rfl
      (memLp_energyIntegrand_zero_zero_of_norm_le h.upper_nonneg ha
        fun x hx => h.opNorm_matrixBilinearForm_le hx)
      (u := u) (G := G) (f := 0) (fun φ => by simp [hu φ]) (c := 0)
      (by simp only [sub_zero]; exact hG) MemLp.zero v
    rw [W1p.restrictL_self] at h'
    simpa using h'
  have hE := h.lintegral_enorm_gradient_sq_le_of_forall_energyFormH1_eq_divergence ha hG.neg hueq
  have hsq : ∀ {f : EuclideanSpace ℝ ι → ENNReal}, AEMeasurable f (mu.restrict Omega) →
      ∫⁻ x in Omega, f x ^ (2 : ℝ) ∂mu = eLpNorm f 2 (mu.restrict Omega) ^ (2 : ℝ) := fun hf => by
    simpa using (eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hf).symm
  rwa [hsq (Lp.aestronglyMeasurable _).eNorm, hsq (hG.neg.aestronglyMeasurable.eNorm.div_const _),
    ENNReal.rpow_le_rpow_iff two_pos, eLpNorm_eNorm _ (Lp.aestronglyMeasurable _),
    eLpNorm_enorm_div_const two_ne_zero hG.neg.aestronglyMeasurable, eLpNorm_neg] at hE

/-- **The energy estimate with an `Lᵖ` datum.** On `Ω` of finite measure, with `a` uniformly
elliptic with lower constant `λ` on `Ω` and `2 ≤ p`, every `u ∈ H¹₀(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test
function `φ`, with `G ∈ Lᵖ(Ω)`, satisfies `‖∇u‖_{L²(Ω)} ≤ |Ω|^(1/2 - 1/p) λ⁻¹ ‖G‖_{Lᵖ(Ω)}`. -/
theorem UniformlyEllipticOn.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ⊤)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    {p : ENNReal} (hp : 2 ≤ p) (hG : MemLp G p (mu.restrict Omega)) :
    eLpNorm (W1p.gradient u) 2 (mu.restrict Omega) ≤
      mu Omega ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹ * eLpNorm G p (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega
  calc eLpNorm (W1p.gradient u) 2 (mu.restrict Omega)
      ≤ eLpNorm G 2 (mu.restrict Omega) / ENNReal.ofReal lam :=
        h.eLpNorm_gradient_two_le_of_mem_w1p0Submodule ha hu0 hu (hG.mono_exponent hp)
    _ ≤ eLpNorm G p (mu.restrict Omega) * mu Omega ^ (2⁻¹ - p.toReal⁻¹) / ENNReal.ofReal lam := by
        gcongr
        simpa [Measure.restrict_apply_univ, one_div] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := mu.restrict Omega) hp
            hG.aestronglyMeasurable
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **The energy estimate with an `Lᵖ` datum and a finite factor.** The factor
`|Ω|^(1/2 - 1/p) λ⁻¹` of
`TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule` is
finite, so the estimate holds with the nonnegative real `(|Ω|^(1/2 - 1/p) λ⁻¹).toNNReal`, which
depends only on `|Ω|`, `p` and `λ`, not on `a`, `u` or `G`. -/
theorem UniformlyEllipticOn.eLpNorm_gradient_two_le_toNNReal_mul_eLpNorm_of_mem_w1p0Submodule
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ⊤)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    {p : ENNReal} (hp : 2 ≤ p) (hG : MemLp G p (mu.restrict Omega)) :
    eLpNorm (W1p.gradient u) 2 (mu.restrict Omega) ≤
      ((mu Omega ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹).toNNReal : ENNReal) *
        eLpNorm G p (mu.restrict Omega) := by
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top
    (by simpa using ENNReal.rpow_inv_sub_inv_ne_top hOmega two_ne_zero hp)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne'))]
  exact h.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule ha hOmega hu0 hu hp hG

/-- **The energy estimate with an `Lᵖ` datum, in integral form.** The estimate of
`TauCeti.PDE.UniformlyEllipticOn.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule`,
squared and written as a lower integral over the whole space of the gradient extended by zero
outside `Ω`: `∫ ‖1_Ω ∇u‖² ≤ (|Ω|^(1/2 - 1/p) λ⁻¹ ‖G‖_{Lᵖ(Ω)})²`. -/
theorem UniformlyEllipticOn.lintegral_enorm_indicator_gradient_sq_le_of_mem_w1p0Submodule
    [DecidableEq ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (hOmega : mu Omega ≠ ⊤)
    {u : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu)
    {p : ENNReal} (hp : 2 ≤ p) (hG : MemLp G p (mu.restrict Omega)) :
    ∫⁻ x, ‖(Omega : Set (EuclideanSpace ℝ ι)).indicator (W1p.gradient u) x‖ₑ ^ (2 : ℝ) ∂mu ≤
      (mu Omega ^ (2⁻¹ - p.toReal⁻¹) * (ENNReal.ofReal lam)⁻¹ *
        eLpNorm G p (mu.restrict Omega)) ^ (2 : ℝ) := by
  have hest := h.eLpNorm_gradient_two_le_mul_eLpNorm_of_mem_w1p0Submodule ha hOmega hu0 hu hp hG
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _),
    ENNReal.toReal_ofNat] at hest
  simp_rw [eNorm_indicator_rpow _ _ two_pos]
  rw [lintegral_indicator Omega.isOpen.measurableSet, lintegral_rpow_eNorm_eq_rpow_eLpNorm' two_pos]
  gcongr

/-- **Weakly harmonic Sobolev functions are harmonic.** If `w ∈ H¹(Ω)` solves `Δw = 0` weakly,
in the sense that `∫_Ω ⟨∇w, ∇φ⟩ = 0` for every test function `φ` on `Ω`, then `w` agrees almost
everywhere on `Ω` with a function harmonic on `Ω`. No boundary condition on `w` and no regularity
of `Ω` is assumed. -/
theorem exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero [DecidableEq ι]
    {w : W1p mu Omega 2} (hw : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (fun _ => 1) 0 0 w (W1p.ofTestFunctionₗ mu Omega 2 φ) = 0) :
    ∃ h : EuclideanSpace ℝ ι → ℝ, HarmonicOnNhd h Omega ∧
      (W1p.value w : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega] h :=
  WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq ((weaklyHarmonicOn_iff).2
    ⟨(W1p.hasWeakFDerivOn w).locallyIntegrableOn, fun φ =>
      neg_eq_zero.1 ((energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul
        .rfl φ).symm.trans (hw φ))⟩)

/-- **The weak gradient of a weakly harmonic Sobolev function is harmonic.** If the value of
`w ∈ W^{1,p}(Ω)` is weakly harmonic on `Ω`, then the weak gradient of `w` agrees almost
everywhere on `Ω` with a function `Ω → ℝⁿ` harmonic on `Ω`. -/
theorem W1p.exists_harmonicOnNhd_ae_eq_gradient {p : ENNReal} [Fact (1 ≤ p)]
    {w : W1p mu Omega p} (hw : WeaklyHarmonicOn mu Omega (W1p.value w)) :
    ∃ H : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, HarmonicOnNhd H Omega ∧
      (W1p.gradient w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =ᵐ[mu.restrict Omega] H := by
  obtain ⟨H, hH, hgrad⟩ :=
    ((W1p.hasWeakFDerivOn w).weaklyHarmonicOn hw).exists_harmonicOnNhd_ae_eq
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
  refine ⟨fun x => e.symm (H x), hH.comp_CLM e.symm.toContinuousLinearMap, ?_⟩
  filter_upwards [hgrad] with x hx
  apply e.injective
  rw [e.apply_symm_apply]
  have hRiesz : e (W1p.gradient w x) = innerSL ℝ (W1p.gradient w x) := by
    ext v
    simp only [e, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  rw [hRiesz]
  exact hx

/-- **The replacement on a bounded open set.** Let `a` be measurable and uniformly elliptic on an
open set `Ω ⊆ ℝ^{n+1}` contained in a ball. Every `u ∈ H¹(Ω)` has a replacement: a `w ∈ H¹(Ω)` with
the boundary values of `u`, `u - w ∈ H¹₀(Ω)`, solving `-∂ᵢ(aⁱʲ ∂ⱼw) = 0` weakly on `Ω`, that is
`a(w, v) = 0` for every `v ∈ H¹₀(Ω)`. This lemma asserts only existence; uniqueness is part of
`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`. -/
theorem UniformlyEllipticOn.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (hA : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R) (u : W1p volume Omega 2) :
    ∃ w : W1p volume Omega 2, u - w ∈ w1p0Submodule volume Omega 2 ∧
      ∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 w (v : W1p volume Omega 2) = 0 := by
  obtain ⟨w, ⟨hwu, hw⟩, -⟩ :=
    UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball
      (b := 0) (c := 0) hA ha aestronglyMeasurable_const aestronglyMeasurable_const (beta := 0)
      (fun _ _ => by simp) (gamma := 0) (fun _ _ => by simp) (fun _ _ => le_rfl) hball
      (by simpa using hA.pos) 0 u
  refine ⟨w, ?_, fun v => by rw [hw v, zero_apply]⟩
  have h := (ClosedSubmodule.mem_toSubmodule_iff (w - u) (w1p0Submodule volume Omega 2)).2 hwu
  exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1 (sub_mem_comm_iff.1 h)

/-- **Harmonic replacement.** Let `Ω ⊆ ℝ^{n+1}` be an open set contained in a ball, and let
`u ∈ H¹(Ω)`. There is `w ∈ H¹(Ω)` with the same boundary values, `u - w ∈ H¹₀(Ω)`, solving
`Δw = 0` weakly, `∫_Ω ⟨∇w, ∇v⟩ = 0` for every `v ∈ H¹₀(Ω)`, such that:

* `w` agrees almost everywhere on `Ω` with a function harmonic on `Ω`;
* if `∫_Ω ⟨∇u, ∇v⟩ = ⟪G, ∇v⟫_{L²}` for every `v ∈ H¹₀(Ω)`, then
  `‖∇(u - w)‖_{L²(Ω)} ≤ ‖G‖_{L²(Ω)}`.

The replacement is unique, by
`UniformlyEllipticOn.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball`. -/
theorem exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    (u : W1p volume Omega 2) :
    ∃ w : W1p volume Omega 2, u - w ∈ w1p0Submodule volume Omega 2 ∧
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ => 1) 0 0 w (v : W1p volume Omega 2) = 0) ∧
      (∃ h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HarmonicOnNhd h Omega ∧
        (W1p.value w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] h) ∧
      ∀ G : Lp (EuclideanSpace ℝ (Fin (n + 1))) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))),
        (∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ => 1) 0 0 u (v : W1p volume Omega 2) =
          ⟪G, W1p.gradient (v : W1p volume Omega 2)⟫_ℝ) →
        ‖W1p.gradient (u - w)‖ ≤ ‖G‖ := by
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin (n + 1))
    (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  obtain ⟨w, hsub, hw0⟩ :=
    h1.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero aestronglyMeasurable_const hball u
  refine ⟨w, hsub, hw0,
    exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero fun φ =>
      hw0 ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, fun G hG => ?_⟩
  simpa using h1.mul_norm_gradient_sub_le aestronglyMeasurable_const hsub hw0 hG

/-- **The replacement on a ball, with its energy distance.** Let `a` be measurable and uniformly
elliptic with constants `0 < λ ≤ Λ` on a ball `B_r = ball x₀ r` contained in an open set
`Ω ⊆ ℝ^{n+1}`, and let `u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly on `Ω`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`. For every constant vector `c` with
`G - c` square integrable on `B_r`, there is `w ∈ H¹(B_r)` solving `-∂ᵢ(aⁱʲ ∂ⱼw) = 0` weakly on
`B_r`, that is `a(w, v) = 0` for every `v ∈ H¹₀(B_r)`, with

`∫_{B_r} ‖∇u - ∇w‖² ≤ λ⁻² ∫_{B_r} ‖G - c‖²`.

The proof constructs `w` as the solution of the Dirichlet problem on `B_r` with the boundary
values of `u`, but the statement records only the equation and the energy bound; for a constant
matrix `a` this is the frozen problem of Campanato's method. -/
theorem UniformlyEllipticOn.exists_forall_energyFormH1_eq_zero_setIntegral_norm_gradient_sub_sq_le
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r lam Lam : ℝ}
    (hA : UniformlyEllipticOn (ball x₀ r) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ r))) {u : W1p volume Omega 2}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    (hball : ball x₀ r ⊆ Omega) {c : EuclideanSpace ℝ (Fin (n + 1))}
    (hGc : MemLp (fun x => G x - c) 2 (volume.restrict (ball x₀ r))) :
    ∃ w : W1p volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      (∀ v : W1p0 volume (⟨ball x₀ r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
        energyFormH1 a 0 0 w (v : W1p volume _ 2) = 0) ∧
      ∫ x in ball x₀ r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2 ≤
        (∫ x in ball x₀ r, ‖G x - c‖ ^ 2) / lam ^ 2 := by
  set B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hlam : 0 < lam := hA.pos
  -- The replacement `w` of `u` on `B_r`: the solution of the Dirichlet problem with the boundary
  -- values of `u`.
  obtain ⟨w, huw, hw0⟩ :=
    UniformlyEllipticOn.exists_sub_mem_w1p0Submodule_forall_energyFormH1_eq_zero
      (Omega := B) hA ha subset_rfl (W1p.restrictL hB u)
  -- The energy distance between `u` and `w` is controlled by `G - c`.
  have hAB : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam := hA
  have hGcB : MemLp (fun x => G x - c) 2
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) := hGc
  have hrep : ∀ v : W1p0 volume B 2,
      energyFormH1 a 0 0 (W1p.restrictL hB u) (v : W1p volume B 2) =
        ⟪hGcB.toLp, W1p.gradient (v : W1p volume B 2)⟫_ℝ :=
    forall_energyFormH1_restrictL_eq_inner hB
      (memLp_energyIntegrand_zero_zero_of_norm_le hA.upper_nonneg ha
        fun x hx => hA.opNorm_matrixBilinearForm_le hx) hu hGcB
  have hest : lam * ‖W1p.gradient (W1p.restrictL hB u - w)‖ ≤ ‖hGcB.toLp‖ :=
    hAB.mul_norm_gradient_sub_le ha huw hw0 hrep
  have hGn : ‖hGcB.toLp‖ ^ 2 = ∫ x in ball x₀ r, ‖G x - c‖ ^ 2 := hGcB.norm_toLp_sq
  refine ⟨w, hw0, ?_⟩
  calc ∫ x in ball x₀ r, ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2
      = ‖W1p.gradient (W1p.restrictL hB u - w)‖ ^ 2 :=
        W1p.setIntegral_norm_gradient_sub_sq_eq hB u w
    _ ≤ _ := by
        rw [← hGn, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
        exact pow_le_pow_left₀ (by positivity) hest 2

end PDE

end TauCeti
