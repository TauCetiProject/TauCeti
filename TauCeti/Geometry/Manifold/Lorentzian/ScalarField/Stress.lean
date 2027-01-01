/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence.VectorField
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.StressForm
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The stress–energy tensor of a scalar field with a potential

Let `g` be a metric on `M`, `φ : M → ℝ` a scalar field and `V : ℝ → ℝ` a potential. The
*stress–energy tensor* of `φ` is the symmetric tensor

`T_V(φ) = dφ ⊗ dφ - (½ g⁻¹(dφ, dφ) + V(φ)) g`,

where `g⁻¹(dφ, dφ) = g(grad φ, grad φ)`. In dimension `d` its trace is
`(1 - d/2) g⁻¹(dφ, dφ) - d V(φ)`, and its divergence for the Levi-Civita connection is
`(∇^μ ∇_μ φ - V'(φ)) dφ`. So it is divergence free when `φ` solves the wave equation
`∇^μ ∇_μ φ = V'(φ)`. Everything except positivity holds for nondegenerate metrics of any signature.

For a Lorentzian metric and a point where `V(φ) ≥ 0`, this is the energy–momentum form
`LinearMap.BilinForm.stressForm` with mass term `√(2 V(φ))`, so it satisfies the dominant energy
condition. At a unit timelike vector `ν`, with `π = dφ(ν)`, the normal–normal and normal–tangential
components are `½ (π² + |dΨ|²) + V(Ψ)` and `π dΨ`, where `Ψ` is the restriction of `φ` to a
hypersurface with unit normal `ν`. These are the energy and momentum densities of the constraint
equations.

## Main definitions and results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `scalarFieldStress`: the stress–energy tensor.
* `traceOf_scalarFieldStress`: its trace.
* `scalarFieldStress_const_smul`: its scaling under `φ ↦ c φ`.
* `IsLeviCivitaConnection.divergenceBilinearTensor_scalarFieldStress`: its divergence.
* `toBilinForm_scalarFieldStress_eq_stressForm`: comparison with `LinearMap.BilinForm.stressForm`.
* `scalarFieldStress_apply_normal_self`, `scalarFieldStress_apply_normal_mfderiv`: the energy and
  momentum densities induced on a hypersurface.

In the namespace `TauCeti.Manifold.LorentzianMetric`:

* `scalarFieldStress_nonneg`: the dominant energy condition for `V(φ) ≥ 0`.

## References

* S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge
  University Press, 1973, §4.3 (the dominant energy condition).
-/

public section

open Bundle Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k) (V : ℝ → ℝ) (φ : M → ℝ) (x : M)

/-- The **stress–energy tensor of a scalar field** `φ` with potential `V`,
`T = dφ ⊗ dφ - (½ g⁻¹(dφ, dφ) + V(φ)) g`, where `g⁻¹(dφ, dφ) = g(grad φ, grad φ)`. -/
def scalarFieldStress : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (mvfderiv I φ x).smulRight (mvfderiv I φ x) -
    ((1 / 2 : ℝ) * g x (g.gradient φ x) (g.gradient φ x) + V (φ x)) • g x

/-- The defining formula of the stress–energy tensor of a scalar field. -/
theorem scalarFieldStress_def :
    g.scalarFieldStress V φ x = (mvfderiv I φ x).smulRight (mvfderiv I φ x) -
      ((1 / 2 : ℝ) * g x (g.gradient φ x) (g.gradient φ x) + V (φ x)) • g x := (rfl)

@[simp]
theorem scalarFieldStress_apply (v w : TangentSpace I x) :
    g.scalarFieldStress V φ x v w = mvfderiv I φ x v * mvfderiv I φ x w -
      ((1 / 2 : ℝ) * g x (g.gradient φ x) (g.gradient φ x) + V (φ x)) * g x v w := (rfl)

/-- The stress–energy tensor of a scalar field is symmetric. -/
theorem scalarFieldStress_apply_comm (v w : TangentSpace I x) :
    g.scalarFieldStress V φ x v w = g.scalarFieldStress V φ x w v := by
  rw [scalarFieldStress_apply, scalarFieldStress_apply, g.apply_comm x v w,
    mul_comm (mvfderiv I φ x v)]

/-- The stress–energy tensor of a constant scalar field `a` is `-V(a) g`. -/
@[simp]
theorem scalarFieldStress_const (a : ℝ) : g.scalarFieldStress V (fun _ ↦ a) x = -V a • g x := by
  have h : mvfderiv I (fun _ : M ↦ a) x = 0 := mvfderiv_const a
  ext v w
  simp [h]

/-- Adding a constant `c` to the potential subtracts `c g` from the stress–energy tensor. So a
constant potential acts as a cosmological constant. -/
theorem scalarFieldStress_add_const_potential (c : ℝ) :
    g.scalarFieldStress (fun s ↦ V s + c) φ x = g.scalarFieldStress V φ x - c • g x := by
  ext v w
  simp only [scalarFieldStress_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- The stress–energy tensor of `c φ` with the rescaled potential `s ↦ c² V(s / c)` is `c²` times
that of `φ` with potential `V`. -/
theorem scalarFieldStress_const_smul (c : ℝ) :
    g.scalarFieldStress (fun s ↦ c ^ 2 * V (s / c)) (c • φ) x =
      c ^ 2 • g.scalarFieldStress V φ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h : mvfderiv I (0 : M → ℝ) x = 0 := mvfderiv_const 0
    ext v w
    simp [h]
  ext v w
  simp only [scalarFieldStress_apply, gradient_const_smul, _root_.mvfderiv_const_smul, map_smul,
    smul_apply, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hc]
  ring

/-- In dimension `d` the trace of the stress–energy tensor of a scalar field is
`(1 - d / 2) g⁻¹(dφ, dφ) - d V(φ)`. -/
theorem traceOf_scalarFieldStress :
    (g x).toBilinForm.traceOf (g.nondegenerate x) (g.scalarFieldStress V φ x).toBilinForm =
      (1 - finrank ℝ E / 2) * g x (g.gradient φ x) (g.gradient φ x) -
        finrank ℝ E * V (φ x) := by
  have h₁ : (g x).toBilinForm.traceOf (g.nondegenerate x)
      (LinearMap.BilinForm.linMulLin (mvfderiv I φ x).toLinearMap (mvfderiv I φ x).toLinearMap) =
        g x (g.gradient φ x) (g.gradient φ x) := by
    rw [(g x).toBilinForm.traceOf_eq_trace (g.nondegenerate x)
      (S := (mvfderiv I φ x).toLinearMap.smulRight (g.gradient φ x)) fun v w ↦ by simp]
    simp
  have h₂ : (g.scalarFieldStress V φ x).toBilinForm =
      LinearMap.BilinForm.linMulLin (mvfderiv I φ x).toLinearMap (mvfderiv I φ x).toLinearMap -
        ((1 / 2 : ℝ) * g x (g.gradient φ x) (g.gradient φ x) + V (φ x)) •
          (g x).toBilinForm := by
    ext v w
    simp
  rw [h₂, LinearMap.BilinForm.traceOf_sub, h₁, map_smul, LinearMap.BilinForm.traceOf_self,
    TauCeti.finrank_tangentSpace, smul_eq_mul]
  ring

/-- Where `2 V(φ) = s²`, the stress–energy tensor of a scalar field is the energy–momentum form
`LinearMap.BilinForm.stressForm` of the gradient with mass term `s`. -/
theorem toBilinForm_scalarFieldStress_eq_stressForm {s : ℝ} (hs : 2 * V (φ x) = s ^ 2) :
    (g.scalarFieldStress V φ x).toBilinForm =
      (g x).toBilinForm.stressForm (g.gradient φ x) s := by
  ext v w
  simp only [ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.stressForm_apply,
    scalarFieldStress_apply, ← hs, apply_gradient_left]
  ring

/-! ### The divergence -/

variable {g V φ x} {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **The divergence of the stress–energy tensor of a scalar field**: for the Levi-Civita
connection, `∇^μ T_μν = (∇^μ ∇_μ φ - V'(φ)) ∂_ν φ`. -/
theorem IsLeviCivitaConnection.divergenceBilinearTensor_scalarFieldStress
    (h : g.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hV : DifferentiableAt ℝ V (φ x)) :
    g.divergenceBilinearTensor cov (g.scalarFieldStress V φ) x =
      (g.laplacian cov φ x - deriv V (φ x)) • mvfderiv I φ x := by
  have hk0 : k ≠ 0 := (one_pos.trans_le hk).ne'
  have hφ' : MDiffAt φ x := hφ.mdifferentiableAt two_ne_zero
  have hG := g.mdifferentiableAt_gradient hk hφ
  have hflat (y : M) : mvfderiv I φ y = g y (g.gradient φ y) := by
    ext w
    rw [apply_gradient_left]
  have hN : MDiffAt (fun y ↦ (1 / 2 : ℝ) * g y (g.gradient φ y) (g.gradient φ y)) x :=
    (g.mdifferentiableAt_apply hk0 hG hG).const_smul (1 / 2 : ℝ)
  have hVφ : MDiffAt (fun y ↦ V (φ y)) x := hV.mdifferentiableAt.comp x hφ'
  have hdV : mvfderiv I (fun y ↦ V (φ y)) x = deriv V (φ x) • mvfderiv I φ x :=
    mvfderiv_scalar_comp hφ' hV
  have hf : MDiffAt
      (fun y ↦ (1 / 2 : ℝ) * g y (g.gradient φ y) (g.gradient φ y) + V (φ y)) x := hN.add hVφ
  have hb := mdifferentiableAt_smulRight_apply (g := g) hk0 hG hG
  simp only [← hflat] at hb
  have hT : g.scalarFieldStress V φ = fun y ↦ (mvfderiv I φ y).smulRight (mvfderiv I φ y) -
      ((1 / 2 : ℝ) * g y (g.gradient φ y) (g.gradient φ y) + V (φ y)) • g y :=
    funext (g.scalarFieldStress_def V φ)
  rw [hT, h.isMetricCompatible.divergenceBilinearTensor_sub_smul hk0 hf hb,
    h.divergenceBilinearTensor_mvfderiv_smulRight hk hφ, mvfderiv_fun_add hN hVφ, hdV, sub_smul]
  abel

/-! ### The energy and momentum densities on a hypersurface -/

section Hypersurface

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S] {l : ℕ∞ω}
  {γ : ContMDiffNondegenerateMetric (I := J) (M := S) l} {F : S → M} {y : S}
  {ν : TangentSpace I (F y)}

/-- The square of the gradient of `φ` along a hypersurface `F : S → M` with unit timelike normal
`ν` and induced metric `γ` is `g⁻¹(dφ, dφ) = -dφ(ν)² + γ⁻¹(dΨ, dΨ)`, where `Ψ = φ ∘ F`. -/
theorem apply_gradient_self_eq_of_normal (hφ : MDiffAt φ (F y))
    (hγ : ∀ v w : TangentSpace J y, γ y v w = g (F y) (mfderiv J I F y v) (mfderiv J I F y w))
    (hν : g (F y) ν ν = -1)
    (horth : (g (F y)).toBilinForm.orthogonal (Submodule.span ℝ {ν}) = (mfderiv J I F y).range) :
    g (F y) (g.gradient φ (F y)) (g.gradient φ (F y)) =
      -mvfderiv I φ (F y) ν ^ 2 + γ y (γ.gradient (φ ∘ F) y) (γ.gradient (φ ∘ F) y) := by
  -- The tangential part `grad φ + dφ(ν) ν` of the gradient is the image of `grad Ψ`.
  have hmem : g.gradient φ (F y) + mvfderiv I φ (F y) ν • ν ∈ (mfderiv J I F y).range := by
    rw [← horth, LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
    simp [hν]
  obtain ⟨v, hv⟩ := hmem
  have hv' : mfderiv J I F y v = g.gradient φ (F y) + mvfderiv I φ (F y) ν • ν := hv
  have hνF (w : TangentSpace J y) : g (F y) ν (mfderiv J I F y w) = 0 := by
    have hw : mfderiv J I F y w ∈
        (g (F y)).toBilinForm.orthogonal (Submodule.span ℝ {ν}) := horth ▸ ⟨w, rfl⟩
    exact hw ν (Submodule.mem_span_singleton_self ν)
  have hvΨ : v = γ.gradient (φ ∘ F) y := γ.eq_gradient_iff.mpr fun w ↦ by
    by_cases hF : MDiffAt F y
    · rw [hγ, hv', mvfderiv_comp_apply y hφ hF]
      simp [hνF]
    · -- Then `dF = 0`, so the tangent space of `S` is trivial since `γ` is nondegenerate.
      have hw : w = 0 := (γ.nondegenerate y).2 w fun z ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, hγ, mfderiv_zero_of_not_mdifferentiableAt hF]
        simp
      simp [hw]
  rw [← hvΨ, hγ, hv']
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, apply_gradient_left,
    apply_gradient_right, hν]
  ring

/-- **The energy density of a scalar field** on a hypersurface `F : S → M` with unit timelike
normal `ν` and induced metric `γ`: with `Ψ = φ ∘ F` and `π = dφ(ν)`,
`T(ν, ν) = ½ (π² + γ⁻¹(dΨ, dΨ)) + V(Ψ)`. -/
theorem scalarFieldStress_apply_normal_self (hφ : MDiffAt φ (F y))
    (hγ : ∀ v w : TangentSpace J y, γ y v w = g (F y) (mfderiv J I F y v) (mfderiv J I F y w))
    (hν : g (F y) ν ν = -1)
    (horth : (g (F y)).toBilinForm.orthogonal (Submodule.span ℝ {ν}) = (mfderiv J I F y).range) :
    g.scalarFieldStress V φ (F y) ν ν =
      (1 / 2 : ℝ) * (mvfderiv I φ (F y) ν ^ 2 +
        γ y (γ.gradient (φ ∘ F) y) (γ.gradient (φ ∘ F) y)) + V (φ (F y)) := by
  rw [scalarFieldStress_apply, hν, apply_gradient_self_eq_of_normal hφ hγ hν horth]
  ring

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ S] in
/-- **The momentum density of a scalar field** on a hypersurface `F : S → M` with normal `ν`: with
`Ψ = φ ∘ F` and `π = dφ(ν)`, `T(ν, dF(w)) = π dΨ(w)`. -/
theorem scalarFieldStress_apply_normal_mfderiv (hF : MDiffAt F y)
    {w : TangentSpace J y} (hw : g (F y) ν (mfderiv J I F y w) = 0) :
    g.scalarFieldStress V φ (F y) ν (mfderiv J I F y w) =
      mvfderiv I φ (F y) ν * mvfderiv J (φ ∘ F) y w := by
  rw [scalarFieldStress_apply, hw, mul_zero, sub_zero]
  by_cases hφ : MDiffAt φ (F y)
  · rw [mvfderiv_comp_apply y hφ hF]
  · have h : mvfderiv I φ (F y) = 0 :=
      mvfderiv_eq_zero_iff.2 (mfderiv_zero_of_not_mdifferentiableAt hφ)
    simp [h]

end Hypersurface

end ContMDiffNondegenerateMetric

/-- **The dominant energy condition for a scalar field.** For a Lorentzian metric and a point where
`V(φ) ≥ 0`, the stress–energy tensor satisfies `T(v, w) ≥ 0` for causal vectors `v`, `w` in the
closure of the time cone of a timelike `e`. -/
theorem LorentzianMetric.scalarFieldStress_nonneg (g : LorentzianMetric I M k) {V : ℝ → ℝ}
    {φ : M → ℝ} {x : M} (hV : 0 ≤ V (φ x)) {e v w : TangentSpace I x}
    (he : (g x).toBilinForm.IsTimelike e) (hv : (g x).toBilinForm.IsCausal v)
    (hw : (g x).toBilinForm.IsCausal w) (hev : g x e v < 0) (hew : g x e w < 0) :
    0 ≤ g.val.scalarFieldStress V φ x v w := by
  rw [← ContinuousLinearMap.toBilinForm_apply,
    g.val.toBilinForm_scalarFieldStress_eq_stressForm V φ x
      (Real.sq_sqrt (mul_nonneg zero_le_two hV)).symm, val_apply]
  exact (g.isLorentzian x).stressForm_nonneg he hv hw hev hew _ _

end TauCeti.Manifold
