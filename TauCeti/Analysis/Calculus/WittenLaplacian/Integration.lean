/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.WittenLaplacian.Quadratic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Witten integration map on a coordinate plane

Helffer and Sjöstrand compare the low-lying spectral subcomplex of the Witten Laplacian with the
Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{D(p)} e^{tf} ω`, which integrates
a form of degree `ind p` against the weight `e^{tf}` over the descending manifold `D(p)` of the
critical point `p`. This file studies that map in the coordinates of `ℝ^ι`, where the descending
manifold of the local model is a coordinate plane.

For a point `p`, an index set `s` and a form `φ` on `ℝ^ι`, written in the coordinates of the
exterior basis as in `TauCeti.euclideanWittenExtDeriv`, the integral
`I_t(φ) = ∫_{y ∈ ℝ^s} e^{t f(p + y)} φ(p + y)_s dy` (`TauCeti.euclideanWittenIntegral`)
integrates the `dx^s`-coefficient of `e^{tf} φ` over the affine coordinate plane `p + ℝ^s`, with
`ℝ^s` included in `ℝ^ι` by extension by zero (`Function.ExtendByZero.linearMap`) and oriented by
`dx^s`. For the model `f = b + ∑ᵢ aᵢ (yᵢ - pᵢ)² / 2` with every `aᵢ ≠ 0` and the Euclidean metric,
the negative gradient flow is `yᵢ - pᵢ ↦ e^{-aᵢ τ} (yᵢ - pᵢ)`, so the descending manifold of `p` is
the plane `p + ℝ^{s₀}` spanned by the directions `s₀ = {i | aᵢ < 0}`, of dimension the Morse index.

* **The cochain identity.** Since `e^{tf} d_t φ = d (e^{tf} φ)`
  (`TauCeti.euclideanWittenExtDeriv_apply_eq_exp_smul`), the integrand of `I_t(d_t φ)` is the
  `dx^s`-coefficient of an exact form, a signed sum of derivatives `∂ᵢ` in the directions `i ∈ s`
  of the plane. For `f` and `φ` of class `C¹` with `φ` compactly supported each of them integrates
  to zero, so `I_t(d_t φ) = 0` (`TauCeti.euclideanWittenIntegral_euclideanWittenExtDeriv`). This is
  the local case of the cochain identity `I_t ∘ d_t = δ ∘ I_t`: the plane has no boundary, as the
  Morse coboundary of a single critical point vanishes.
* **The ground state.** For `t > 0` the integration map sends the ground state
  `Ψ = π^{-n/4} e^{-t ∑ᵢ |aᵢ| (xᵢ - pᵢ)² / 2} dx^{s₀}` of the harmonic-oscillator model
  (`TauCeti.diagonalQuadraticWittenEigenform_zero_apply`) to the Gaussian integral
  `e^{tb} π^{-n/4} ∏_{i ∈ s₀} √(π / (t |aᵢ|))`
  (`TauCeti.euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero`), which is positive.
  On the plane the weight `e^{tf}` and the ground state together give `e^{-t ∑_{i ∈ s₀} |aᵢ| yᵢ²}`:
  the weight exactly doubles the decay of the ground state along the descending directions. When
  every `|aᵢ|`, `i ∈ s₀`, equals `κ` the value is `e^{tb} π^{-n/4} (π / (t κ))^{λ / 2}`, with `λ`
  the Morse index
  (`TauCeti.euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero_of_abs_eq`): `κ = 2`
  for the standard model `f(p) - |x⁻|² + |x⁺|²` and `κ = 1` for the half-quadratic model
  `f(p) - |x⁻|² / 2 + |x⁺|² / 2`.
* **Cut-off ground states.** The quasimodes of the Witten Laplacian are the ground states cut off
  near `p` (`TauCeti.exists_forall_integral_sum_euclideanWittenLaplacian_smul_mul_le`). If `θ` is
  measurable, equal to `1` on the ball of radius `ρ` around `p`, with `|1 - θ| ≤ 1`, and `f` is the
  model wherever `θ ≠ 0`, then the integration map of `θ Ψ` differs from that of `Ψ` by at most
  `√2^λ e^{-t c ρ² / 2}` times the latter, for any `c ≤ |aᵢ|`, `i ∈ s₀`
  (`TauCeti.abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le`). So
  their ratio tends to `1` as `t → ∞`
  (`TauCeti.tendsto_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_div`): the
  integration map over the descending plane of `p` does not degenerate on the quasimode of `p`.

For a minimum, `s₀ = ∅`, the plane is the point `p` and `I_t(φ) = e^{t f(p)} φ(p)_∅`
(`TauCeti.euclideanWittenIntegral_empty`).

## Main definitions

* `TauCeti.euclideanWittenIntegral`: the integration map `φ ↦ ∫_{p + ℝ^s} e^{tf} φ`.

## Main results

* `TauCeti.euclideanWittenIntegral_euclideanWittenExtDeriv`: the cochain identity
  `I_t(d_t φ) = 0` for compactly supported `C¹` forms.
* `TauCeti.euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero`: the integral of the
  ground state of the harmonic-oscillator model over its descending plane.
* `TauCeti.abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le`,
  `TauCeti.tendsto_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_div`: the
  integral of a cut-off ground state is exponentially close to that of the ground state.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the low-lying spectral subcomplex with the Morse complex by integration over the
  descending manifolds).
-/

public section

noncomputable section

namespace TauCeti

open Filter Function MeasureTheory Metric Real Topology

variable {ι : Type*}

/-- **The Witten integration map** on the coordinate plane through `p` in the directions `s`:
`I_t(φ) = ∫_{y ∈ ℝ^s} e^{t f(p + y)} φ(p + y)_s dy`, the integral of the `dx^s`-coefficient of
`e^{tf} φ` over the affine plane `p + ℝ^s`, with `ℝ^s` included in `ℝ^ι` by extension by zero and
oriented by `dx^s`. When `p + ℝ^s` is the descending manifold of a critical point `p`, this is
the integration map `I_t(φ)(p) = ∫_{D(p)} e^{tf} φ` of the Witten complex. -/
def euclideanWittenIntegral (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (φ : (ι → ℝ) → Finset ι → ℝ) : ℝ :=
  ∫ y : s → ℝ, Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
    φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s

theorem euclideanWittenIntegral_def (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenIntegral f t p s φ =
      ∫ y : s → ℝ, Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s :=
  (rfl)

@[simp]
theorem euclideanWittenIntegral_zero_right (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι) :
    euclideanWittenIntegral f t p s 0 = 0 := by
  simp [euclideanWittenIntegral_def]

theorem euclideanWittenIntegral_const_smul (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) (s : Finset ι)
    (c : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenIntegral f t p s (c • φ) = c * euclideanWittenIntegral f t p s φ := by
  simp only [euclideanWittenIntegral_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1 with y
  ring

/-- The integration map is additive on forms whose weighted `dx^s`-coefficients are integrable
over the plane. -/
theorem euclideanWittenIntegral_add {f : (ι → ℝ) → ℝ} {t : ℝ} {p : ι → ℝ} {s : Finset ι}
    {φ ψ : (ι → ℝ) → Finset ι → ℝ}
    (hφ : Integrable fun y : s → ℝ ↦
      Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        φ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s)
    (hψ : Integrable fun y : s → ℝ ↦
      Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) *
        ψ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) s) :
    euclideanWittenIntegral f t p s (φ + ψ) =
      euclideanWittenIntegral f t p s φ + euclideanWittenIntegral f t p s ψ := by
  simp only [euclideanWittenIntegral_def, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

section Plane

variable {s : Finset ι}

private theorem extendByZero_of_mem (y : s → ℝ) {i : ι} (hi : i ∈ s) :
    ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y i = y ⟨i, hi⟩ :=
  Subtype.val_injective.extend_apply y 0 ⟨i, hi⟩

private theorem extendByZero_of_notMem (y : s → ℝ) {i : ι} (hi : i ∉ s) :
    ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y i = 0 := by
  rw [ExtendByZero.linearMap_apply, extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi (hj ▸ j.property),
    Pi.zero_apply]

private theorem extendByZero_single [DecidableEq ι] (i : s) :
    ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) (Pi.single i 1) = Pi.single (i : ι) 1 := by
  ext j
  by_cases hj : j ∈ s
  · rw [extendByZero_of_mem _ hj]
    simp [Pi.single_apply, Subtype.ext_iff]
  · rw [extendByZero_of_notMem _ hj, Pi.single_eq_of_ne]
    rintro rfl
    exact hj i.property

/-- A sum over the coordinates of a point of the plane `ℝ^s` reduces to a sum over `s`, when the
summands vanish at the coordinate `0`. -/
private theorem sum_extendByZero [Fintype ι] {F : ι → ℝ → ℝ} (hF : ∀ i, F i 0 = 0) (y : s → ℝ) :
    ∑ i, F i (ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y i) = ∑ i : s, F i (y i) := by
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
      rw [extendByZero_of_notMem _ hi, hF], ← Finset.sum_coe_sort s]
  simp

variable [Finite ι]

private theorem isClosedEmbedding_add_extendByZero (p : ι → ℝ) :
    IsClosedEmbedding fun y : s → ℝ ↦ p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y :=
  have := Fintype.ofFinite ι
  (Homeomorph.addLeft p).isClosedEmbedding.comp <| LinearMap.isClosedEmbedding_of_injective <|
    LinearMap.ker_eq_bot.2 fun y z h ↦ funext fun i ↦ by
      simpa using congr_fun h i

variable [DecidableEq ι]

/-- The derivative of a function restricted to the plane `p + ℝ^s`, in the direction of the
coordinate `i ∈ s`, is its partial derivative `∂ᵢ`. -/
private theorem fderiv_comp_add_extendByZero_single {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (p : ι → ℝ) (i : s) (y : s → ℝ) :
    fderiv ℝ (fun y : s → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y)) y
        (Pi.single i 1) =
      fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) (Pi.single (i : ι) 1) := by
  have := Fintype.ofFinite ι
  set E := LinearMap.toContinuousLinearMap (ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι))
  have h : HasFDerivAt (fun y : s → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y))
      ((fderiv ℝ g (p + E y)).comp E) y :=
    (hg _).hasFDerivAt.comp y (E.hasFDerivAt.const_add p)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  simp only [E, LinearMap.coe_toContinuousLinearMap', extendByZero_single]

omit [Finite ι] in
/-- **Stokes' theorem on a coordinate plane**: the partial derivative `∂ᵢ g` of a compactly
supported `C¹` function, in a direction `i ∈ s` of the plane `p + ℝ^s`, integrates to zero over the
plane. -/
private theorem integrable_and_integral_fderiv_add_extendByZero_single_eq_zero [Fintype ι]
    {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (p : ι → ℝ) {i : ι}
    (hi : i ∈ s) :
    Integrable (fun y : s → ℝ ↦
        fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) (Pi.single i 1)) ∧
      ∫ y : s → ℝ,
        fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) (Pi.single i 1) = 0 := by
  have hh : ContDiff ℝ 1 fun y : s → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) :=
    hg.comp (contDiff_const.add
      (LinearMap.toContinuousLinearMap (ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι))).contDiff)
  have hhc : HasCompactSupport fun y : s → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) :=
    hgc.comp_isClosedEmbedding (isClosedEmbedding_add_extendByZero p)
  have hd := fderiv_comp_add_extendByZero_single (hg.differentiable one_ne_zero) p ⟨i, hi⟩
  have hint := ((hh.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := Pi.single (⟨i, hi⟩ : s) (1 : ℝ)))).integrable_of_hasCompactSupport
      (μ := volume) (hhc.fderiv_apply (𝕜 := ℝ) _)
  -- Integrate by parts against the constant `1`.
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : s → ℝ ↦ (1 : ℝ)) (v := Pi.single ⟨i, hi⟩ 1)
    (by simp) (by simpa using hint)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hhc)
    (fun _ _ ↦ differentiableAt_const _) (fun y _ ↦ hh.differentiable one_ne_zero y)
  simp only [hd] at hint hibp
  exact ⟨hint, by simpa using hibp⟩

end Plane

/-- For a minimum, the plane `p + ℝ^∅` is the point `p`, and the integration map is the evaluation
`I_t(φ) = e^{t f(p)} φ(p)_∅`. -/
@[simp]
theorem euclideanWittenIntegral_empty (f : (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ)
    (φ : (ι → ℝ) → Finset ι → ℝ) :
    euclideanWittenIntegral f t p ∅ φ = Real.exp (t * f p) * φ p ∅ := by
  have h : ∀ y, ExtendByZero.linearMap ℝ ℝ ((↑) : (∅ : Finset ι) → ι) y = 0 := fun y ↦ by
    ext i
    exact extendByZero_of_notMem _ (Finset.notMem_empty i)
  rw [euclideanWittenIntegral_def, integral_unique, h, add_zero, Measure.real, volume_pi,
    Measure.pi_univ]
  simp

variable [Fintype ι] [LinearOrder ι]

/-- **The cochain identity of the Witten integration map.** For `f` and `φ` of class `C¹` with `φ`
compactly supported, `I_t(d_t φ) = ∫_{p + ℝ^s} e^{tf} d_t φ = 0`: the integrand is the
`dx^s`-coefficient of the exact form `d (e^{tf} φ)`, a signed sum of derivatives in the
directions of the plane. -/
theorem euclideanWittenIntegral_euclideanWittenExtDeriv {f : (ι → ℝ) → ℝ}
    {φ : (ι → ℝ) → Finset ι → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (t : ℝ) (p : ι → ℝ) (s : Finset ι) :
    euclideanWittenIntegral f t p s (euclideanWittenExtDeriv f t φ) = 0 := by
  set G : (ι → ℝ) → Finset ι → ℝ := fun x ↦ Real.exp (t * f x) • φ x
  have hG : ContDiff ℝ 1 G := ((contDiff_const.mul hf).exp).smul hφ
  have hGc : HasCompactSupport G :=
    HasCompactSupport.smul_left (f := fun x ↦ Real.exp (t * f x)) hφc
  have hGu : ∀ u, ContDiff ℝ 1 fun x ↦ G x u := contDiff_pi.1 hG
  have hGcu : ∀ u, HasCompactSupport fun x ↦ G x u := fun u ↦
    hGc.comp_left (g := fun v : Finset ι → ℝ ↦ v u) rfl
  -- The integrand is a signed sum of partial derivatives `∂ᵢ` of the coefficients of `e^{tf} φ`.
  have key : ∀ x, Real.exp (t * f x) * euclideanWittenExtDeriv f t φ x s =
      ∑ i, if i ∈ s then ((ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ) *
        fderiv ℝ (fun x ↦ G x (s.erase i)) x (Pi.single i 1) else 0 := by
    intro x
    rw [euclideanWittenExtDeriv_apply_eq_exp_smul ((hf.differentiable one_ne_zero) x)
      ((hφ.differentiable one_ne_zero) x), euclideanWittenExtDeriv_zero_apply, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.exteriorCreation_apply]
    split_ifs
    · rw [fderiv_apply ((hG.differentiable one_ne_zero) x), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Units.smul_def, zsmul_eq_mul]
    · rfl
  simp_rw [euclideanWittenIntegral_def, key]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · rw [integral_const_mul,
        (integrable_and_integral_fderiv_add_extendByZero_single_eq_zero (hGu _)
          (hGcu _) p hi).2, mul_zero]
    · simp
  · intro i _
    split_ifs with hi
    · exact ((integrable_and_integral_fderiv_add_extendByZero_single_eq_zero (hGu _)
        (hGcu _) p hi).1).const_mul _
    · exact integrable_zero _ _ _

section Gaussian

omit [Fintype ι] [LinearOrder ι]

variable {s : Finset ι}

/-- The Gaussian integral over a coordinate plane:
`∫_{ℝ^s} e^{-∑_{i ∈ s} cᵢ yᵢ²} dy = ∏_{i ∈ s} √(π / cᵢ)`. -/
private theorem integral_exp_neg_sum_mul_sq (c : ι → ℝ) :
    ∫ y : s → ℝ, Real.exp (-∑ i : s, c i * y i ^ 2) = ∏ i ∈ s, √(π / c i) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : s) (x : ℝ) ↦ Real.exp (-c i * x ^ 2))]
  simp_rw [integral_gaussian]
  exact Finset.prod_coe_sort s fun i ↦ √(π / c i)

private theorem integrable_exp_neg_sum_mul_sq {c : ι → ℝ} (hc : ∀ i ∈ s, 0 < c i) :
    Integrable fun y : s → ℝ ↦ Real.exp (-∑ i : s, c i * y i ^ 2) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun (i : s) (x : ℝ) ↦ Real.exp (-c i * x ^ 2))
    fun i ↦ integrable_exp_neg_mul_sq (hc i i.property)

end Gaussian

section GroundState

variable {a p : ι → ℝ} {b t : ℝ}

/-- On the descending plane of the model `b + ∑ᵢ aᵢ (yᵢ - pᵢ)² / 2`, the weight times the ground
state is the Gaussian `e^{tb} π^{-n/4} e^{-t ∑_{i ∈ s₀} |aᵢ| yᵢ²}`. -/
private theorem exp_mul_diagonalQuadraticWittenEigenform_zero_add_extendByZero (ht : 0 ≤ t)
    (y : (Finset.univ.filter fun i ↦ a i < 0) → ℝ) :
    Real.exp (t * (b + diagonalQuadratic a
        (p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y - p))) *
      diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
        (p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y - p)
        (Finset.univ.filter fun i ↦ a i < 0) =
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2) := by
  rw [diagonalQuadraticWittenEigenform_zero_apply a ht, add_sub_cancel_left, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, diagonalQuadratic_apply,
    sum_extendByZero (F := fun i x ↦ a i * x ^ 2 / 2) (fun i ↦ by simp),
    sum_extendByZero (F := fun i x ↦ |a i| * x ^ 2) (fun i ↦ by simp)]
  -- Along the descending directions `aᵢ = -|aᵢ|`.
  have hS : ∑ i : (Finset.univ.filter fun i ↦ a i < 0), a i * y i ^ 2 / 2 =
      -(∑ i : (Finset.univ.filter fun i ↦ a i < 0), |a i| * y i ^ 2) / 2 := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_neg (Finset.mem_filter.1 i.property).2]
    ring
  simp_rw [hS, mul_assoc t, ← Finset.mul_sum]
  rw [div_mul_eq_mul_div, ← Real.exp_add, mul_div_assoc', mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- **The integral of the ground state over its descending plane.** For `t > 0`, the integration
map of the model `b + ∑ᵢ aᵢ (yᵢ - pᵢ)² / 2` over the plane `p + ℝ^{s₀}`, `s₀ = {i | aᵢ < 0}`, sends
the translated ground state `Ψ_{0,s₀}(· - p) = π^{-n/4} e^{-t ∑ᵢ |aᵢ| (xᵢ - pᵢ)² / 2} dx^{s₀}` to
`e^{tb} π^{-n/4} ∏_{i ∈ s₀} √(π / (t |aᵢ|))`, with `n` the dimension. -/
theorem euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero (a p : ι → ℝ) (b : ℝ)
    (ht : 0 < t) :
    euclideanWittenIntegral (fun y ↦ b + diagonalQuadratic a (y - p)) t p
        (Finset.univ.filter fun i ↦ a i < 0)
        (fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) =
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)) := by
  simp_rw [euclideanWittenIntegral_def,
    exp_mul_diagonalQuadraticWittenEigenform_zero_add_extendByZero ht.le]
  rw [integral_const_mul, integral_exp_neg_sum_mul_sq (fun i ↦ t * |a i|)]

/-- **The factor of two.** If the descending eigenvalues all have the same modulus, `|aᵢ| = κ` for
`i ∈ s₀ = {i | aᵢ < 0}`, the integral of the ground state over its descending plane is
`e^{tb} π^{-n/4} (π / (t κ))^{λ / 2}`, with `λ = |s₀|` the Morse index. The standard model
`f(p) - |x⁻|² + |x⁺|²` has Hessian eigenvalues `±2`, so `κ = 2`, while the half-quadratic model
`f(p) - |x⁻|² / 2 + |x⁺|² / 2` has `κ = 1`: the two conventions differ by the factor `2^{-λ/2}`. -/
theorem euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero_of_abs_eq (a p : ι → ℝ)
    (b : ℝ) {κ : ℝ} (hκ : ∀ i, a i < 0 → |a i| = κ) (ht : 0 < t) :
    euclideanWittenIntegral (fun y ↦ b + diagonalQuadratic a (y - p)) t p
        (Finset.univ.filter fun i ↦ a i < 0)
        (fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) =
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        √(π / (t * κ)) ^ (Finset.univ.filter fun i ↦ a i < 0).card := by
  rw [euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero a p b ht, ← Finset.prod_const]
  exact congr_arg _ (Finset.prod_congr rfl fun i hi ↦ by rw [hκ i (Finset.mem_filter.1 hi).2])

omit [LinearOrder ι] in
/-- The value `e^{tb} π^{-n/4} ∏_{i ∈ s₀} √(π / (t |aᵢ|))` is positive for `t > 0`. -/
private theorem groundStateIntegral_pos (a : ι → ℝ) (b : ℝ) (ht : 0 < t) :
    0 < Real.exp (t * b) / √(√π) ^ Fintype.card ι *
      ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)) := by
  refine mul_pos (div_pos (Real.exp_pos _) (by positivity)) (Finset.prod_pos fun i hi ↦ ?_)
  exact Real.sqrt_pos.2 (div_pos Real.pi_pos
    (mul_pos ht (abs_pos.2 (Finset.mem_filter.1 hi).2.ne)))

/-- The integral of the ground state over its descending plane is positive. -/
theorem euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero_pos (a p : ι → ℝ) (b : ℝ)
    (ht : 0 < t) :
    0 < euclideanWittenIntegral (fun y ↦ b + diagonalQuadratic a (y - p)) t p
        (Finset.univ.filter fun i ↦ a i < 0)
        (fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) := by
  rw [euclideanWittenIntegral_diagonalQuadraticWittenEigenform_zero a p b ht]
  exact groundStateIntegral_pos a b ht

/-- A point of the plane `p + ℝ^s` outside the ball of radius `ρ > 0` around `p` has a coordinate
`i ∈ s` with `ρ ≤ |yᵢ|`. -/
private theorem exists_le_abs_of_add_extendByZero_notMem_ball {s : Finset ι} {ρ : ℝ} (hρ : 0 < ρ)
    {y : s → ℝ} (hy : p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y ∉ ball p ρ) :
    ∃ i : s, ρ ≤ |y i| := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hρ] at hy
  simp only [not_forall, not_lt] at hy
  obtain ⟨i, hi⟩ := hy
  by_cases hs : i ∈ s
  · exact ⟨⟨i, hs⟩, by rwa [extendByZero_of_mem _ hs, Real.norm_eq_abs] at hi⟩
  · rw [extendByZero_of_notMem _ hs, norm_zero] at hi
    exact absurd hi (not_le.2 hρ)

/-- Away from the ball of radius `ρ` around `p`, the Gaussian of the ground state on the
descending plane is at most `e^{-t c ρ² / 2}` times the Gaussian of half its rate. -/
private theorem exp_neg_sum_le_of_add_extendByZero_notMem_ball {ρ c : ℝ} (ht : 0 < t)
    (hρ : 0 < ρ) (hc : ∀ i, a i < 0 → c ≤ |a i|) {y : (Finset.univ.filter fun i ↦ a i < 0) → ℝ}
    (hy : p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y ∉
      ball p ρ) :
    Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2) ≤
      Real.exp (-(t * c * ρ ^ 2) / 2) *
        Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| / 2 * y i ^ 2) := by
  obtain ⟨j, hj⟩ := exists_le_abs_of_add_extendByZero_notMem_ball hρ hy
  -- The coordinate `j` alone contributes at least `t c ρ²` to the exponent.
  have hS : t * c * ρ ^ 2 ≤ ∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i : (Finset.univ.filter fun i ↦ a i < 0) ↦ t * |a i| * y i ^ 2)
      (fun i _ ↦ by positivity) (Finset.mem_univ j))
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    calc c * ρ ^ 2 ≤ |a j| * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right (hc j (Finset.mem_filter.1 j.property).2) (sq_nonneg _)
      _ ≤ |a j| * y j ^ 2 :=
          mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hρ.le hj 2) (abs_nonneg _)
  have hhalf : ∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| / 2 * y i ^ 2 =
      (∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← Real.exp_add, Real.exp_le_exp, hhalf]
  linarith

omit [LinearOrder ι] in
/-- Halving the rates multiplies each one-dimensional Gaussian integral by `√2`. -/
private theorem prod_sqrt_pi_div_div_two (a : ι → ℝ) (t : ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i| / 2)) =
      √2 ^ (Finset.univ.filter fun i ↦ a i < 0).card *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.sqrt_mul zero_le_two]
  congr 1
  ring

/-- Where `θ ≠ 0` the function `f` is the model, so on the descending plane the weighted cut-off
ground state is `θ` times the weighted ground state of the model. -/
private theorem exp_mul_smul_diagonalQuadraticWittenEigenform_zero_add_extendByZero
    {f θ : (ι → ℝ) → ℝ} (ht : 0 ≤ t) (hf : ∀ x, θ x ≠ 0 → f x = b + diagonalQuadratic a (x - p))
    (y : (Finset.univ.filter fun i ↦ a i < 0) → ℝ) :
    Real.exp (t * f (p + ExtendByZero.linearMap ℝ ℝ
        ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y)) *
      (θ • fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
        (x - p)) (p + ExtendByZero.linearMap ℝ ℝ
          ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y) (Finset.univ.filter fun i ↦ a i < 0) =
      θ (p + ExtendByZero.linearMap ℝ ℝ ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y) *
        (Real.exp (t * b) / √(√π) ^ Fintype.card ι *
          Real.exp (-∑ i : (Finset.univ.filter fun i ↦ a i < 0), t * |a i| * y i ^ 2)) := by
  rw [Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
  by_cases h0 : θ (p + ExtendByZero.linearMap ℝ ℝ
      ((↑) : (Finset.univ.filter fun i ↦ a i < 0) → ι) y) = 0
  · rw [h0, zero_mul, mul_zero, zero_mul]
  · rw [hf _ h0, mul_left_comm, exp_mul_diagonalQuadraticWittenEigenform_zero_add_extendByZero ht]

/-- **The integral of a cut-off ground state over its descending plane.** Let `θ` be measurable,
equal to `1` on the ball of radius `ρ > 0` around `p`, with `|1 - θ| ≤ 1`, and let `f` agree with
the model `b + ∑ᵢ aᵢ (yᵢ - pᵢ)² / 2` wherever `θ ≠ 0`. For `t > 0` and any `c ≤ |aᵢ|` for every
`i ∈ s₀ = {i | aᵢ < 0}`, the integration map over `p + ℝ^{s₀}` of the cut-off ground state
`θ Ψ_{0,s₀}(· - p)` differs from the integral `G = e^{tb} π^{-n/4} ∏_{i ∈ s₀} √(π / (t |aᵢ|))` of
the ground state by at most `√2^{|s₀|} e^{-t c ρ² / 2} G`. -/
theorem abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le
    {f θ : (ι → ℝ) → ℝ} {ρ c : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hθ : Measurable θ)
    (hθ1 : ∀ x ∈ ball p ρ, θ x = 1) (hθb : ∀ x, |1 - θ x| ≤ 1)
    (hf : ∀ x, θ x ≠ 0 → f x = b + diagonalQuadratic a (x - p))
    (hc : ∀ i, a i < 0 → c ≤ |a i|) :
    |euclideanWittenIntegral f t p (Finset.univ.filter fun i ↦ a i < 0)
        (θ • fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) -
      Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|))| ≤
    √2 ^ (Finset.univ.filter fun i ↦ a i < 0).card * Real.exp (-(t * c * ρ ^ 2) / 2) *
      (Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|))) := by
  set s₀ := Finset.univ.filter fun i ↦ a i < 0
  set C := Real.exp (t * b) / √(√π) ^ Fintype.card ι
  set E := ExtendByZero.linearMap ℝ ℝ ((↑) : s₀ → ι)
  have hC : 0 ≤ C := by positivity
  have hpos : ∀ i ∈ s₀, 0 < t * |a i| := fun i hi ↦
    mul_pos ht (abs_pos.2 (Finset.mem_filter.1 hi).2.ne)
  have hg := (integrable_exp_neg_sum_mul_sq hpos).const_mul C
  have hm : Measurable fun y : s₀ → ℝ ↦ θ (p + E y) :=
    hθ.comp (E.continuous_of_finiteDimensional.measurable.const_add p)
  have hθI := hg.bdd_mul (c := 2) hm.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
    have := abs_le.1 (hθb (p + E y))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith)
  -- Both sides are integrals over the plane: of `θ C g` and `C g`, and of `e^{-t c ρ² / 2} C g₂`
  -- with `g₂` the Gaussian of half the rate.
  have hG : C * ∏ i ∈ s₀, √(π / (t * |a i|)) =
      ∫ y : s₀ → ℝ, C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2) := by
    rw [integral_const_mul, integral_exp_neg_sum_mul_sq (fun i ↦ t * |a i|)]
  have hG₂ : √2 ^ s₀.card * Real.exp (-(t * c * ρ ^ 2) / 2) * (C * ∏ i ∈ s₀, √(π / (t * |a i|))) =
      ∫ y : s₀ → ℝ, Real.exp (-(t * c * ρ ^ 2) / 2) *
        (C * Real.exp (-∑ i : s₀, t * |a i| / 2 * y i ^ 2)) := by
    rw [integral_const_mul, integral_const_mul, integral_exp_neg_sum_mul_sq (fun i ↦ t * |a i| / 2),
      prod_sqrt_pi_div_div_two]
    ring
  rw [euclideanWittenIntegral_def, integral_congr_ae (Eventually.of_forall
      (exp_mul_smul_diagonalQuadraticWittenEigenform_zero_add_extendByZero ht.le hf)), hG₂, hG,
    ← integral_sub hθI hg, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((integrable_exp_neg_sum_mul_sq fun i hi ↦
    half_pos (hpos i hi)).const_mul C).const_mul _) (Eventually.of_forall fun y ↦ ?_)
  rw [← sub_one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by positivity : 0 ≤ C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2))]
  by_cases hy : p + E y ∈ ball p ρ
  · rw [hθ1 _ hy, sub_self, abs_zero, zero_mul]
    positivity
  calc |1 - θ (p + E y)| * (C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2))
      ≤ 1 * (C * Real.exp (-∑ i : s₀, t * |a i| * y i ^ 2)) :=
        mul_le_mul_of_nonneg_right (hθb _) (by positivity)
    _ ≤ _ := by
        rw [one_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (exp_neg_sum_le_of_add_extendByZero_notMem_ball ht hρ hc hy) hC

/-- **The integration map does not degenerate on the quasimodes.** Under the hypotheses of
`TauCeti.abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le`, the ratio
of the integration map of the cut-off ground state `θ Ψ_{0,s₀}(· - p)` to the integral
`e^{tb} π^{-n/4} ∏_{i ∈ s₀} √(π / (t |aᵢ|))` of the ground state tends to `1` as `t → ∞`. -/
theorem tendsto_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_div
    {f θ : (ι → ℝ) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hθ : Measurable θ)
    (hθ1 : ∀ x ∈ ball p ρ, θ x = 1) (hθb : ∀ x, |1 - θ x| ≤ 1)
    (hf : ∀ x, θ x ≠ 0 → f x = b + diagonalQuadratic a (x - p)) :
    Tendsto (fun t ↦ euclideanWittenIntegral f t p (Finset.univ.filter fun i ↦ a i < 0)
        (θ • fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (x - p)) /
      (Real.exp (t * b) / √(√π) ^ Fintype.card ι *
        ∏ i ∈ Finset.univ.filter (fun i ↦ a i < 0), √(π / (t * |a i|)))) atTop (𝓝 1) := by
  -- A positive lower bound `c` for the `|aᵢ|` along the descending directions.
  obtain ⟨⟨c, hc : 0 < c⟩, hca⟩ := Finite.exists_ge fun i ↦
    (⟨if a i < 0 then |a i| else 1, by split_ifs with h; exacts [abs_pos.2 h.ne, one_pos]⟩ :
      Set.Ioi (0 : ℝ))
  have hca' : ∀ i, a i < 0 → c ≤ |a i| := fun i hi ↦ by
    simpa [hi] using Subtype.mk_le_mk.1 (hca i)
  have hlim : Tendsto (fun t : ℝ ↦ √2 ^ (Finset.univ.filter fun i ↦ a i < 0).card *
      Real.exp (-(t * c * ρ ^ 2) / 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ -(t * c * ρ ^ 2) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (r := c * ρ ^ 2 / 2)
        (by positivity))).congr fun t ↦ by simp only [comp_apply, id]; ring
    simpa only [mul_zero, comp_def] using
      tendsto_const_nhds (x := √2 ^ (Finset.univ.filter fun i ↦ a i < 0).card).mul
        (Real.tendsto_exp_atBot.comp h)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun t ht ↦ ?_) hlim
  have hG := groundStateIntegral_pos a b ht
  rw [Real.norm_eq_abs, ← div_self hG.ne', ← sub_div, abs_div, abs_of_pos hG,
    div_le_iff₀ hG]
  exact abs_euclideanWittenIntegral_smul_diagonalQuadraticWittenEigenform_zero_sub_le ht hρ hθ
    hθ1 hθb hf hca'

end GroundState

end TauCeti
