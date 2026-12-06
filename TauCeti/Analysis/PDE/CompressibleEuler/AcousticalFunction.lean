/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Acoustical functions and the propagation equation for `κ`

A sound-cone field on the Galilean spacetime `ℝ × E` is a pair `(c, v)` of a sound speed and a
velocity at each point. Its acoustical metric has inverse `g⁻¹ = −c⁻² B ⊗ B + Σᵢ ∂ᵢ ⊗ ∂ᵢ`, with
`B = ∂ₜ + v · ∇` the material derivative. An acoustical function of the field is a `C¹` function
`u` with nonzero spatial gradient whose differential is future null for this metric:

    ∂ₜ u + v · ∇u = c |∇u|.

Its level sets are sound fronts. With `κ = 1 / |∇u|`, `T̂ = κ ∇u`, `T = κ T̂` and `L = B − c T̂`,
one has `L u = 0` and `T u = 1`: `L` is the generator of the level sets normalised by `L t = 1`,
and `κ` measures the spacing of the fronts. The main result is the propagation equation

    L κ = T̂ʲ T(vʲ) − T(c)

for a `C²` acoustical function of a differentiable field, obtained by differentiating the eikonal
equation along `T̂` and using the symmetry of the second derivative of `u`.

The main declarations are:

* `TauCeti.CompressibleEuler.IsAcousticalFunction`: acoustical functions of a sound-cone field
  on a set of spacetime;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.fderivWithin_apply_generator_eq_zero`: `L u = 0`;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.transport_kappa`: the propagation equation
  for `κ`;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.transport_kappa_polytropic`: its form
  `L κ = m′ + e′ κ` for a polytropic gas, with `m′ = −((γ + 1) / (γ − 1)) T(c)` and
  `e′ = −c⁻¹ T̂ʲ L(vʲ)`;
* `TauCeti.CompressibleEuler.isAcousticalFunction_const`: the plane sound fronts of a constant
  field.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*, §2.1,
and Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves I: the
energy estimates*, §§2.1–2.2.
-/

public section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An acoustical function on `W ⊆ ℝ × E` for the sound-cone field `κ = (c, v)`: `u` is `C¹`
on `W`, its spatial differential is nonzero, and `∂ₜ u + v · ∇u = c |∇u|`, so that `du` is future
null for the acoustical metric of `(c, v)`. Derivatives are taken within `W`; the derivative of
`u` applied to `(1, v)` is `∂ₜ u + v · ∇u`, and the norm of its restriction to `E` is `|∇u|`. -/
structure IsAcousticalFunction (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ) :
    Prop where
  /-- The function is continuously differentiable on `W`. -/
  contDiffOn : ContDiffOn ℝ 1 u W
  /-- The spatial differential `∇u` vanishes nowhere on `W`. -/
  fderivWithin_comp_inr_ne_zero :
    ∀ p ∈ W, (fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0
  /-- The eikonal equation with the future sign, `∂ₜ u + v · ∇u = c |∇u|`. -/
  fderivWithin_apply_eq : ∀ p ∈ W, fderivWithin ℝ u W p (1, (κ p).2) =
    (κ p).1 * ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖

variable {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ}

/-- The generator `L = B − c T̂ = (1, v − c κ ∇u)` of the level sets of an acoustical function
is tangent to them: `L u = 0`. Here `∇u` is the gradient of the spatial differential `du ∘ ι`
of `u`, written as `(toDual ℝ E).symm (du ∘ ι)`. -/
theorem IsAcousticalFunction.fderivWithin_apply_generator_eq_zero [CompleteSpace E]
    (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    let du := fderivWithin ℝ u W p
    let grad : E := (toDual ℝ E).symm (du.comp (ContinuousLinearMap.inr ℝ ℝ E))
    du (1, (κ p).2 - ((κ p).1 * ‖grad‖⁻¹) • grad) = 0 := by
  intro du grad
  have hsplit : ((1 : ℝ), (κ p).2 - ((κ p).1 * ‖grad‖⁻¹) • grad) =
      (1, (κ p).2) - ((κ p).1 * ‖grad‖⁻¹) • ((0 : ℝ), grad) := by
    ext <;> simp
  have hgrad : du (0, grad) = ‖grad‖ ^ 2 := by
    have := toDual_symm_apply (𝕜 := ℝ) (x := grad) (y := du.comp (ContinuousLinearMap.inr ℝ ℝ E))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at this
    rw [← this, real_inner_self_eq_norm_sq]
  have hnorm : ‖grad‖ = ‖du.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ := by simp [grad]
  have : ‖grad‖ ≠ 0 := by
    rw [hnorm, norm_ne_zero_iff]
    exact hu.fderivWithin_comp_inr_ne_zero p hp
  rw [hsplit, map_sub, map_smul, hgrad, hu.fderivWithin_apply_eq p hp, ← hnorm, smul_eq_mul]
  field_simp
  ring

section Transport

variable [CompleteSpace E]

/-- The gradient of the spatial part `φ ∘ ι` of a differential `φ` on spacetime. -/
private noncomputable def spatialGrad : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E))

private theorem inner_spatialGrad (φ : ℝ × E →L[ℝ] ℝ) (w : E) :
    ⟪spatialGrad φ, w⟫ = φ (0, w) := by
  simp [spatialGrad, toDual_symm_apply]

private theorem norm_spatialGrad (φ : ℝ × E →L[ℝ] ℝ) :
    ‖spatialGrad φ‖ = ‖φ.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ := by
  simp [spatialGrad]

/-- Where `u` is differentiable, the gradient of `x ↦ u (t, x)` is the spatial gradient of `du`. -/
private theorem gradient_eventuallyEq {p : ℝ × E}
    (hdiff : ∀ᶠ q in 𝓝 p, HasFDerivAt u (fderiv ℝ u q) q) :
    (fun q ↦ gradient (fun x ↦ u (q.1, x)) q.2) =ᶠ[𝓝 p] fun q ↦ spatialGrad (fderiv ℝ u q) :=
  hdiff.mono fun q hq ↦ by
    have h := (hq.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2 (𝕜 := ℝ))).fderiv
    simp only [gradient]
    rw [show (fun x ↦ u (q.1, x)) = u ∘ fun x ↦ (q.1, x) from rfl, h]
    simp [spatialGrad]

/-- The derivative at `p` of `κ = 1 / |∇u|` in terms of the second derivative of `u`:
`dκ(X) = −|∇u|⁻³ d²u(X)(0, ∇u)`. -/
private theorem hasFDerivAt_inv_norm_spatialGrad {p : ℝ × E} (hu₂ : ContDiffAt ℝ 2 u p)
    (hg : spatialGrad (fderiv ℝ u p) ≠ 0) :
    HasFDerivAt (fun q ↦ ‖spatialGrad (fderiv ℝ u q)‖⁻¹)
      (-(‖spatialGrad (fderiv ℝ u p)‖ ^ 3)⁻¹ •
        (fderiv ℝ (fderiv ℝ u) p).flip (0, spatialGrad (fderiv ℝ u p))) p := by
  have hD := ((hu₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hG := spatialGrad.hasFDerivAt.comp p hD
  have hN := hG.norm_sq.sqrt (by simpa using hg)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at hN
  have hgpos : 0 < ‖spatialGrad (fderiv ℝ u p)‖ := norm_pos_iff.2 hg
  refine ((hasDerivAt_inv hgpos.ne').comp_hasFDerivAt p hN).congr_fderiv
    (ContinuousLinearMap.ext fun X ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Function.comp_apply]
  rw [real_inner_comm, inner_spatialGrad]
  field_simp

/-- Differentiating the eikonal equation `du(1, v) = c |∇u|` along `(0, ∇u)` at `p` gives
`d²u(0, ∇u)(1, v) − c |∇u|⁻¹ d²u(0, ∇u)(0, ∇u) = |∇u| dc(0, ∇u) − ⟪∇u, dv(0, ∇u)⟫`. -/
private theorem fderiv_eikonal {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {p : ℝ × E} (hW : ∀ᶠ q in 𝓝 p, W ∈ 𝓝 q)
    (hc : DifferentiableAt ℝ c p) (hv : DifferentiableAt ℝ v p) (hu₂ : ContDiffAt ℝ 2 u p)
    {g : E} (hgdef : spatialGrad (fderiv ℝ u p) = g)
    (hg : g ≠ 0) :
    fderiv ℝ (fderiv ℝ u) p (0, g) (1, v p) - c p * ‖g‖⁻¹ * fderiv ℝ (fderiv ℝ u) p (0, g) (0, g) =
      ‖g‖ * fderiv ℝ c p (0, g) - ⟪g, fderiv ℝ v p (0, g)⟫ := by
  subst hgdef
  have heik : ∀ᶠ q in 𝓝 p, fderiv ℝ u q (1, v q) - c q * ‖spatialGrad (fderiv ℝ u q)‖⁻¹⁻¹ = 0 :=
    hW.mono fun q hq ↦ by
      have h := hu.fderivWithin_apply_eq q (mem_of_mem_nhds hq)
      rw [fderivWithin_of_mem_nhds hq] at h
      rw [inv_inv, norm_spatialGrad, sub_eq_zero]
      exact h
  have hD := ((hu₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hN := (hasDerivAt_inv (by simpa using hg)).comp_hasFDerivAt p
    (hasFDerivAt_inv_norm_spatialGrad hu₂ hg)
  have hF := (hD.clm_apply ((hasFDerivAt_const 1 p).prodMk hv.hasFDerivAt)).sub
    (hc.hasFDerivAt.mul hN)
  have key := congrArg (fun φ : ℝ × E →L[ℝ] ℝ ↦ φ (0, spatialGrad (fderiv ℝ u p)))
    (hF.unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq heik))
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.flip_apply, smul_apply, zero_apply, smul_eq_mul, Function.comp_apply,
    inv_inv, ← inner_spatialGrad (fderiv ℝ u p)] at key
  have hgne : ‖spatialGrad (fderiv ℝ u p)‖ ≠ 0 := norm_ne_zero_iff.2 hg
  field_simp at key ⊢
  linear_combination key

/-- **The propagation equation for `κ`.** Let `u` be an acoustical function on `W` for the field
`(c, v)`, `C²` at a point `p` of the interior of `W` where `c` and `v` are differentiable. With
`∇u` the spatial gradient, `κ = 1/|∇u|`, `T̂ = κ ∇u`, `T = κ T̂` and `L = ∂ₜ + v − c T̂`, at `p`

    L κ = T̂ʲ T(vʲ) − T(c). -/
theorem IsAcousticalFunction.transport_kappa {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {p : ℝ × E} (hW : W ∈ 𝓝 p)
    (hc : DifferentiableAt ℝ c p) (hv : DifferentiableAt ℝ v p) (hu₂ : ContDiffAt ℝ 2 u p) :
    let grad : ℝ × E → E := fun q ↦ gradient (fun x ↦ u (q.1, x)) q.2
    let kappa : ℝ × E → ℝ := fun q ↦ ‖grad q‖⁻¹
    let That : E := kappa p • grad p
    let T : ℝ × E := (0, kappa p • That)
    fderiv ℝ kappa p (1, v p - c p • That) = ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T := by
  intro grad kappa That T
  have hdiff : ∀ᶠ q in 𝓝 p, HasFDerivAt u (fderiv ℝ u q) q :=
    (hu₂.eventually (by simp)).mono fun q hq ↦ (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hgrad := gradient_eventuallyEq hdiff
  -- The second derivative of `u` at `p` and its symmetry.
  have hD := (hu₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := second_derivative_symmetric_of_eventually hdiff hD.hasFDerivAt
  have hg : spatialGrad (fderiv ℝ u p) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_spatialGrad, norm_ne_zero_iff, ← fderivWithin_of_mem_nhds hW]
    exact hu.fderivWithin_comp_inr_ne_zero p (mem_of_mem_nhds hW)
  have hK : fderiv ℝ kappa p = _ :=
    ((hasFDerivAt_inv_norm_spatialGrad hu₂ hg).congr_of_eventuallyEq
      (hgrad.mono fun q hq ↦ by simp only [kappa, grad] at hq ⊢; rw [hq])).fderiv
  have key := fderiv_eikonal hu (eventually_eventually_nhds.2 hW) hc hv hu₂ rfl hg
  have hgp : grad p = spatialGrad (fderiv ℝ u p) := hgrad.self_of_nhds
  generalize spatialGrad (fderiv ℝ u p) = g at hg hK key hgp
  have hL : ((1 : ℝ), v p - c p • That) = (1, v p) - (c p * ‖g‖⁻¹) • ((0 : ℝ), g) := by
    simp only [That, kappa, hgp, smul_smul]
    ext <;> simp
  have hT : T = (‖g‖⁻¹ ^ 2) • ((0 : ℝ), g) := by
    simp only [T, That, kappa, hgp, smul_smul]
    ext <;> simp [sq]
  rw [hK, hL, hT, show That = ‖g‖⁻¹ • g by simp only [That, kappa, hgp]]
  simp only [map_sub, map_smul, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right, hsymm _ (0, g)]
  have hgne : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  field_simp at key ⊢
  linear_combination -key

end Transport

/-- **The propagation equation for `κ` in a polytropic gas.** Let `U = (ρ, v, s)` be a classical
solution on `W` for the polytropic law `P = k ρ ^ γ`, `γ ≠ 1`, with sound speed `c`, and `u` an
acoustical function on `W` of its acoustical field `(c, v)`, `C²` at an interior point `p` of `W`.
With `κ`, `T̂`, `T` and `L` as in `IsAcousticalFunction.transport_kappa`, at `p`

    L κ = m′ + e′ κ,   m′ = −((γ + 1) / (γ − 1)) T(c),   e′ = −c⁻¹ T̂ʲ L(vʲ).

This is the general propagation equation rewritten with the momentum equation `Bv = −∇h`, where
`h = c² / (γ − 1)` is the enthalpy. -/
theorem IsAcousticalFunction.transport_kappa_polytropic {n : ℕ} {k γ : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : (BarotropicEquationOfState.polytropic k γ hk hγ).toEquationOfState.IsSolution W U)
    (hu : IsAcousticalFunction (fun q ↦
      ((BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed (U q).1,
        (U q).2.1)) W u)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hW : W ∈ 𝓝 p) (hu₂ : ContDiffAt ℝ 2 u p) :
    let c : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
      (BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed (U q).1
    let v : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦ (U q).2.1
    let grad : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦
      gradient (fun x ↦ u (q.1, x)) q.2
    let kappa : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ ‖grad q‖⁻¹
    let That : EuclideanSpace ℝ (Fin n) := kappa p • grad p
    let T : ℝ × EuclideanSpace ℝ (Fin n) := (0, kappa p • That)
    let L : ℝ × EuclideanSpace ℝ (Fin n) := (1, v p - c p • That)
    fderiv ℝ kappa p L = -((γ + 1) / (γ - 1)) * fderiv ℝ c p T +
      (-(c p)⁻¹ * ⟪That, fderiv ℝ v p L⟫) * kappa p := by
  intro c v grad kappa That T L
  set P := BarotropicEquationOfState.polytropic k γ hk hγ
  have hp := mem_of_mem_nhds hW
  have hρp : (U p).1 ∈ P.domain := by simpa [P] using hU.density_pos hp
  have hdU : HasFDerivAt U (fderiv ℝ U p) p :=
    ((hU.contDiffOn.contDiffAt hW).differentiableAt one_ne_zero).hasFDerivAt
  have hv : HasFDerivAt v ((ContinuousLinearMap.fst ℝ _ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (fderiv ℝ U p))) p := hdU.snd.fst
  have hc : DifferentiableAt ℝ c p :=
    ((P.contDiffOn_soundSpeed.contDiffAt (P.isOpen_domain.mem_nhds hρp)).differentiableAt
      (by simp)).comp p hdU.fst.differentiableAt
  have hcp : 0 < c p := P.soundSpeed_pos hρp
  have key : fderiv ℝ kappa p (1, v p - c p • That) =
      ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T :=
    hu.transport_kappa hW hc hv.differentiableAt hu₂
  -- The momentum equation along `T̂`: `⟪Bv, T̂⟫ = −(2 / (γ − 1)) c T̂(c)`.
  have hmom : ⟪fderiv ℝ v p (1, v p), That⟫ = -(2 / (γ - 1)) * c p * fderiv ℝ c p (0, That) := by
    have h := hU.inner_fderivWithin_velocity_polytropic hk hγ hγ1 hp That
    rw [fderivWithin_of_mem_nhds hW, fderivWithin_of_mem_nhds hW] at h
    rw [hv.fderiv]
    exact h
  have hT : T = kappa p • ((0 : ℝ), That) := by ext <;> simp [T]
  have hL : L = (1, v p) - c p • ((0 : ℝ), That) := by ext <;> simp [L]
  -- `key` is stated for the unfolded value of the local definition `L`.
  rw [show fderiv ℝ kappa p L = ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T from key, hT, hL]
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right, smul_eq_mul]
  rw [real_inner_comm (fderiv ℝ v p (1, v p)) That, hmom]
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ1
  field_simp
  ring

/-- **Plane sound fronts.** For the constant field `(c₀, v₀)` and a unit vector `e`, the function
`u(t, x) = (⟪v₀, e⟫ + c₀) (t − t₀) − ⟪e, x⟫` is an acoustical function on every set of unique
differentiability. Its level sets are the hyperplanes `⟪e, x⟫ = (⟪v₀, e⟫ + c₀) (t − t₀) + const`,
moving in the direction `e` with speed `⟪v₀, e⟫ + c₀`. -/
theorem isAcousticalFunction_const (hW : UniqueDiffOn ℝ W) (c₀ : ℝ) (v₀ : E) {e : E}
    (he : ‖e‖ = 1) (t₀ : ℝ) :
    IsAcousticalFunction (fun _ ↦ (c₀, v₀)) W
      (fun q ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) := by
  set φ : ℝ × E →L[ℝ] ℝ := (⟪v₀, e⟫ + c₀) • ContinuousLinearMap.fst ℝ ℝ E -
    (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hφ : ∀ q, HasFDerivAt (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) φ q := by
    intro q
    have h := (φ.hasFDerivAt (x := q)).add_const (-((⟪v₀, e⟫ + c₀) * t₀))
    convert h using 1
    ext q'
    simp [φ]
    ring
  have hd : ∀ q ∈ W, fderivWithin ℝ (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫)
      W q = φ := fun q hq ↦ (hφ q).hasFDerivWithinAt.fderivWithin (hW q hq)
  have hcomp : φ.comp (ContinuousLinearMap.inr ℝ ℝ E) = -innerSL ℝ e := by
    ext x
    simp [φ]
  have hcd : ContDiff ℝ 1 (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).sub (contDiff_const.inner ℝ contDiff_snd)
  refine ⟨hcd.contDiffOn, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hd q hq, hcomp, neg_ne_zero, ← norm_ne_zero_iff, innerSL_apply_norm, he]
    exact one_ne_zero
  · rw [hd q hq, hcomp, norm_neg, innerSL_apply_norm, he]
    simp [φ, real_inner_comm]

end TauCeti.CompressibleEuler
