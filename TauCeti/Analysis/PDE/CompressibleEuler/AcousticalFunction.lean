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
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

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

/-- The vector `(1, a − r g)` splits as `(1, a) − r (0, g)`. -/
private theorem prod_one_sub_smul (a g : E) (r : ℝ) :
    ((1 : ℝ), a - r • g) = (1, a) - r • ((0 : ℝ), g) := by
  ext <;> simp

/-- The gradient of the spatial part `φ ∘ ι` of a linear form `φ` on `ℝ × E` represents `φ` on
spatial vectors: `⟪∇, w⟫ = φ (0, w)`. -/
private theorem inner_toDual_symm_comp_inr [CompleteSpace E] (φ : ℝ × E →L[ℝ] ℝ) (w : E) :
    ⟪(toDual ℝ E).symm (φ.comp (ContinuousLinearMap.inr ℝ ℝ E)), w⟫ = φ (0, w) := by
  simp [toDual_symm_apply]

/-- The spatial gradient `(toDual ℝ E).symm (du ∘ ι)` of an acoustical function is nonzero. -/
private theorem IsAcousticalFunction.toDual_symm_ne_zero [CompleteSpace E]
    (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)) ≠ 0 := by
  rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map, norm_ne_zero_iff]
  exact hu.fderivWithin_comp_inr_ne_zero p hp

/-- The generator `L = B − c T̂ = (1, v − c κ ∇u)` of the level sets of an acoustical function
is tangent to them: `L u = 0`. Here `∇u` is the gradient of the spatial differential `du ∘ ι`
of `u`, written as `(toDual ℝ E).symm (du ∘ ι)`. At an interior point where `u` is
differentiable, `fderivWithin_of_mem_nhds` and `TauCeti.gradient_slice_right` identify it with the
gradient of `x ↦ u (t, x)` used in `IsAcousticalFunction.transport_kappa`. -/
theorem IsAcousticalFunction.fderivWithin_apply_generator_eq_zero [CompleteSpace E]
    (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    let du := fderivWithin ℝ u W p
    let grad : E := (toDual ℝ E).symm (du.comp (ContinuousLinearMap.inr ℝ ℝ E))
    du (1, (κ p).2 - ((κ p).1 * ‖grad‖⁻¹) • grad) = 0 := by
  intro du grad
  have hgrad : du (0, grad) = ‖grad‖ ^ 2 := by
    rw [← inner_toDual_symm_comp_inr, real_inner_self_eq_norm_sq]
  have hnorm : ‖grad‖ = ‖du.comp (ContinuousLinearMap.inr ℝ ℝ E)‖ :=
    LinearIsometryEquiv.norm_map _ _
  have : ‖grad‖ ≠ 0 := norm_ne_zero_iff.2 (hu.toDual_symm_ne_zero hp)
  rw [prod_one_sub_smul, map_sub, map_smul, hgrad, hu.fderivWithin_apply_eq p hp, ← hnorm,
    smul_eq_mul]
  field_simp
  ring

section Transport

variable [CompleteSpace E]

/-- Differentiating the eikonal equation `du(1, v) = c |∇u|` at an interior point `p` in the
direction `X`, where `N` is the derivative of `|∇u|` at `p`:
`d²u(X)(1, v) + du(0, dv(X)) = dc(X) |∇u| + c N(X)`. -/
private theorem fderiv_eikonal {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {p : ℝ × E} (hW : W ∈ 𝓝 p)
    (hc : DifferentiableAt ℝ c p) (hv : DifferentiableAt ℝ v p) (hu₂ : ContDiffAt ℝ 2 u p)
    {N : ℝ × E →L[ℝ] ℝ} (hN : HasFDerivAt (fun q ↦ ‖gradient (fun x ↦ u (q.1, x)) q.2‖) N p)
    (X : ℝ × E) :
    fderiv ℝ (fderiv ℝ u) p X (1, v p) + fderiv ℝ u p (0, fderiv ℝ v p X) =
      fderiv ℝ c p X * ‖gradient (fun x ↦ u (p.1, x)) p.2‖ + c p * N X := by
  have heik : ∀ᶠ q in 𝓝 p,
      fderiv ℝ u q (1, v q) - c q * ‖gradient (fun x ↦ u (q.1, x)) q.2‖ = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hW, hu₂.eventually (by simp)] with q hq hq₂
    rw [gradient_slice_right (a := q.1) (b := q.2) (hq₂.differentiableAt (by simp)),
      LinearIsometryEquiv.norm_map, Prod.mk.eta, ← fderivWithin_of_mem_nhds hq, sub_eq_zero]
    exact hu.fderivWithin_apply_eq q (mem_of_mem_nhds hq)
  have hF := ((hu₂.hasFDerivAt_fderiv le_rfl).clm_apply
    ((hasFDerivAt_const 1 p).prodMk hv.hasFDerivAt)).sub (hc.hasFDerivAt.mul hN)
  have key := congrArg (fun φ : ℝ × E →L[ℝ] ℝ ↦ φ X)
    (hF.unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq heik))
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul] at key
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
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
    (hu₂.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  -- The second derivative of `u` at `p` and its symmetry.
  have hD := hu₂.hasFDerivAt_fderiv le_rfl
  have hsymm := second_derivative_symmetric_of_eventually
    (hdiff.mono fun q hq ↦ hq.hasFDerivAt) hD
  have hgp : grad p = (toDual ℝ E).symm ((fderiv ℝ u p).comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
    gradient_slice_right hdiff.self_of_nhds
  have hinner (w : E) : ⟪grad p, w⟫ = fderiv ℝ u p (0, w) := by
    rw [hgp, inner_toDual_symm_comp_inr]
  have hg : grad p ≠ 0 := by
    rw [hgp, ← fderivWithin_of_mem_nhds hW]
    exact hu.toDual_symm_ne_zero (mem_of_mem_nhds hW)
  -- The derivatives of `|∇u|` and of `κ = |∇u|⁻¹` at `p`.
  have hN := (hasFDerivAt_gradient_slice_right hdiff hD).norm_sq.sqrt (by simpa using hg)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at hN
  have hK : HasFDerivAt kappa _ p := (hasDerivAt_inv (norm_ne_zero_iff.2 hg)).comp_hasFDerivAt p hN
  have key := fderiv_eikonal hu hW hc hv hu₂ hN (0, grad p)
  rw [hK.fderiv]
  simp only [That, T, kappa, grad] at hg hinner key ⊢
  generalize gradient (fun x ↦ u (p.1, x)) p.2 = g at hg hinner key ⊢
  have hdual (φ : E →L[ℝ] ℝ) : ⟪g, (toDual ℝ E).symm φ⟫ = φ g := by
    rw [real_inner_comm, toDual_symm_apply]
  simp only [one_div, mul_inv_rev, LinearIsometryEquiv.toContinuousLinearEquiv_symm, neg_smul,
    neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, coe_innerSL_apply, nsmul_eq_mul,
    ContinuousLinearMap.inr_apply, Nat.cast_ofNat, smul_eq_mul, hdual] at key ⊢
  have hL : ((1 : ℝ), v p - c p • ‖g‖⁻¹ • g) = (1, v p) - (c p * ‖g‖⁻¹) • ((0 : ℝ), g) := by
    rw [smul_smul, prod_one_sub_smul]
  have hT : ((0 : ℝ), ‖g‖⁻¹ • ‖g‖⁻¹ • g) = (‖g‖⁻¹ ^ 2) • ((0 : ℝ), g) := by
    ext <;> simp [smul_smul, sq]
  rw [← hinner] at key
  rw [hsymm, hL, hT]
  simp only [map_sub, map_smul, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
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
    rw [hv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simpa only [c, v, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using h
  have hT : T = kappa p • ((0 : ℝ), That) := by ext <;> simp [T]
  have hL : L = (1, v p) - c p • ((0 : ℝ), That) := prod_one_sub_smul _ _ _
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
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', coe_innerSL_apply, φ]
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
