/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.CompressibleEuler.EquationOfState
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Classical solutions of the compressible Euler equations

A fluid field on the Galilean spacetime `ℝ × ℝⁿ` is a map `U = (ρ, v, s)` to densities,
velocities and entropies. Given an equation of state with pressure `P`, it is a classical solution
of the full compressible Euler system on a set `D` of spacetime when it is `C¹` on `D`, its
density–entropy pairs are admissible, and at every point of `D`

    Bρ = −ρ div v,        ⟪Bv, w⟫ = −ρ⁻¹ ∂_w (P(ρ, s))  for every `w`,        Bs = 0,

where `B = ∂ₜ + v · ∇` is the material derivative. All derivatives are taken within `D`, which is
required to be a set of unique differentiability, so that derivatives up to the boundary of a
relatively open subset of a half-space are meaningful. The material derivative at `q` is the
derivative of `U` within `D` at `q` applied to the spacetime vector `(1, v(q))`.

The main results are:

* `TauCeti.CompressibleEuler.fderivWithin_add_sum_fderivWithin_mul_eq`: the identity
  `∂ₜ f + div (f v) = B f + f div v` relating the conservative and material forms of a transported
  scalar density;
* `TauCeti.CompressibleEuler.EquationOfState.isSolution_iff_conservative`: a `C¹` field with
  admissible states is a classical solution exactly when it satisfies the conservation laws
  `∂ₜ ρ + div (ρ v) = 0`, `∂ₜ (ρ vʷ) + div (ρ vʷ v) + ∂_w P = 0` for every `w` (with
  `vʷ = ⟪v, w⟫`), and `∂ₜ (ρ s) + div (ρ s v) = 0`;
* restriction to smaller sets, spacetime translates (in particular the translates by a period
  lattice), constant states, and the expanding flow `ρ = ρ₀ (1 + t)⁻ⁿ`, `v = x / (1 + t)`, which is
  a solution for every equation of state.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*,
equations (1.4), (1.10) and (2.1)–(2.3), and Leonardo Abbrescia and Jared Speck,
*The emergence of the singular boundary from the crease in 3D compressible Euler flow*,
equations (1.1)–(1.2).
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

/-- **Conservative and material forms of a transported density.** For a scalar field `f` and a
velocity field `v` on spacetime, both differentiable within `D` at `q`,
`∂ₜ f + div (f v) = B f + f div v`, where `B = ∂ₜ + v · ∇` is the material derivative along `v`
and all derivatives are taken within `D`. -/
theorem fderivWithin_add_sum_fderivWithin_mul_eq {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hD : UniqueDiffWithinAt ℝ D q)
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableWithinAt ℝ f D q) (hv : DifferentiableWithinAt ℝ v D q) :
    fderivWithin ℝ f D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ f r * v r j) D q (0, EuclideanSpace.single j 1) =
      fderivWithin ℝ f D q (1, v q) +
        f q * ∑ j, fderivWithin ℝ v D q (0, EuclideanSpace.single j 1) j := by
  have hmul (j : Fin n) :
      fderivWithin ℝ (fun r ↦ f r * v r j) D q (0, EuclideanSpace.single j 1) =
        f q * fderivWithin ℝ v D q (0, EuclideanSpace.single j 1) j +
          v q j * fderivWithin ℝ f D q (0, EuclideanSpace.single j 1) := by
    have hvj : HasFDerivWithinAt (fun r ↦ v r j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderivWithin ℝ v D q)) D q :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasFDerivWithinAt q hv.hasFDerivWithinAt
    rw [fderivWithin_fun_mul hD hf hvj.differentiableWithinAt, hvj.fderivWithin hD]
    simp
  -- Expand `(0, v q)` in the coordinate directions `(0, eⱼ)`.
  have hsum : ∑ j, v q j * fderivWithin ℝ f D q (0, EuclideanSpace.single j 1) =
      fderivWithin ℝ f D q (0, v q) := by
    have := congrArg ((fderivWithin ℝ f D q).comp (ContinuousLinearMap.inr ℝ ℝ _))
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v q))
    simpa [map_sum] using this
  have hsplit : fderivWithin ℝ f D q (1, v q) =
      fderivWithin ℝ f D q (1, 0) + fderivWithin ℝ f D q (0, v q) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp_rw [hmul, Finset.sum_add_distrib, hsum, ← Finset.mul_sum, hsplit]
  ring

/-! ### Flux balances of a fluid field -/

section FluxBalance

variable {D : Set (ℝ × EuclideanSpace ℝ (Fin n))} {q : ℝ × EuclideanSpace ℝ (Fin n)}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- The derivative of the density of a fluid field is the density component of the derivative of
the field. -/
private theorem fderivWithin_density_apply (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) (x : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ (U r).1) D q x = (fderivWithin ℝ U D q x).1 := by
  rw [fderivWithin.fst hq hU]
  rfl

/-- The derivative of the velocity of a fluid field is the velocity component of the derivative
of the field. -/
private theorem fderivWithin_velocity_apply (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) (x : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ (U r).2.1) D q x = (fderivWithin ℝ U D q x).2.1 := by
  rw [fderivWithin.fst hq hU.snd, fderivWithin.snd hq hU]
  rfl

/-- The derivative of the entropy of a fluid field is the entropy component of the derivative of
the field. -/
private theorem fderivWithin_entropy_apply (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) (x : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ (U r).2.2) D q x = (fderivWithin ℝ U D q x).2.2 := by
  rw [fderivWithin.snd hq hU.snd, fderivWithin.snd hq hU]
  rfl

/-- The mass flux balance `∂ₜ ρ + div (ρ v)` equals `Bρ + ρ div v`. -/
theorem fderivWithin_density_add_sum_eq (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) :
    fderivWithin ℝ (fun r ↦ (U r).1) D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.1 j) D q (0, EuclideanSpace.single j 1) =
      (fderivWithin ℝ U D q (1, (U q).2.1)).1 +
        (U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i := by
  rw [fderivWithin_add_sum_fderivWithin_mul_eq (v := fun r ↦ (U r).2.1) hq hU.fst hU.snd.fst]
  simp only [fderivWithin_density_apply hq hU, fderivWithin_velocity_apply hq hU]

/-- The momentum flux balance along `w`, `∂ₜ (ρ vʷ) + div (ρ vʷ v)` with `vʷ = ⟪v, w⟫`, equals
`vʷ (Bρ + ρ div v) + ρ ⟪Bv, w⟫`. -/
theorem fderivWithin_momentum_add_sum_eq (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) (w : EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫) D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫ * (U r).2.1 j) D q
          (0, EuclideanSpace.single j 1) =
      ⟪(U q).2.1, w⟫ * ((fderivWithin ℝ U D q (1, (U q).2.1)).1 +
          (U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i) +
        (U q).1 * ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ := by
  have hw : HasFDerivWithinAt (fun r ↦ ⟪(U r).2.1, w⟫)
      ((innerSL ℝ w).comp (fderivWithin ℝ (fun r ↦ (U r).2.1) D q)) D q := by
    have h := (innerSL ℝ w).hasFDerivAt.comp_hasFDerivWithinAt q hU.snd.fst.hasFDerivWithinAt
    rwa [show (innerSL ℝ w ∘ fun r ↦ (U r).2.1) = fun r ↦ ⟪(U r).2.1, w⟫ from
      funext fun r ↦ by simp [real_inner_comm]] at h
  have hm : DifferentiableWithinAt ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫) D q :=
    hU.fst.mul hw.differentiableWithinAt
  rw [fderivWithin_add_sum_fderivWithin_mul_eq (v := fun r ↦ (U r).2.1) hq hm hU.snd.fst,
    fderivWithin_fun_mul hq hU.fst hw.differentiableWithinAt, hw.fderivWithin hq]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    fderivWithin_density_apply hq hU, fderivWithin_velocity_apply hq hU, real_inner_comm w]
  ring

/-- The entropy flux balance `∂ₜ (ρ s) + div (ρ s v)` equals `s (Bρ + ρ div v) + ρ Bs`. -/
theorem fderivWithin_entropy_add_sum_eq (hq : UniqueDiffWithinAt ℝ D q)
    (hU : DifferentiableWithinAt ℝ U D q) :
    fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2) D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2 * (U r).2.1 j) D q
          (0, EuclideanSpace.single j 1) =
      (U q).2.2 * ((fderivWithin ℝ U D q (1, (U q).2.1)).1 +
          (U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i) +
        (U q).1 * (fderivWithin ℝ U D q (1, (U q).2.1)).2.2 := by
  have hm : DifferentiableWithinAt ℝ (fun r ↦ (U r).1 * (U r).2.2) D q := hU.fst.mul hU.snd.snd
  rw [fderivWithin_add_sum_fderivWithin_mul_eq (v := fun r ↦ (U r).2.1) hq hm hU.snd.fst,
    fderivWithin_fun_mul hq hU.fst hU.snd.snd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderivWithin_density_apply hq hU, fderivWithin_velocity_apply hq hU,
    fderivWithin_entropy_apply hq hU]
  ring

end FluxBalance

namespace EquationOfState

variable (e : EquationOfState)

/-- A classical solution of the full compressible Euler system on a spacetime set `D` for the
equation of state `e`. The fluid field `U = (ρ, v, s)` is `C¹` on `D` with admissible
density–entropy pairs, and with `B = ∂ₜ + v · ∇` the material derivative,
`Bρ = −ρ div v`, `⟪Bv, w⟫ = −ρ⁻¹ ∂_w (P(ρ, s))` for every spatial vector `w`, and `Bs = 0`.
All derivatives are taken within `D`; the material derivative of `U` at `q` is its derivative
within `D` applied to `(1, v(q))`. -/
structure IsSolution (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : Prop where
  /-- At each point of `D` its tangent cone spans spacetime, so derivatives within `D` are
  unique. -/
  uniqueDiffOn : UniqueDiffOn ℝ D
  /-- The fluid field is continuously differentiable on `D`. -/
  contDiffOn : ContDiffOn ℝ 1 U D
  /-- The density–entropy pairs of the field are admissible states. -/
  mem_domain : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain
  /-- Conservation of mass in material form, `Bρ = −ρ div v`. -/
  mass : ∀ q ∈ D, (fderivWithin ℝ U D q (1, (U q).2.1)).1 =
    -(U q).1 * ∑ i, (fderivWithin ℝ U D q (0, EuclideanSpace.single i 1)).2.1 i
  /-- Conservation of momentum in material form, `⟪Bv, w⟫ = −ρ⁻¹ ∂_w (P(ρ, s))`. -/
  momentum : ∀ q ∈ D, ∀ w : EuclideanSpace ℝ (Fin n),
    ⟪(fderivWithin ℝ U D q (1, (U q).2.1)).2.1, w⟫ =
      -((U q).1)⁻¹ * fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w)
  /-- The entropy is transported by the flow, `Bs = 0`. -/
  entropy : ∀ q ∈ D, (fderivWithin ℝ U D q (1, (U q).2.1)).2.2 = 0

variable {e} {D D' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- The density of a classical solution is positive. -/
theorem IsSolution.density_pos (h : e.IsSolution D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ D) : 0 < (U q).1 :=
  (e.domain_subset (h.mem_domain q hq)).1

/-- The pressure along a classical solution is `C¹`. -/
theorem IsSolution.contDiffOn_pressure (h : e.IsSolution D U) :
    ContDiffOn ℝ 1 (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D :=
  (e.contDiffOn_pressure.of_le (by simp)).comp
    ((contDiff_fst.comp_contDiffOn h.contDiffOn).prodMk (contDiff_snd.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn h.contDiffOn))) h.mem_domain

/-- A classical solution restricts to a classical solution on every subset of unique
differentiability. -/
theorem IsSolution.mono (h : e.IsSolution D U) (hD' : UniqueDiffOn ℝ D') (hsub : D' ⊆ D) :
    e.IsSolution D' U := by
  have hU (q) (hq : q ∈ D') : fderivWithin ℝ U D' q = fderivWithin ℝ U D q :=
    fderivWithin_subset hsub (hD' q hq)
      ((h.contDiffOn.differentiableOn one_ne_zero) q (hsub hq))
  have hP (q) (hq : q ∈ D') :
      fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D' q =
        fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q :=
    fderivWithin_subset hsub (hD' q hq)
      ((h.contDiffOn_pressure.differentiableOn one_ne_zero) q (hsub hq))
  refine ⟨hD', h.contDiffOn.mono hsub, fun q hq ↦ h.mem_domain q (hsub hq), fun q hq ↦ ?_,
    fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · simpa only [hU q hq] using h.mass q (hsub hq)
  · simpa only [hU q hq, hP q hq] using h.momentum q (hsub hq) w
  · simpa only [hU q hq] using h.entropy q (hsub hq)

/-- The translate `q ↦ U (q - a)` of a classical solution on `D` by a spacetime vector `a` is a
classical solution on `a +ᵥ D`. Spatial translates by the elements of a period lattice are the
case `a = (0, λ)`. -/
theorem IsSolution.comp_sub (h : e.IsSolution D U) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution (a +ᵥ D) (fun q ↦ U (q - a)) := by
  have hmem {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ a +ᵥ D) : q - a ∈ D := by
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hq
    exact hq
  have hD : -a +ᵥ (a +ᵥ D) = D := neg_vadd_vadd a D
  have hU (q : ℝ × EuclideanSpace ℝ (Fin n)) :
      fderivWithin ℝ (fun r ↦ U (r - a)) (a +ᵥ D) q = fderivWithin ℝ U D (q - a) := by
    rw [fderivWithin_comp_sub, hD]
  have hP (q : ℝ × EuclideanSpace ℝ (Fin n)) :
      fderivWithin ℝ (fun r ↦ e.pressure ((U (r - a)).1, (U (r - a)).2.2)) (a +ᵥ D) q =
        fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D (q - a) := by
    rw [fderivWithin_comp_sub (f := fun r ↦ e.pressure ((U r).1, (U r).2.2)), hD]
  refine ⟨?_, ?_, fun q hq ↦ h.mem_domain _ (hmem hq), fun q hq ↦ ?_, fun q hq w ↦ ?_,
    fun q hq ↦ ?_⟩
  · rw [← image_vadd]
    exact h.uniqueDiffOn.image (fun _ _ ↦ ((hasFDerivAt_id _).const_add a).hasFDerivWithinAt)
      fun _ _ ↦ Function.surjective_id.denseRange
  · exact h.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hq ↦ hmem hq
  · simpa only [hU q] using h.mass _ (hmem hq)
  · simpa only [hU q, hP q] using h.momentum _ (hmem hq) w
  · simpa only [hU q] using h.entropy _ (hmem hq)

/-- A constant state with admissible density and entropy is a classical solution on every set of
unique differentiability. -/
theorem isSolution_const (hD : UniqueDiffOn ℝ D) {ρ s : ℝ} (v : EuclideanSpace ℝ (Fin n))
    (hz : (ρ, s) ∈ e.domain) : e.IsSolution D (fun _ ↦ (ρ, v, s)) :=
  ⟨hD, contDiffOn_const, fun _ _ ↦ hz, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun _ _ ↦ by simp⟩

/-- The derivative of the expanding flow `(ρ₀ / (1 + t) ^ n, x / (1 + t), s₀)` at `(t, x)` with
`1 + t ≠ 0`, applied to a spacetime vector `y`. -/
private theorem fderivWithin_expandingFlow_apply {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : UniqueDiffWithinAt ℝ D q) (h1 : 1 + q.1 ≠ 0)
    (ρ₀ s₀ : ℝ) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
    fderivWithin ℝ (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) D q y =
      (-(n * ρ₀ / (1 + q.1) ^ (n + 1)) * y.1,
        (1 + q.1)⁻¹ • y.2 - (y.1 / (1 + q.1) ^ 2) • q.2, 0) := by
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hρ := ((((hasDerivAt_id q.1).const_add 1).pow n).inv (pow_ne_zero n h1)).const_mul
    ρ₀ |>.hasFDerivAt.comp q hfst
  have hv := ((((hasDerivAt_id q.1).const_add 1).inv h1).hasFDerivAt.comp q hfst).smul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hL : fderivWithin ℝ (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) D q = _ :=
    (hρ.prodMk (hv.prodMk (hasFDerivAt_const s₀ q))).hasFDerivWithinAt.fderivWithin hq
  rw [hL]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · cases n with
    | zero => simp
    | succ m =>
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
      simp
      field_simp
      ring
  · simp only [ContinuousLinearMap.prod_apply]
    simp
    module

/-- **The expanding flow.** For every equation of state, the field `ρ = ρ₀ (1 + t)⁻ⁿ`,
`v = x / (1 + t)`, `s = s₀` is a classical solution on every set of unique differentiability
avoiding the time `t = -1` on which the density–entropy pairs are admissible. The density is
spatially constant, so the pressure exerts no force, and the velocity is transported along its
own straight trajectories `x = (1 + t) x₀`. -/
theorem isSolution_expandingFlow (hD : UniqueDiffOn ℝ D) (ht : ∀ q ∈ D, 1 + q.1 ≠ 0)
    {ρ₀ s₀ : ℝ} (hmem : ∀ q ∈ D, (ρ₀ / (1 + q.1) ^ n, s₀) ∈ e.domain) :
    e.IsSolution D (fun q ↦ (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) := by
  have hU (q) (hq : q ∈ D) := fderivWithin_expandingFlow_apply (hD q hq) (ht q hq) ρ₀ s₀
  refine ⟨hD, fun q hq ↦ ?_, hmem, fun q hq ↦ ?_, fun q hq w ↦ ?_, fun q hq ↦ ?_⟩
  · have h1 := ht q hq
    have : ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (ρ₀ / (1 + q.1) ^ n, (1 + q.1)⁻¹ • q.2, s₀)) q := by
      fun_prop (disch := simp [h1])
    exact this.contDiffWithinAt
  · simp only [hU q hq]
    simp
    field_simp
    ring
  · have h1 := ht q hq
    have hφ : DifferentiableAt ℝ (fun t ↦ e.pressure (ρ₀ / (1 + t) ^ n, s₀)) q.1 :=
      ((e.contDiffOn_pressure.contDiffAt (e.isOpen_domain.mem_nhds (hmem q hq))).differentiableAt
        (by simp)).comp q.1 (by fun_prop (disch := simp [h1]))
    have hP : fderivWithin ℝ (fun r ↦ e.pressure (ρ₀ / (1 + r.1) ^ n, s₀)) D q (0, w) = 0 := by
      have hL : fderivWithin ℝ (fun r ↦ e.pressure (ρ₀ / (1 + r.1) ^ n, s₀)) D q = _ :=
        (hφ.hasFDerivAt.comp q (hasFDerivAt_fst (p := q))).hasFDerivWithinAt.fderivWithin
          (hD q hq)
      simp [hL]
    dsimp only
    rw [hP, hU q hq]
    simp only [div_eq_mul_inv, one_mul, smul_smul, ← sub_smul, mul_zero]
    rw [← mul_inv, ← sq, sub_self, zero_smul, inner_zero_left]
  · simp [hU q hq]

/-- **Conservative form of the compressible Euler system.** A `C¹` fluid field with admissible
states on a set of unique differentiability is a classical solution exactly when it satisfies
the conservation laws of mass, momentum and entropy:
`∂ₜ ρ + div (ρ v) = 0`, `∂ₜ (ρ vʷ) + div (ρ vʷ v) + ∂_w P = 0` for every spatial vector `w`, where
`vʷ = ⟪v, w⟫`, and `∂ₜ (ρ s) + div (ρ s v) = 0`. -/
theorem isSolution_iff_conservative (hD : UniqueDiffOn ℝ D) (hU : ContDiffOn ℝ 1 U D)
    (hmem : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain) :
    e.IsSolution D U ↔ ∀ q ∈ D,
      fderivWithin ℝ (fun r ↦ (U r).1) D q (1, 0) +
          ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.1 j) D q
            (0, EuclideanSpace.single j 1) = 0 ∧
        (∀ w : EuclideanSpace ℝ (Fin n),
          fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫) D q (1, 0) +
            ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * ⟪(U r).2.1, w⟫ * (U r).2.1 j) D q
              (0, EuclideanSpace.single j 1) +
            fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (0, w) = 0) ∧
        fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2) D q (1, 0) +
          ∑ j, fderivWithin ℝ (fun r ↦ (U r).1 * (U r).2.2 * (U r).2.1 j) D q
            (0, EuclideanSpace.single j 1) = 0 := by
  have hdiff := hU.differentiableOn one_ne_zero
  refine ⟨fun h q hq ↦ ?_, fun h ↦ ⟨hD, hU, hmem, fun q hq ↦ ?_, fun q hq w ↦ ?_, fun q hq ↦ ?_⟩⟩
  · have hρ : 0 < (U q).1 := (e.domain_subset (hmem q hq)).1
    rw [fderivWithin_density_add_sum_eq (hD q hq) (hdiff q hq),
      fderivWithin_entropy_add_sum_eq (hD q hq) (hdiff q hq), h.mass q hq, h.entropy q hq]
    refine ⟨by ring, fun w ↦ ?_, by ring⟩
    rw [fderivWithin_momentum_add_sum_eq (hD q hq) (hdiff q hq), h.mass q hq, h.momentum q hq w]
    field_simp
    ring
  · have := (h q hq).1
    rw [fderivWithin_density_add_sum_eq (hD q hq) (hdiff q hq)] at this
    linarith
  · have hρ : 0 < (U q).1 := (e.domain_subset (hmem q hq)).1
    have hmass := (h q hq).1
    have hmom := (h q hq).2.1 w
    rw [fderivWithin_density_add_sum_eq (hD q hq) (hdiff q hq)] at hmass
    rw [fderivWithin_momentum_add_sum_eq (hD q hq) (hdiff q hq), hmass] at hmom
    field_simp
    linarith
  · have hρ : 0 < (U q).1 := (e.domain_subset (hmem q hq)).1
    have hmass := (h q hq).1
    have hent := (h q hq).2.2
    rw [fderivWithin_density_add_sum_eq (hD q hq) (hdiff q hq)] at hmass
    rw [fderivWithin_entropy_add_sum_eq (hD q hq) (hdiff q hq), hmass, mul_zero, zero_add]
      at hent
    exact (mul_eq_zero.1 hent).resolve_left hρ.ne'

end EquationOfState

end TauCeti.CompressibleEuler
