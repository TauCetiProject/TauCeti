/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Isoperimetric
public import TauCeti.Geometry.Symplectic.Lagrangian.TubePrimitive
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Radial
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Power decay of energy at a boundary puncture with curved boundary

Let `x₀` be a point of the real axis and let `u` solve `∂ₜu = J(u) ∂ₛu` on the punctured closed
half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, with derivatives taken within the closed upper
half-plane, mapping the real axis into a set `L ⊆ V`. In the flat model of
`TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.Decay`, `L` is a subspace on which a
constant symplectic form vanishes. Here `L` is arbitrary, for instance a curved totally real
submanifold, and the symplectic form is replaced by the exterior derivative of a primitive `β`
adapted to `L`: a one-form, `C¹` on an open set `U` containing the image of `u`, such that

* `β` is small near `L`: `‖β_q‖ ≤ C dist(q, L)` on `U`, so in particular `β` vanishes on `L ∩ U`;
* `dβ` uniformly tames `J` along `u`: `c ‖v‖² ≤ dβ_{u z}(v, J(u z) v)`.

For a compact totally real submanifold `L` orthogonal to its image under `J`, the tube primitive
of `L` has these properties on a thickening of `L`
(`TauCeti.exists_tubePrimitive_comp_nearestPoint`). Write
`E(r) = ∫_{{0 ≤ im z} ∩ B_r(x₀)} ‖∂ₛu‖²` for the energy of the half-disc of radius `r`, measured in
any norm on `V`, and suppose that it is finite.

* **The action of an arc starting on `L`.** An arc `γ` on `[a, b]` starting in `L` stays within its
  length `ℓ` of `L`, so its action `∫ β_γ(γ')` is at most `C ℓ² ≤ C (b - a) ∫ ‖γ'‖²`
  (`TauCeti.abs_integral_apply_le_mul_integral_norm_sq_of_infDist`). This replaces the
  isoperimetric inequality of the flat model.
* **Boundary control.** By Green's formula for `u^*β`
  (`TauCeti.integral_extDeriv_pullback_upperHalfAnnulus`), the taming bound and the vanishing of
  `β` on `L`, which kills the diameter terms, the energy of a half-annulus is controlled by the
  densities of its two boundary half-circles
  (`TauCeti.mul_integral_norm_fderivWithin_one_sq_upperHalfAnnulus_le_of_infDist`), and the
  energy of a punctured half-disc by that of its outer half-circle alone:
  `c E(r) ≤ π C (1 + M)² r (r ∫₀^π ‖∂ₛu(x₀ + r e^{iθ})‖² dθ)`
  (`TauCeti.mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_infDist`), with `M` a bound
  for `‖J(u)‖`. The inner boundary term disappears in the limit because `E` is finite.
* **The Euler inequality.** Hence `c E(r) ≤ π C (1 + M)² r E'(r)`
  (`TauCeti.mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv_of_infDist`).
* **Power decay.** So `E(r) ≤ E(b) (r / b)^μ` for `0 < r ≤ b < R`, with
  `μ = c / (π C (1 + M)²)`
  (`TauCeti.integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_infDist`).
* **Totally real boundary.** For a compact `C³` embedded submanifold `L` of a finite-dimensional
  inner product space, totally real for `J` and orthogonal to its image, there are a thickening of
  `L` and a constant `κ > 0` such that every finite-energy solution with boundary on `L` whose
  punctured half-disc maps into the thickening satisfies `E(r) ≤ E(b) (r / b)^(κ / (1 + M)²)`
  (`TauCeti.exists_forall_integral_norm_fderivWithin_one_sq_inter_ball_le_rpow`).

These are the energy-decay steps of the removal of boundary punctures of finite-energy holomorphic
curves with boundary on a curved totally real submanifold. That the half-disc maps into the
thickening is an assumption here; in the removal argument it is supplied, for small enough radius,
by the shrinking of the boundary half-circles about the puncture.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.5 (removal of singularities at boundary
  punctures with totally real boundary conditions, and the primitive on a tube around the
  boundary).
-/

public section

open Complex MeasureTheory Metric Set Filter
open scoped Real Topology Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The action of an arc starting on `L`.** Let `β` be a one-form bounded by `C ≥ 0` times the
distance to a set `L` along an arc `γ` on `[a, b]` with continuous derivative `γ'`, starting in
`L`. Then the action `∫ β_γ(γ')` of the arc is at most `C (b - a)` times its energy
`∫ ‖γ'‖²`. -/
theorem abs_integral_apply_le_mul_integral_norm_sq_of_infDist
    {β : V → V [⋀^Fin 1]→L[ℝ] ℝ} {L : Set V} {C : ℝ} (hC : 0 ≤ C) {γ γ' : ℝ → V} {a b : ℝ}
    (hab : a ≤ b) (hγc : ContinuousOn γ (Icc a b)) (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc a b)) (ha : γ a ∈ L)
    (hβ : ∀ t ∈ Icc a b, ‖β (γ t)‖ ≤ C * infDist (γ t) L) :
    |∫ t in a..b, β (γ t) (fun _ ↦ γ' t)| ≤ C * (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
  set ℓ := ∫ t in a..b, ‖γ' t‖
  have hint (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable (fun s ↦ ‖γ' s‖) volume a t :=
    (hγ'.norm.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  -- The arc stays within its length of its starting point, hence of `L`.
  have hdist (t : ℝ) (ht : t ∈ Icc a b) : infDist (γ t) L ≤ ℓ := by
    refine (infDist_le_dist_of_mem ha).trans ?_
    rw [dist_eq_norm]
    refine (norm_sub_le_integral_of_norm_deriv_le_of_le ht.1
      (hγc.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hγ s ⟨hs.1, hs.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
      (ae_of_all _ fun s hs ↦ by rw [(hγ s ⟨hs.1, hs.2.trans_le ht.2⟩).deriv]) (hint t ht)).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ ↦ norm_nonneg _) (hint b ⟨hab, le_rfl⟩)
  -- So the action is at most `C ℓ²`.
  have haction : |∫ t in a..b, β (γ t) (fun _ ↦ γ' t)| ≤ C * ℓ * ℓ := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht ↦ ?_)
      ((hint b ⟨hab, le_rfl⟩).const_mul _)
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    calc ‖β (γ t) (fun _ ↦ γ' t)‖ ≤ ‖β (γ t)‖ * ‖γ' t‖ := by
          simpa using (β (γ t)).le_opNorm (fun _ ↦ γ' t)
      _ ≤ C * ℓ * ‖γ' t‖ := by
          gcongr
          exact (hβ t ht').trans (mul_le_mul_of_nonneg_left (hdist t ht') hC)
  -- The Cauchy–Schwarz inequality `ℓ² ≤ (b - a) ∫ ‖γ'‖²`.
  have hCS : ℓ * ℓ ≤ (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
    have h := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume)
      (fun t ↦ ‖γ' t‖) (Ioc a b) measure_Ioc_lt_top.ne
      ((hγ'.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [Real.volume_real_Ioc_of_le hab, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le hab] at h
    nlinarith
  calc _ ≤ C * ℓ * ℓ := haction
    _ = C * (ℓ * ℓ) := by ring
    _ ≤ C * ((b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2) := mul_le_mul_of_nonneg_left hCS hC
    _ = _ := by ring

/-- The action of a boundary half-circle `θ ↦ u (x₀ + r e^{iθ})`, `0 ≤ θ ≤ π`, of a map that is
`C¹` up to the real axis, with derivatives within the closed upper half-plane, and sends the real
axis into `L`, is at most `π C` times the energy of the half-circle, for a one-form `β` bounded by
`C` times the distance to `L` along it. -/
private theorem abs_integral_apply_fderivWithin_circleMap_le {β : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {L : Set V} {C : ℝ} (hC : 0 ≤ C) {u : ℂ → V} {x₀ : ℂ} {O : Set ℂ} (hO : IsOpen O) {r : ℝ}
    (hr : 0 ≤ r) (hx₀ : x₀.im = 0) (hrO : ∀ θ ∈ Icc 0 π, circleMap x₀ r θ ∈ O)
    (hu : ContDiffOn ℝ 1 u ({z : ℂ | 0 ≤ z.im} ∩ O)) (huL : ∀ z ∈ O, z.im = 0 → u z ∈ L)
    (hβ : ∀ θ ∈ Icc 0 π, ‖β (u (circleMap x₀ r θ))‖ ≤ C * infDist (u (circleMap x₀ r θ)) L) :
    |∫ θ in 0..π, β (u (circleMap x₀ r θ))
      (fun _ ↦ fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) (circleMap 0 r θ * I))| ≤
      C * π * ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ)
        (circleMap 0 r θ * I)‖ ^ 2 := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  set Du := fderivWithin ℝ u H
  have hDu : ContinuousOn Du (H ∩ O) :=
    hu.continuousOn_fderivWithin_of_inter (uniqueDiffOn_setOfPred_le_im _) hO le_rfl
  have hmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap x₀ r θ ∈ H ∩ O := by
    refine ⟨?_, hrO θ hθ⟩
    simpa only [H, mem_ofPred_eq, hx₀] using
      (circleMap_mem_upperHalfAnnulus (z₀ := x₀) hr ⟨le_rfl, le_rfl⟩ hθ).1
  have hcm : Continuous fun θ ↦ circleMap x₀ r θ := continuous_circleMap x₀ r
  -- Inside the half-plane the one-sided derivative is the derivative.
  have hγd (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : HasDerivAt (fun θ ↦ u (circleMap x₀ r θ))
      (Du (circleMap x₀ r θ) (circleMap 0 r θ * I)) θ := by
    have hHO : ∀ᶠ t in 𝓝 θ, circleMap x₀ r t ∈ H ∩ O :=
      Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2) fun t ht ↦ hmem t (Ioo_subset_Icc_self ht)
    have hd :=
      ((hu.differentiableOn one_ne_zero) _ (hmem θ (Ioo_subset_Icc_self hθ))).hasFDerivWithinAt
    rw [fderivWithin_inter (hO.mem_nhds (hrO θ (Ioo_subset_Icc_self hθ)))] at hd
    exact hd.comp_hasDerivAt θ (hasDerivAt_circleMap x₀ r θ) hHO
  have h := abs_integral_apply_le_mul_integral_norm_sq_of_infDist hC Real.pi_pos.le
    (hu.continuousOn.comp hcm.continuousOn hmem) hγd
    ((hDu.comp hcm.continuousOn hmem).clm_apply
      ((continuous_circleMap 0 r).mul continuous_const).continuousOn)
    (huL _ (hrO 0 ⟨le_rfl, Real.pi_pos.le⟩) (by simp [circleMap, hx₀])) hβ
  rwa [sub_zero] at h

/-- Green's formula for `u^*β` on the closed upper half `S` of the annulus of radii `0 ≤ a ≤ b`
about a point `x₀` of the real axis, when `u` maps the diameter into a set `L` at whose points `β`
vanishes: the diameter terms drop out, and the integral of `u^*dβ` over `S` is the outer minus the
inner half-circle action. -/
private theorem integral_extDeriv_pullback_upperHalfAnnulus_eq_sub {u : ℂ → V}
    {β : V → V [⋀^Fin 1]→L[ℝ] ℝ} {U L : Set V} {x₀ : ℂ} {O : Set ℂ} {a b : ℝ} (hU : IsOpen U)
    (hβ : ContDiffOn ℝ 1 β U) (hβ₀ : ∀ q ∈ U, q ∈ L → β q = 0) (ha : 0 ≤ a) (hab : a ≤ b)
    (hx₀ : x₀.im = 0) (hO : IsOpen O)
    (hSO : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | 0 ≤ z.im} ∩ O))
    (huU : MapsTo u {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} U)
    (huL : ∀ z ∈ O, z.im = 0 → u z ∈ L) :
    ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
      extDeriv β (u z) ![fderivWithin ℝ u {z | 0 ≤ z.im} z 1, fderivWithin ℝ u {z | 0 ≤ z.im} z I] =
      (∫ θ in 0..π, β (u (circleMap x₀ b θ))
        (fun _ ↦ fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ b θ) (circleMap 0 b θ * I))) -
      ∫ θ in 0..π, β (u (circleMap x₀ a θ))
        (fun _ ↦ fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ a θ) (circleMap 0 a θ * I)) := by
  set S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}
  set Du := fderivWithin ℝ u {z | 0 ≤ z.im}
  have hdiam (ε : ℝ) (hε : |ε| = 1) :
      ∫ r in a..b, β (u (x₀ + ε * r)) (fun _ ↦ Du (x₀ + ε * r) 1) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    have hS : x₀ + ε * s ∈ S :=
      ⟨by simp [hx₀], by simpa [hε, abs_of_nonneg (ha.trans hs.1)] using hs⟩
    simp [hβ₀ _ (huU hS) (huL _ (hSO hS) (by simp [hx₀]))]
  have hgreen := integral_extDeriv_pullback_upperHalfAnnulus hU hβ x₀ hO ha hab
    (by simpa only [hx₀] using hSO) (by simpa only [hx₀] using hu)
    (by simpa only [hx₀] using huU)
  simp only [hx₀] at hgreen
  rwa [show ∫ r in a..b, β (u (x₀ + r)) (fun _ ↦ Du (x₀ + r) 1) = 0 by
      simpa only [ofReal_one, one_mul] using hdiam 1 (by simp),
    show ∫ r in a..b, β (u (x₀ - r)) (fun _ ↦ Du (x₀ - r) 1) = 0 by
      simpa only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] using
        hdiam (-1) (by simp), add_zero, add_zero] at hgreen

/-- **Boundary control of the energy of an upper half-annulus.** Let `u` solve
`∂ₜu = J(u) ∂ₛu` on the closed upper half `S` of the annulus of radii `0 ≤ a ≤ b` about a point
`x₀` of the real axis, with derivatives taken within the closed upper half-plane. Suppose that
`u` is `C²` on `{z | 0 ≤ z.im} ∩ O` for an open set `O` containing `S`, maps the points of `O` on
the real axis into a set `L` and maps `S` into an open set `U`. Let `β` be a one-form, `C¹` on `U`,
bounded by `C ≥ 0` times the distance to `L` there, whose exterior derivative tames `J` along `u`
with constant `c`, and suppose `‖J(u)‖ ≤ M` on `S`. Then `c` times the energy `∫_S ‖∂ₛu‖²` is at
most `π C (1 + M)²` times the sum of the boundary densities
`r (r ∫₀^π ‖∂ₛu(x₀ + r e^{iθ})‖² dθ)` of the two boundary half-circles. -/
theorem mul_integral_norm_fderivWithin_one_sq_upperHalfAnnulus_le_of_infDist {u : ℂ → V}
    {J : V → V →L[ℝ] V} {β : V → V [⋀^Fin 1]→L[ℝ] ℝ} {U L : Set V} {x₀ : ℂ} {O : Set ℂ}
    {a b c C M : ℝ} (hU : IsOpen U) (hβ : ContDiffOn ℝ 1 β U) (hC : 0 ≤ C)
    (hβL : ∀ q ∈ U, ‖β q‖ ≤ C * infDist q L) (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀.im = 0)
    (hO : IsOpen O) (hSO : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | 0 ≤ z.im} ∩ O))
    (huU : MapsTo u {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} U)
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ extDeriv β (u z) ![v, J (u z) v])
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ‖J (u z)‖ ≤ M)
    (huL : ∀ z ∈ O, z.im = 0 → u z ∈ L) :
    c * (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      π * C * (1 + M) ^ 2 * (b * (b * ∫ θ in 0..π,
          ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ b θ) 1‖ ^ 2) +
        a * (a * ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ a θ) 1‖ ^ 2)) := by
  set S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}
  set H : Set ℂ := {z | 0 ≤ z.im}
  set Du := fderivWithin ℝ u H
  have hSc : IsCompact S :=
    (isCompact_setOf_le_norm_sub_le x₀ a b).of_isClosed_subset
      (by simpa only [hx₀] using isClosed_upperHalfAnnulus x₀ a b) fun z hz ↦ hz.2
  have hDu : ContinuousOn Du S :=
    (hu.continuousOn_fderivWithin_of_inter (uniqueDiffOn_setOfPred_le_im _) hO
      (by norm_num)).mono fun z hz ↦ ⟨hz.1, hSO hz⟩
  have hmem (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap x₀ r θ ∈ S := by
    simpa only [S, hx₀] using circleMap_mem_upperHalfAnnulus (z₀ := x₀) ha hr hθ
  -- Green's formula for `u^*β`; the diameter terms vanish since `β = 0` on `L`.
  have hgreen := integral_extDeriv_pullback_upperHalfAnnulus_eq_sub hU hβ
    (fun q hqU hqL ↦ norm_le_zero_iff.1
      ((hβL q hqU).trans (by rw [infDist_zero_of_mem hqL, mul_zero]))) ha hab hx₀ hO hSO hu huU huL
  -- The taming bound compares the energy with the integral of `u^*dβ`.
  have hE : IntegrableOn (fun z ↦ c * ‖Du z 1‖ ^ 2) S :=
    (continuousOn_const.mul ((hDu.clm_apply continuousOn_const).norm.pow 2)).integrableOn_compact
      hSc
  have hdβ : ContinuousOn (fun z ↦ extDeriv β (u z) ![Du z 1, Du z I]) S := by
    refine (((contDiffOn_extDeriv (r := 0) hβ hU (by norm_num)).continuousOn).comp
      (hu.continuousOn.mono fun z (hz : z ∈ S) ↦ ⟨hz.1, hSO hz⟩) huU).eval
      (continuousOn_pi.2 fun i ↦ ?_)
    fin_cases i <;> simpa using hDu.clm_apply continuousOn_const
  have hmono := setIntegral_mono_on hE (hdβ.integrableOn_compact hSc) hSc.measurableSet
    fun z hz ↦ by
      rw [hCR z hz]
      exact htame z hz (Du z 1)
  rw [integral_const_mul, hgreen] at hmono
  -- The actions of the two half-circles are bounded by their energies, hence by their densities.
  have harc (r : ℝ) (hr : r ∈ Icc a b) :=
    abs_integral_apply_fderivWithin_circleMap_le (β := β) hC hO (ha.trans hr.1) hx₀
      (fun θ hθ ↦ hSO (hmem r hr θ hθ)) (hu.of_le one_le_two) huL
      (fun θ hθ ↦ hβL _ (huU (hmem r hr θ hθ)))
  have hdens (r : ℝ) (hr : r ∈ Icc a b) :=
    integral_norm_apply_circleMap_sq_le (u := u) (J := J) (M := M) (ha.trans hr.1)
      Real.pi_pos.le (hDu.comp (continuous_circleMap x₀ r).continuousOn (hmem r hr))
      (fun θ hθ ↦ hCR _ (hmem r hr θ hθ)) (fun θ hθ ↦ hJ _ (hmem r hr θ hθ))
  have hb := harc b ⟨hab, le_rfl⟩
  have ha' := harc a ⟨le_rfl, hab⟩
  have hbd := hdens b ⟨hab, le_rfl⟩
  have had := hdens a ⟨le_rfl, hab⟩
  have hCπ : 0 ≤ C * π := mul_nonneg hC Real.pi_pos.le
  have h₁ := (le_abs_self _).trans hb
  have h₂ := neg_le_abs _ |>.trans ha'
  nlinarith [mul_le_mul_of_nonneg_left hbd hCπ, mul_le_mul_of_nonneg_left had hCπ]

/-- **Boundary control of the energy of a punctured half-disc with curved boundary.** Let `u`
solve `∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}` about a
point `x₀` of the real axis, with derivatives taken within the closed upper half-plane, map the
real axis into a set `L` and the punctured half-disc into an open set `U`, and have finite energy.
Let `β` be a one-form, `C¹` on `U`, bounded by `C ≥ 0` times the distance to `L` there, whose
exterior derivative tames `J` along `u` with constant `c`, and suppose `‖J(u)‖ ≤ M`. Then for
`0 < r < R`, `c` times the energy of the half-disc of radius `r` is at most `π C (1 + M)²` times
the boundary density `r (r ∫₀^π ‖∂ₛu(x₀ + r e^{iθ})‖² dθ)` of its half-circle. The value of `u` at
the puncture is unrestricted. -/
theorem mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_infDist {u : ℂ → V}
    {J : V → V →L[ℝ] V} {β : V → V [⋀^Fin 1]→L[ℝ] ℝ} {U L : Set V} {x₀ : ℂ} {R c C M : ℝ}
    (hU : IsOpen U)
    (hβ : ContDiffOn ℝ 1 β U) (hC : 0 ≤ C) (hβL : ∀ q ∈ U, ‖β q‖ ≤ C * infDist q L)
    (hx₀ : x₀.im = 0) (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (huU : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) U)
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ extDeriv β (u z) ![v, J (u z) v])
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      π * C * (1 + M) ^ 2 * (r * (r * ∫ θ in 0..π,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2)) := by
  have hK : 0 ≤ π * C * (1 + M) ^ 2 := by positivity
  have hb : 0 ≤ ∫ θ in 0..π, ‖fderivWithin ℝ u {z | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ sq_nonneg _
  rcases le_or_gt c 0 with hc | hc
  · -- For `c ≤ 0` the left side is nonpositive and the right side nonnegative.
    have hE : 0 ≤ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hrhs := mul_nonneg hK (mul_nonneg hr.1.le (mul_nonneg hr.1.le hb))
    nlinarith
  have hden : 0 < c + π * C * (1 + M) ^ 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Choose a small radius `a` where both the energy and the boundary density are small.
  obtain ⟨a, ha, hEa, hah⟩ := exists_mem_Ioo_integral_norm_fderivWithin_one_sq_lt_and_mul_lt hx₀
    (hu.of_le one_le_two) henergy hr (div_pos hε hden)
  -- Bound the energy of the half-annulus between `a` and `r` by its two boundary densities.
  have hSsub : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r} ⊆
      {z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) := fun _ hz ↦
    ⟨hz.1, setOf_le_norm_sub_le_subset_ball_sdiff_singleton ha.1 hr.2 hz.2⟩
  have hannulus := mul_integral_norm_fderivWithin_one_sq_upperHalfAnnulus_le_of_infDist hU hβ hC hβL
    ha.1.le ha.2.le hx₀ (isOpen_ball.sdiff isClosed_singleton) (fun z hz ↦ (hSsub hz).2) hu
    (huU.mono_left hSsub) (fun z hz ↦ hCR z (hSsub hz)) (fun z hz ↦ htame z (hSsub hz))
    (fun z hz ↦ hJ z (hSsub hz)) huL
  have hsplit :=
    integral_norm_fderivWithin_one_sq_inter_ball_le_add_upperHalfAnnulus henergy ha.2.le hr.2
  have hδε : (c + π * C * (1 + M) ^ 2) * (ε / (c + π * C * (1 + M) ^ 2)) = ε :=
    mul_div_cancel₀ _ hden.ne'
  nlinarith [mul_le_mul_of_nonneg_left hah.le hK]

/-- **The Euler inequality for the energy at a boundary puncture with curved boundary.** Under the
hypotheses of `TauCeti.mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_infDist`, the energy
`E(r)` of the half-disc of radius `r` about the puncture satisfies
`c E(r) ≤ π C (1 + M)² r E'(r)` for `0 < r < R`. -/
theorem mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv_of_infDist {u : ℂ → V}
    {J : V → V →L[ℝ] V} {β : V → V [⋀^Fin 1]→L[ℝ] ℝ} {U L : Set V} {x₀ : ℂ} {R c C M : ℝ}
    (hU : IsOpen U) (hβ : ContDiffOn ℝ 1 β U) (hC : 0 ≤ C)
    (hβL : ∀ q ∈ U, ‖β q‖ ≤ C * infDist q L)
    (hx₀ : x₀.im = 0) (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (huU : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) U)
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ extDeriv β (u z) ![v, J (u z) v])
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    c * (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      π * C * (1 + M) ^ 2 * r * deriv (fun t ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) r := by
  rw [(hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball hx₀ (hu.of_le one_le_two)
    henergy hr).deriv]
  exact (mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_infDist hU hβ hC hβL hx₀ hu huU hCR
    htame hJ huL henergy hr).trans_eq (mul_assoc _ _ _).symm

/-- **Power decay of the energy at a boundary puncture with curved boundary.** Under the hypotheses
of `TauCeti.mul_integral_norm_fderivWithin_one_sq_inter_ball_le_of_infDist`, with `C > 0`, the
energy `E(r)` of the half-disc of radius `r` about the puncture satisfies
`E(r) ≤ E(b) (r / b)^(c / (π C (1 + M)²))` for `0 < r ≤ b < R`. -/
theorem integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_infDist {u : ℂ → V}
    {J : V → V →L[ℝ] V} {β : V → V [⋀^Fin 1]→L[ℝ] ℝ} {U L : Set V} {x₀ : ℂ} {R c C M : ℝ}
    (hU : IsOpen U)
    (hβ : ContDiffOn ℝ 1 β U) (hC : 0 < C) (hβL : ∀ q ∈ U, ‖β q‖ ≤ C * infDist q L)
    (hx₀ : x₀.im = 0) (hu : ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (huU : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) U)
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ∀ v : V,
      c * ‖v‖ ^ 2 ≤ extDeriv β (u z) ![v, J (u z) v])
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M)
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    {r b : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hb : b < R) :
    (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ b, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) *
        (r / b) ^ (c / (π * C * (1 + M) ^ 2)) := by
  set E : ℝ → ℝ := fun t ↦ ∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ t,
    ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2
  have hbpos := hr.trans_le hrb
  -- The point `x₀ + b` lies on the real edge of the punctured half-disc, so `M ≥ 0`.
  have hbmem : x₀ + b ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) :=
    ⟨by simp [hx₀], by simpa [dist_eq_norm, abs_of_pos hbpos] using hb,
      by simpa using hbpos.ne'⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJ _ hbmem)
  have hK : 0 < π * C * (1 + M) ^ 2 := by positivity
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :=
    hasDerivAt_integral_norm_fderivWithin_one_sq_inter_ball hx₀ (hu.of_le one_le_two) henergy ht
  have hmono := monotoneOn_div_rpow_of_mul_le_mul_deriv (f := E) (α := c / (π * C * (1 + M) ^ 2))
    (convex_Ioo 0 R) (fun t ht ↦ ht.1) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (interior_subset ht)) fun t ht ↦ by
      have h := mul_integral_norm_fderivWithin_one_sq_inter_ball_le_mul_deriv_of_infDist hU hβ hC.le
        hβL hx₀ hu huU hCR htame hJ huL henergy (interior_subset ht)
      rw [(hd t (interior_subset ht)).deriv] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ hK]
      nlinarith
  have h := hmono ⟨hr, hrb.trans_lt hb⟩ ⟨hbpos, hb⟩ hrb
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hbpos _)] at h
  simpa only [Real.div_rpow hr.le hbpos.le, ← mul_div_assoc] using
    (le_div_iff₀ (Real.rpow_pos_of_pos hbpos _)).mpr h

section TotallyReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IX : ModelWithCorners ℝ E H} [IX.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {f : X → V} {J : V → V →L[ℝ] V}

/-- **Power decay of the energy at a boundary puncture on a compact totally real submanifold.**
Let `f : X → V` be a compact `C³` embedded submanifold of a finite-dimensional inner product space,
and let `J` be a `C¹` field of endomorphisms near it which at each point `f x` is a complex
structure exchanging the tangent space and the normal space of the submanifold: the submanifold is
totally real for `J` and orthogonal to its image. Then there are a thickening of the image and a
constant `κ > 0` with the following property. Let `u` solve `∂ₜu = J(u) ∂ₛu` on the punctured
closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}` about a point `x₀` of the real axis, with derivatives
taken within the closed upper half-plane, map the real axis into the submanifold and the punctured
half-disc into the thickening, satisfy `‖J(u)‖ ≤ M` and have finite energy. Then the energy `E(r)`
of the half-disc of radius `r` satisfies `E(r) ≤ E(b) (r / b)^(κ / (1 + M)²)` for
`0 < r ≤ b < R`. -/
theorem exists_forall_integral_norm_fderivWithin_one_sq_inter_ball_le_rpow [Nonempty X]
    [CompactSpace X] [IsManifold IX 3 X] (hf : ContMDiff IX 𝓘(ℝ, V) 3 f)
    (himm : ∀ x, Function.Injective (mfderiv IX 𝓘(ℝ, V) f x)) (hinj : Function.Injective f)
    {W : Set V} (hW : IsOpen W) (hfW : range f ⊆ W) (hJ : ContDiffOn ℝ 1 J W)
    (hJsq : ∀ x v, J (f x) (J (f x) v) = -v)
    (hJN : ∀ x, ∀ v ∈ normalSubspace IX f x, J (f x) v ∈ (normalSubspace IX f x)ᗮ)
    (hJT : ∀ x, ∀ v ∈ (normalSubspace IX f x)ᗮ, J (f x) v ∈ normalSubspace IX f x) :
    ∃ δ > 0, ∃ κ > 0, ∀ (u : ℂ → V) (x₀ : ℂ) (R M : ℝ), x₀.im = 0 →
      ContDiffOn ℝ 2 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) →
      MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) (thickening δ (range f)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
        fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}), ‖J (u z)‖ ≤ M) →
      (∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range f) →
      IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball x₀ R) →
      ∀ r b : ℝ, 0 < r → r ≤ b → b < R →
        (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) ≤
          (∫ z in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ b, ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2) *
            (r / b) ^ (κ / (1 + M) ^ 2) := by
  -- The tube primitive of the submanifold is the primitive adapted to it.
  obtain ⟨δ, hδ, p, -, -, hβ, -, ⟨C, hC⟩, c, hc, htame⟩ :=
    exists_tubePrimitive_comp_nearestPoint hf himm hinj hW hfW hJ hJsq hJN hJT
  have hC' : 0 < max C 1 := lt_max_of_lt_right one_pos
  refine ⟨δ, hδ, c / (π * max C 1), by positivity, fun u x₀ R M hx₀ hu huU hCR hJu huL henergy
    r b hr hrb hb ↦ ?_⟩
  rw [div_div]
  exact integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_infDist isOpen_thickening hβ hC'
    (fun q hq ↦ (hC q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) infDist_nonneg))
    hx₀ hu huU hCR (fun z hz v ↦ htame _ (huU hz) v) hJu huL henergy hr hrb hb

end TotallyReal

end TauCeti
