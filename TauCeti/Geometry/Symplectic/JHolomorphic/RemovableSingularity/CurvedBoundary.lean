/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.TotallyReal.FlatChart
public import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity.Boundary
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# Removal of a boundary puncture at a curved totally real boundary, in one chart

Let `L = γ (U)` be the image of a `C^(ℓ+2)` map `γ`, from an open subset `U` of a
finite-dimensional real inner product space `V` into a real normed space `W`, which induces the
topology of `U`, and let `J` be a `C^(ℓ+1)` field of endomorphisms of `W` with `J² = -1` on an
open set `Ω` containing `L`, with `2 ≤ ℓ`. Suppose that at `x₁ ∈ U` the tangent map `Dγ x₁` is
injective with image maximal totally real for `J (γ x₁)`, so that `L` is a totally real
submanifold near `γ x₁`. Then there is a neighbourhood `N` of `γ x₁` such that
every finite-energy `C³` solution `u` of `∂ₜu = J(u) ∂ₛu` on a punctured closed half-disc
`{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, with `x₀` real, mapping the real axis into `L` and the whole
punctured half-disc into `N`, has a limit `q ∈ L` at the puncture, and its filling
`Function.update u x₀ q` is a `C^ℓ` solution of the Cauchy–Riemann equation on the whole
half-disc, up to the real axis and at the puncture
(`TauCeti.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy`). In particular,
a finite-energy solution with boundary on `L` that converges at the puncture to a point of `L`
extends as a `C^ℓ` solution across it
(`TauCeti.exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy`).

Unlike the flat removal theorem
`TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy`, neither a symplectic
form nor any compatibility between `J` and a metric is assumed: near a
totally real submanifold, `J` is tamed in a suitable chart by a constant symplectic form for which
the submanifold is flat and Lagrangian.

The proof reads `u` in an adapted chart. The adapted extension `(x, y) ↦ γ x + J (γ x) (Dγ x y)`
inverts, near `(x₁, 0)`, to a chart of `W` onto an open subset of `V × V`, read here on the
Euclidean product `WithLp 2 (V × V)`, which sends `L` onto the zero section `{y = 0}` and in which
the pulled-back structure `J'` is the standard structure `J₀ (x, y) = (-y, x)` along the zero
section (`TauCeti.IsTotallyRealFlatChart`, `TauCeti.exists_isTotallyRealFlatChart_image`). The
standard symplectic form `ω₀` vanishes on the zero section and `ω₀(·, J₀ ·)` is the inner product,
so `ω₀` tames `J'` with constant `1 / 2` on a closed ball `K` about the point over `γ x₁` on which
`J'` stays within `1 / 2` of `J₀`
(`TauCeti.SymplecticForm.exists_pos_closedBall_subset_forall_half_mul_norm_sq_le_apply`). The
neighbourhood `N` is the part of the chart's target that the chart sends into `K`. In the chart `u`
becomes a finite-energy solution for `J'` with boundary on the zero section and image in `K`, so the
flat theorem applies, and the filling is carried back by the chart. The chart costs one derivative:
it is `C^(ℓ+1)` and `J'` is `C^ℓ`.

That the punctured half-disc maps into `N`, or that `u` converges at the puncture, is a hypothesis
here. Convergence follows from finite energy when `L` is closed, `u` takes values in a compact set
`K ⊆ Ω`, and `L` has a flat chart at each point of `L ∩ K`, not only at one point
(`TauCeti.exists_tendsto_of_finite_energy_of_flatChart`). This holds for instance when `L` is the
closed image of a smooth embedding, maximal totally real at each point of `L ∩ K`
(`TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_isMaximalTotallyReal`).

The proof uses only the flat chart, so both results are proved for any set `L` with a flat chart at
the given point, and then specialised to `L = γ (U)`.

## Main results

* `exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy` and
  `exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy`, in the namespace
  `TauCeti.IsTotallyRealFlatChart`: the two results below for a set with a flat chart at the given
  point.
* `TauCeti.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy`: removal of a
  finite-energy boundary puncture whose punctured half-disc maps into a fixed neighbourhood of a
  point of the boundary submanifold.
* `TauCeti.exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy`: a finite-energy
  solution converging at the puncture to a point of the boundary submanifold extends as a `C^ℓ`
  solution on a smaller half-disc.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Section 4.5 (removal of singularities at boundary punctures with totally real boundary
  conditions) and Exercise B.4.10 (charts adapted to a totally real submanifold).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {γ : V → W} {J : W → W →L[ℝ] W} {U : Set V} {L Ω : Set W} {x₁ : V} {ℓ : ℕ∞}

omit [FiniteDimensional ℝ V] in
/-- **Carrying a filling back by a chart.** Let `u` map the punctured half-disc into the target of
`e`, and let the filling of `e⁻¹ ∘ u` at `x₀` by a point `q` of the zero section in the source of
`e` map the half-disc into the source of `e`, tend to `q` at the puncture, be `C^ℓ`, and solve the
Cauchy–Riemann equation for the pulled-back structure. Then the filling of `u` by `e q ∈ L`
has the same properties for `J`. -/
private theorem exists_contDiffOn_update_inter_of_symm_comp
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (hℓ : 2 ≤ ℓ)
    (he : IsTotallyRealFlatChart ℓ J L e) {u : ℂ → W} {x₀ : ℂ} {R : ℝ}
    {q : WithLp 2 (V × V)} (hR : 0 < R)
    (hut : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) e.target) (hqs : q ∈ e.source)
    (hq : q.snd = 0) (hlim : Tendsto (fun z ↦ e.symm (u z)) (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q))
    (hmaps : MapsTo (Function.update (fun z ↦ e.symm (u z)) x₀ q) ({z | 0 ≤ z.im} ∩ ball x₀ R)
      e.source)
    (hcd : ContDiffOn ℝ ℓ (Function.update (fun z ↦ e.symm (u z)) x₀ q)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
      fderivWithin ℝ (Function.update (fun z ↦ e.symm (u z)) x₀ q) {z | 0 ≤ z.im} z I =
        e.pullbackEnd J (Function.update (fun z ↦ e.symm (u z)) x₀ q z)
          (fderivWithin ℝ (Function.update (fun z ↦ e.symm (u z)) x₀ q) {z | 0 ≤ z.im} z 1)) :
    ∃ q' ∈ L, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q') ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ q') ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
        fderivWithin ℝ (Function.update u x₀ q') {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ q' z)
            (fderivWithin ℝ (Function.update u x₀ q') {z | 0 ≤ z.im} z 1) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  set v : ℂ → WithLp 2 (V × V) := fun z ↦ e.symm (u z)
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := (two_pos.trans_le (WithTop.coe_le_coe.2 hℓ)).ne'
  have heq (z : ℂ) (hz : z ∈ H ∩ (ball x₀ R \ {x₀})) : e (v z) = u z := e.right_inv (hut hz)
  -- On the half-disc, the filling of `u` is `e` applied to the filling of `v`.
  have hEq : EqOn (Function.update u x₀ (e q)) (fun z ↦ e (Function.update v x₀ q z))
      (H ∩ ball x₀ R) := fun z hz ↦ by
    rcases eq_or_ne z x₀ with rfl | hz0
    · simp
    · simp only [Function.update_of_ne hz0, heq z ⟨hz.1, hz.2, hz0⟩]
  refine ⟨e q, (he.apply_mem_iff q hqs).2 hq, ((e.continuousAt hqs).tendsto.comp hlim).congr' ?_,
    ((he.contDiffOn.of_le le_self_add).comp hcd fun z hz ↦ hmaps hz).congr hEq, fun z hz ↦ ?_⟩
  · filter_upwards [inter_mem_nhdsWithin (H \ {x₀}) (isOpen_ball.mem_nhds (mem_ball_self hR))]
      with z hz
    exact heq z ⟨hz.1.1, hz.2, hz.1.2⟩
  · have hzs : Function.update v x₀ q z ∈ e.source := hmaps hz
    have hnhds : H ∩ ball x₀ R ∈ 𝓝[H] z := inter_mem_nhdsWithin H (isOpen_ball.mem_nhds hz.2)
    rw [(hEq.eventuallyEq_of_mem hnhds).fderivWithin_eq (hEq hz), hEq hz]
    exact e.fderivWithin_comp_apply_eq_of_pullbackEnd hzs
      (((hcd.differentiableOn hℓ0) z hz).mono_of_mem_nhdsWithin hnhds)
      (uniqueDiffOn_setOfPred_le_im 0 z hz.1) (he.differentiableAt hzs)
      (he.differentiableAt_symm (e.map_source hzs)) (hCR z hz)

/-- **Removal through a flat chart.** Let `e` be a flat chart for `L`, of class `C^(ℓ+1)`. Let
`K` be a compact subset of its source on which the standard symplectic form tames the pulled-back
structure with constant `1 / 2`, and `C` a bound for the derivative of the inverse chart on `e (K)`.
Then every finite-energy solution on a punctured half-disc with boundary on `L`, which the
inverse chart sends into `K`, extends across the puncture. -/
private theorem exists_contDiffOn_update_inter_of_flatChart
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} {K : Set (WithLp 2 (V × V))} {C : ℝ}
    (hℓ : 2 ≤ ℓ) (he : IsTotallyRealFlatChart ℓ J L e) (hJ : ContDiffOn ℝ ℓ J e.target)
    (hsq : ∀ y ∈ e.target, ∀ w, J y (J y w) = -w)
    (hK : IsCompact K) (hKs : K ⊆ e.source)
    (htame : ∀ p ∈ K, ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤
      stdSymplecticFormL2 v (e.pullbackEnd J p v))
    (hC : ∀ y ∈ e '' K, ‖fderiv ℝ e.symm y‖ ≤ C)
    {u : ℂ → W} {x₀ : ℂ} {R : ℝ} (hR : 0 < R) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) (e.target ∩ e.symm ⁻¹' K))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ q ∈ L, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
        fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ q z)
            (fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z 1) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  set S := H ∩ (ball x₀ R \ {x₀})
  set v : ℂ → WithLp 2 (V × V) := fun z ↦ e.symm (u z)
  have h3 : (3 : WithTop ℕ∞) ≤ ℓ + 1 :=
    calc (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr; exact WithTop.coe_le_coe.2 hℓ
  have hv : ContDiffOn ℝ 3 v S := he.contDiffOn_symm_comp h3 hu fun z hz ↦ (huK hz).1
  have hDu (z : ℂ) (hz : z ∈ S) : DifferentiableWithinAt ℝ u H z :=
    hu.differentiableWithinAt_of_inter (by norm_num) (isOpen_ball.sdiff isClosed_singleton) hz
  have hus (z : ℂ) (hz : z ∈ S) := uniqueDiffOn_setOfPred_le_im 0 z hz.1
  -- In the chart, `v = e⁻¹ ∘ u` is a finite-energy solution for the pulled-back structure, to
  -- which the flat theorem applies.
  obtain ⟨q, hq, hlim, hmaps, hcd, hCR'⟩ :=
    SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy (L := zeroSectionL2 V) hℓ
      stdSymplecticFormL2_apply_productL2 (by norm_num : (0 : ℝ) < 1 / 2) hR e.open_source
      (he.contDiffOn_pullbackEnd hJ le_rfl) hK hKs
      (fun p hp ↦ he.pullbackEnd_apply_pullbackEnd_apply (hKs hp) (hsq _ (e.map_source (hKs hp))))
      (fun p ⟨hp0, hp⟩ a ha b hb ↦ Submodule.inner_right_of_mem_orthogonal ha
        (he.pullbackEnd_mem_orthogonal_zeroSectionL2 hp hp0 hb))
      (fun p ⟨hp0, hp⟩ a ha b hb ↦ Submodule.inner_left_of_mem_orthogonal
        (he.pullbackEnd_mem_zeroSectionL2 hp hp0 hb) ha)
      (SymplecticForm.isIsotropic_iff.1 isIsotropic_zeroSectionL2) hx₀ hv
      (fun z hz ↦ he.fderivWithin_symm_comp_apply_eq_pullbackEnd (hus z hz) (hDu z hz) (huK hz).1
        (hCR z hz))
      (fun z hz him ↦ mem_zeroSectionL2.2
        ((he.mem_iff (huK ⟨him.ge, hz⟩).1).1 (huL z hz him)))
      (fun z hz ↦ (huK hz).2) (fun z hz ↦ htame _ (huK hz).2)
      (integrableOn_norm_fderivWithin_sq_of_norm_le (hv.of_le (by norm_num))
        (fun z hz ↦ he.norm_fderivWithin_symm_comp_apply_le (hus z hz) (hDu z hz) (huK hz).1
          (hC _ ⟨v z, (huK hz).2, e.right_inv (huK hz).1⟩)) henergy)
  exact exists_contDiffOn_update_inter_of_symm_comp hℓ he hR (fun z hz ↦ (huK hz).1)
    (hKs hq.1) (mem_zeroSectionL2.1 hq.2) hlim (fun z hz ↦ hKs (hmaps hz)) hcd hCR'

namespace IsTotallyRealFlatChart

/-- **Removal of a finite-energy boundary puncture near a point with a flat chart.** Let `e` be a
flat chart of class `C^(ℓ+1)`, `2 ≤ ℓ`, for `J` and a subset `L` of a real normed space `W`, with
`J` of class `C^ℓ` and `J² = -1` on the target of `e`, and let `p` be a point of the target.
There is a neighbourhood `N` of `p` with the following property. Let `x₀` be real and `u` a `C³`
solution of `∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, with
derivatives within the closed upper half-plane, mapping the real axis into `L` and the punctured
half-disc into `N`, with finite energy `∫ ‖∂ₛu‖²`. Then `u` has a limit `q ∈ L` at the puncture, and
the filling `Function.update u x₀ q` is `C^ℓ` on the half-disc `{0 ≤ im z} ∩ B_R(x₀)`, up to the
real axis and at the puncture, and solves the Cauchy–Riemann equation at each of its points. If
`p ∉ L`, then `N` can be chosen so that no such `u` exists. -/
theorem exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (he : IsTotallyRealFlatChart ℓ J L e)
    (hℓ : 2 ≤ ℓ) (hJ : ContDiffOn ℝ ℓ J e.target) (hsq : ∀ y ∈ e.target, ∀ w, J y (J y w) = -w)
    {p : W} (hp : p ∈ e.target) :
    ∃ N ∈ 𝓝 p, ∀ {u : ℂ → W} {x₀ : ℂ} {R : ℝ}, 0 < R → x₀.im = 0 →
      ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
        fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1)) →
      (∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L) →
      MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) N →
      IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball x₀ R) →
      ∃ q ∈ L, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧
        ContDiffOn ℝ ℓ (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
        ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
          fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z I =
            J (Function.update u x₀ q z)
              (fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z 1) := by
  -- Away from `L` there is a neighbourhood which no solution as above maps into, because the
  -- punctured half-disc contains real points.
  by_cases hpL : p ∈ L
  swap
  · refine ⟨e.target ∩ e.symm ⁻¹' {a | a.snd ≠ 0},
      (e.isOpen_inter_preimage_symm (isOpen_ne_fun (by fun_prop) continuous_const)).mem_nhds
        ⟨hp, mt (he.mem_iff hp).2 hpL⟩, fun {u x₀ R} hR hx₀ _ _ huL huN _ ↦ ?_⟩
    have hz : x₀ + (R / 2 : ℝ) ∈ ball x₀ R \ {x₀} := by
      simp [abs_of_pos hR, hR, hR.ne']
    have him : (x₀ + (R / 2 : ℝ)).im = 0 := by simp [hx₀]
    have hN := huN ⟨him.ge, hz⟩
    exact absurd ((he.mem_iff hN.1).1 (huL _ hz him)) hN.2
  set p₁ : WithLp 2 (V × V) := e.symm p
  have hp₁ : p₁ ∈ e.source := e.map_target hp
  -- A closed ball `K` about `p₁` on which the standard form tames the pulled-back structure.
  obtain ⟨r, hr, hrs, htame⟩ :=
    SymplecticForm.exists_pos_closedBall_subset_forall_half_mul_norm_sq_le_apply
      stdSymplecticFormL2_apply_productL2 (e.open_source.mem_nhds hp₁)
      ((he.contDiffOn_pullbackEnd hJ le_rfl).continuousOn.continuousAt (e.open_source.mem_nhds hp₁))
      (he.pullbackEnd_apply_of_snd_eq_zero p₁ hp₁ ((he.mem_iff hp).1 hpL))
  have hK : IsCompact (closedBall p₁ r) := isCompact_closedBall p₁ r
  obtain ⟨C, hC⟩ := he.exists_forall_norm_fderiv_symm_le hK hrs
  exact ⟨e.target ∩ e.symm ⁻¹' closedBall p₁ r, inter_mem (e.open_target.mem_nhds hp)
    ((e.continuousAt_symm hp).preimage_mem_nhds (closedBall_mem_nhds p₁ hr)),
    fun hR hx₀ hu hCR huL huN henergy ↦ exists_contDiffOn_update_inter_of_flatChart hℓ he
      hJ hsq hK hrs htame hC hR hx₀ hu hCR huL huN henergy⟩

/-- **A finite-energy solution converging to a point with a flat chart extends.** Let `e` be a flat
chart of class `C^(ℓ+1)`, `2 ≤ ℓ`, for `J` and `L`, with `J` of class `C^ℓ` and `J² = -1` on its
target, and let `p` be a point of the target. Let `u` be a finite-energy `C³` solution of
`∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, `x₀` real, mapping
the real axis into `L`. If `u` tends to `p` at the puncture, then on some smaller half-disc
`{0 ≤ im z} ∩ B_r(x₀)` the filling `Function.update u x₀ p` is `C^ℓ`, up to the real axis and at the
puncture, and solves the Cauchy–Riemann equation at each of its points. -/
theorem exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (he : IsTotallyRealFlatChart ℓ J L e)
    (hℓ : 2 ≤ ℓ) (hJ : ContDiffOn ℝ ℓ J e.target) (hsq : ∀ y ∈ e.target, ∀ w, J y (J y w) = -w)
    {p : W} (hp : p ∈ e.target) {u : ℂ → W} {x₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hx₀ : x₀.im = 0) (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    (hlim : Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 p)) :
    ∃ r > 0, r ≤ R ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ p) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ r) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        fderivWithin ℝ (Function.update u x₀ p) {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ p z)
            (fderivWithin ℝ (Function.update u x₀ p) {z | 0 ≤ z.im} z 1) := by
  obtain ⟨N, hN, hrem⟩ :=
    he.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy hℓ hJ hsq hp
  -- Near the puncture the punctured half-disc maps into `N`.
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 (hlim hN)
  have hr : 0 < min ε R := lt_min hε hR
  have hsub : ball x₀ (min ε R) ⊆ ball x₀ R := ball_subset_ball (min_le_right _ _)
  obtain ⟨q, -, hq, hcd, hCR'⟩ := hrem hr hx₀
    (hu.mono (inter_subset_inter_right _ (sdiff_subset_sdiff_left hsub)))
    (fun z hz ↦ hCR z ⟨hz.1, hsub hz.2.1, hz.2.2⟩) (fun z hz ↦ huL z ⟨hsub hz.1, hz.2⟩)
    (fun z hz ↦ hεN ⟨ball_subset_ball (min_le_left _ _) hz.2.1, hz.1, hz.2.2⟩)
    (henergy.mono_set (inter_subset_inter_right _ hsub))
  -- The limit at the puncture is `p`.
  have : (𝓝[{z : ℂ | 0 ≤ z.im} \ {x₀}] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    simpa using subset_closure_inter_setOf_im_nonneg_diff_singleton isOpen_univ x₀
      ⟨mem_univ _, hx₀.ge⟩
  obtain rfl : q = p := tendsto_nhds_unique hq hlim
  exact ⟨min ε R, hr, min_le_right _ _, hcd, hCR'⟩

end IsTotallyRealFlatChart

/-- **Removal of a finite-energy boundary puncture at a curved totally real boundary.** Let `γ`
be a `C^(ℓ+2)` map from an open subset `U` of a finite-dimensional real inner product space into a
real normed space `W`, inducing the topology of `U`, and `J` a `C^(ℓ+1)` field
of endomorphisms of `W` with `J² = -1` on an open set `Ω ⊇ γ (U)`, with `2 ≤ ℓ`. If at `x₁ ∈ U`
the tangent map `Dγ x₁` is injective with image maximal totally real for `J (γ x₁)`, there is a
neighbourhood `N` of `γ x₁` with the following property. Let `x₀` be real and `u` a `C³`
solution of `∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`,
with derivatives within the closed upper half-plane, mapping the real axis into `γ (U)` and the
punctured half-disc into `N`, with finite energy `∫ ‖∂ₛu‖²`. Then `u` has a limit `q ∈ γ (U)` at
the puncture, and the filling `Function.update u x₀ q` is `C^ℓ` on the half-disc
`{0 ≤ im z} ∩ B_R(x₀)`, up to the real axis and at the puncture, and solves the Cauchy–Riemann
equation at each of its points. -/
theorem exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy
    (hℓ : 2 ≤ ℓ) (hU : IsOpen U) (hΩ : IsOpen Ω) (hx₁ : x₁ ∈ U)
    (hγ : ContDiffOn ℝ (ℓ + 2) γ U) (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hγΩ : MapsTo γ U Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hinj : Function.Injective (fderiv ℝ γ x₁))
    (htr : IsMaximalTotallyReal (J (γ x₁)).toLinearMap (fderiv ℝ γ x₁).range)
    (hind : Topology.IsInducing fun x : U ↦ γ x) :
    ∃ N ∈ 𝓝 (γ x₁), ∀ {u : ℂ → W} {x₀ : ℂ} {R : ℝ}, 0 < R → x₀.im = 0 →
      ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
        fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1)) →
      (∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ γ '' U) →
      MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) N →
      IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball x₀ R) →
      ∃ q ∈ γ '' U, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧
        ContDiffOn ℝ ℓ (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
        ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
          fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z I =
            J (Function.update u x₀ q z)
              (fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z 1) := by
  obtain ⟨e, hγt, hetgt, he⟩ :=
    exists_isTotallyRealFlatChart_image hU hΩ hx₁ hγ hJ hγΩ hsq hinj htr hind
  exact he.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy hℓ
    ((hJ.of_le le_self_add).mono hetgt) (fun y hy ↦ hsq y (hetgt hy)) hγt

/-- **A finite-energy solution converging to a point of a totally real boundary extends.** Under
the hypotheses of `TauCeti.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy`
on `γ` and `J`, let `u` be a finite-energy `C³` solution of `∂ₜu = J(u) ∂ₛu` on the punctured
closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, `x₀` real, mapping the real axis into `γ (U)`.
If `u` tends to `γ x₁` at the puncture, then on some smaller half-disc `{0 ≤ im z} ∩ B_r(x₀)` the
filling `Function.update u x₀ (γ x₁)` is `C^ℓ`, up to the real axis and at the puncture, and
solves the Cauchy–Riemann equation at each of its points. -/
theorem exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy
    (hℓ : 2 ≤ ℓ) (hU : IsOpen U) (hΩ : IsOpen Ω) (hx₁ : x₁ ∈ U)
    (hγ : ContDiffOn ℝ (ℓ + 2) γ U) (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hγΩ : MapsTo γ U Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hinj : Function.Injective (fderiv ℝ γ x₁))
    (htr : IsMaximalTotallyReal (J (γ x₁)).toLinearMap (fderiv ℝ γ x₁).range)
    (hind : Topology.IsInducing fun x : U ↦ γ x) {u : ℂ → W} {x₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hx₀ : x₀.im = 0) (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ γ '' U)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    (hlim : Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 (γ x₁))) :
    ∃ r > 0, r ≤ R ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ (γ x₁)) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ r) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        fderivWithin ℝ (Function.update u x₀ (γ x₁)) {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ (γ x₁) z)
            (fderivWithin ℝ (Function.update u x₀ (γ x₁)) {z | 0 ≤ z.im} z 1) := by
  obtain ⟨e, hγt, hetgt, he⟩ :=
    exists_isTotallyRealFlatChart_image hU hΩ hx₁ hγ hJ hγΩ hsq hinj htr hind
  exact he.exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy hℓ
    ((hJ.of_le le_self_add).mono hetgt) (fun y hy ↦ hsq y (hetgt hy)) hγt hR hx₀ hu hCR huL
    henergy hlim

end TauCeti
