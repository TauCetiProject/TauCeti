/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Translations preserve the curvature allowance and the energy, for a manifold target

Translating the domain `ℝ × ℝ` by `v` translates the curvature, the perturbed derivative and the
energy density of a map into a manifold with a two-form
(`TauCeti.SmoothTwoForm.hamiltonianCurvature_comp_add_right`,
`TauCeti.SmoothTwoForm.floerEnergyDensity_comp_add_right`). Since translations preserve Lebesgue
measure, they preserve the integrated quantities.

## Main results

* `SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_comp_add_right`: translations of the domain
  preserve the curvature allowance along a map.
* `SmoothTwoForm.lintegral_floerEnergyDensity_comp_add_right`: translations of the domain preserve
  the energy along a map, over corresponding sets.
* `SmoothTwoForm.integrableOn_floerEnergyDensity_cylindrical_comp_add_right_iff`,
  `SmoothTwoForm.setIntegral_floerEnergyDensity_cylindrical_comp_add_right`: for the cylindrical
  perturbation `H_t dt`, translations along `s` preserve the integrability of the energy density
  and its integral, over corresponding sets.
* `SmoothTwoForm.setIntegral_floerEnergyDensity_cylindrical_comp_add_right_Ioo`: the energy of the
  translate by `σ` over the window `|s| < R` is that of the map over `|s - σ| < R`.
* `SmoothTwoForm.floerEnergyDensity_add_one_of_isOpen`: for a Hamiltonian of period one in time,
  the energy density has period one in `t` on every open band `S × ℝ` on which the map has period
  one in `t`, such as a half-cylinder `(a, ∞) × ℝ`.
* `SmoothTwoForm.floerEnergyDensity_add_one`: the energy density of a cylinder of period one in
  `t`, for a Hamiltonian of period one in time, has period one in `t`.
* `SmoothTwoForm.floerEnergyDensity_add_one_of_periodic`: the same for perturbation data
  `K_s ds + K_t dt` of period one in `t`, such as a continuation homotopy.
* `SmoothTwoForm.integrableOn_floerEnergyDensity_prod_Ico_neg_one_one_of_periodic`: for such data
  and a map of period one in `t`, the energy density is integrable over `T × [-1, 1)` as soon as
  it is integrable over one period `T × [0, 1)`.
* `SmoothTwoForm.lintegral_floerEnergyDensity_eq_zero_of_periodic`: a map of finite energy over the
  strip `ℝ × [0, 1]` which is invariant under a nontrivial translation along `s` has zero energy, by
  `TauCeti.setLIntegral_univ_prod_Icc_eq_zero_of_periodic`.

For a constant form, `SymplecticForm.floerEnergyDensity_constSmooth` turns these into the
statements for a symplectic vector space.
-/

public section

open Function MeasureTheory Set
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- Translations of the domain preserve the integrated curvature along a map. -/
theorem lintegral_enorm_hamiltonianCurvature_comp_add_right (ω : SmoothTwoForm I M)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (v : ℝ × ℝ) :
    ∫⁻ z, ‖ω.hamiltonianCurvature (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) z (u (z + v))‖ₑ =
      ∫⁻ z, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ := by
  have hv : MeasurePreserving (· + v) volume volume :=
    (measurePreserving_add_right volume v.1).prod (measurePreserving_add_right volume v.2)
  simp only [hamiltonianCurvature_comp_add_right]
  exact hv.lintegral_comp_emb (measurableEmbedding_addRight v)
    (fun z ↦ ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ)

/-- **Translations preserve the energy.** The energy of the translate of the map and the
perturbation data by `v` over `(· + v) ⁻¹' S` is the energy of the original over `S`. -/
theorem lintegral_floerEnergyDensity_comp_add_right (ω : SmoothTwoForm I M)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) (v : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    ∫⁻ z in (· + v) ⁻¹' S, ENNReal.ofReal
        (ω.floerEnergyDensity (fun w ↦ Ks (w + v)) (fun w ↦ Kt (w + v)) (fun w ↦ u (w + v)) z) =
      ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) := by
  have hv : MeasurePreserving (· + v) volume volume :=
    (measurePreserving_add_right volume v.1).prod (measurePreserving_add_right volume v.2)
  simp only [floerEnergyDensity_comp_add_right]
  exact hv.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight v)
    (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z)) S

/-- **Translations along `s` preserve the integrability of the energy density.** For the
cylindrical perturbation `H_t dt`, the energy density of the translate `w ↦ u (w + (σ, 0))` is
integrable over `(· + (σ, 0)) ⁻¹' S` exactly when that of `u` is integrable over `S`. -/
theorem integrableOn_floerEnergyDensity_cylindrical_comp_add_right_iff (ω : SmoothTwoForm I M)
    (H : ℝ → M → ℝ) (u : ℝ × ℝ → M) (σ : ℝ) (S : Set (ℝ × ℝ)) :
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (σ, 0)))
        ((· + ((σ, 0) : ℝ × ℝ)) ⁻¹' S) ↔
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) S := by
  have hv : MeasurePreserving (· + ((σ, 0) : ℝ × ℝ)) volume volume :=
    (measurePreserving_add_right volume σ).prod (measurePreserving_add_right volume 0)
  rw [funext (ω.floerEnergyDensity_cylindrical_comp_add_right H u σ)]
  exact hv.integrableOn_comp_preimage (measurableEmbedding_addRight _)

/-- **Translations along `s` preserve the energy.** For the cylindrical perturbation `H_t dt`, the
integral of the energy density of the translate `w ↦ u (w + (σ, 0))` over `(· + (σ, 0)) ⁻¹' S` is
that of `u` over `S`. -/
theorem setIntegral_floerEnergyDensity_cylindrical_comp_add_right (ω : SmoothTwoForm I M)
    (H : ℝ → M → ℝ) (u : ℝ × ℝ → M) (σ : ℝ) (S : Set (ℝ × ℝ)) :
    ∫ z in (· + ((σ, 0) : ℝ × ℝ)) ⁻¹' S,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (σ, 0))) z =
      ∫ z in S, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z := by
  have hv : MeasurePreserving (· + ((σ, 0) : ℝ × ℝ)) volume volume :=
    (measurePreserving_add_right volume σ).prod (measurePreserving_add_right volume 0)
  rw [funext (ω.floerEnergyDensity_cylindrical_comp_add_right H u σ)]
  exact hv.setIntegral_preimage_emb (measurableEmbedding_addRight _) _ _

/-- **The energy over a window of a cylinder.** For the cylindrical perturbation `H_t dt`, the
integral of the energy density of the translate `w ↦ u (w + (σ, 0))` over the window
`(-R, R) × S` is that of `u` over the window `(σ - R, σ + R) × S`. -/
theorem setIntegral_floerEnergyDensity_cylindrical_comp_add_right_Ioo (ω : SmoothTwoForm I M)
    (H : ℝ → M → ℝ) (u : ℝ × ℝ → M) (σ R : ℝ) (S : Set ℝ) :
    ∫ z in Ioo (-R) R ×ˢ S,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (σ, 0))) z =
      ∫ z in Ioo (σ - R) (σ + R) ×ˢ S, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z := by
  have h : (· + ((σ, 0) : ℝ × ℝ)) ⁻¹' (Ioo (σ - R) (σ + R) ×ˢ S) = Ioo (-R) R ×ˢ S := by
    ext z
    simp only [mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
    exact and_congr_left' ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [← h, setIntegral_floerEnergyDensity_cylindrical_comp_add_right]

/-- For a Hamiltonian `H` of period one in time, the Floer energy density of `H_t dt` along a map
`u` has period one in `t` on every open band `S × ℝ` on which `u` has period one in `t`, such as
a half-cylinder `(a, ∞) × ℝ` or a window `(a, b) × ℝ`. -/
theorem floerEnergyDensity_add_one_of_isOpen (ω : SmoothTwoForm I M) {H : ℝ → M → ℝ}
    (hHper : Periodic H 1) {u : ℝ × ℝ → M} {S : Set ℝ} (hS : IsOpen S)
    (hper : ∀ s ∈ S, Periodic (fun t ↦ u (s, t)) 1) {s : ℝ} (hs : s ∈ S) (t : ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t + 1) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  -- Near `(s, t)` the map agrees with its translate by `(0, 1)`, which has the translated density.
  have hu1 : (fun w ↦ u (w + ((0 : ℝ), (1 : ℝ)))) =ᶠ[𝓝 (s, t)] u :=
    Filter.eventually_of_mem ((hS.prod isOpen_univ).mem_nhds (mk_mem_prod hs (mem_univ t)))
      fun ⟨s', t'⟩ hw ↦ by simpa using hper s' hw.1 t'
  have hH1 : (fun w : ℝ × ℝ ↦ H (w + ((0 : ℝ), (1 : ℝ))).2) = fun w ↦ H w.2 :=
    funext fun w ↦ by simpa using hHper w.2
  have h := ω.floerEnergyDensity_comp_add_right (fun _ _ ↦ 0) (fun w ↦ H w.2) u
    ((0 : ℝ), (1 : ℝ)) (s, t)
  simp only [hH1, Prod.mk_add_mk, add_zero] at h
  rw [← h, ω.floerEnergyDensity_congr_of_eventuallyEq _ _ hu1]

/-- For perturbation data `K_s ds + K_t dt` of period one in `t`, the Floer energy density along a
map `u` of period one in `t` has period one in `t`. -/
theorem floerEnergyDensity_add_one_of_periodic (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {u : ℝ × ℝ → M} (hper : ∀ s t, u (s, t + 1) = u (s, t)) (s t : ℝ) :
    ω.floerEnergyDensity Ks Kt u (s, t + 1) = ω.floerEnergyDensity Ks Kt u (s, t) := by
  -- The translates by `(0, 1)` of the data and of the map are themselves.
  have hu1 : (fun w ↦ u (w + ((0 : ℝ), (1 : ℝ)))) = u :=
    funext fun ⟨s, t⟩ ↦ by simpa using hper s t
  have hKs1 : (fun w ↦ Ks (w + ((0 : ℝ), (1 : ℝ)))) = Ks :=
    funext fun ⟨s, t⟩ ↦ by simpa using hKsper s t
  have hKt1 : (fun w ↦ Kt (w + ((0 : ℝ), (1 : ℝ)))) = Kt :=
    funext fun ⟨s, t⟩ ↦ by simpa using hKtper s t
  have h := ω.floerEnergyDensity_comp_add_right Ks Kt u ((0 : ℝ), (1 : ℝ)) (s, t)
  rw [hKs1, hKt1, hu1] at h
  simpa using h.symm

/-- For a Hamiltonian `H` of period one in time, the Floer energy density of `H_t dt` along a map
`u` of period one in `t` has period one in `t`. -/
theorem floerEnergyDensity_add_one (ω : SmoothTwoForm I M) {H : ℝ → M → ℝ}
    (hHper : Periodic H 1) {u : ℝ × ℝ → M} (hper : ∀ s t, u (s, t + 1) = u (s, t)) (s t : ℝ) :
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t + 1) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) :=
  ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) hper s t

/-- The Floer energy density of a map of period one in `t`, for data `K_s ds + K_t dt` of period
one in `t`, is integrable over `T × [-1, 1)` as soon as it is integrable over one period
`T × [0, 1)`. -/
theorem integrableOn_floerEnergyDensity_prod_Ico_neg_one_one_of_periodic
    (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    {u : ℝ × ℝ → M} (hper : ∀ s t, u (s, t + 1) = u (s, t)) {T : Set ℝ}
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (T ×ˢ Ico 0 1)) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) (T ×ˢ Ico (-1) 1) := by
  have h := integrableOn_prod_Ico_sub_add_of_periodic (μ := volume) (a := 0)
    (ω.floerEnergyDensity_add_one_of_periodic hKsper hKtper hper) (by rwa [zero_add])
  rw [zero_sub, zero_add] at h
  exact h

/-- **Translation-invariant maps have zero energy.** Suppose that `u` has finite energy over the
strip `ℝ × [0, 1]` for the cylindrical perturbation `K = H_t dt`, and is invariant on the open strip
`ℝ × (0, 1)` under the translation `(s, t) ↦ (s + c, t)` for some `c ≠ 0`. Then the energy of `u`
vanishes. No Floer equation, regularity of `u` or `H`, or nondegeneracy of `ω` is needed; for a
Floer cylinder, a map of zero energy is stationary. -/
theorem lintegral_floerEnergyDensity_eq_zero_of_periodic (ω : SmoothTwoForm I M) {H : ℝ → M → ℝ}
    {u : ℝ × ℝ → M} (hfin : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {c : ℝ} (hc : c ≠ 0) (hper : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, u (s + c, t) = u (s, t)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) = 0 := by
  refine setLIntegral_univ_prod_Icc_eq_zero_of_periodic hc
    ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun ⟨s, t⟩ hz ↦ ?_) hfin
  -- On the open strip the translate agrees with `u` nearby, so the energy densities agree.
  have hev : (fun w ↦ u (w + (c, 0))) =ᶠ[𝓝 (s, t)] u :=
    Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
      fun ⟨a, b⟩ hw ↦ by simpa using hper a b hw.2
  have h := ω.floerEnergyDensity_cylindrical_comp_add_right H u c (s, t)
  rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ hev, Prod.mk_add_mk, add_zero] at h
  simp only [← h]

end TauCeti.SmoothTwoForm
