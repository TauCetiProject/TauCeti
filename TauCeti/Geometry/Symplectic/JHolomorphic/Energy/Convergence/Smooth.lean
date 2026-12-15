/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Bubbling
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Smooth convergence away from bubbling points

Let `J` be a smooth almost complex structure, written as a matrix-valued function
`J : V → (V →L[ℝ] V)` on an open set `W` of a finite-dimensional real inner product space, and let
`K ⊆ W` be compact with `J(x)² = -1` on `K`. A sequence of solutions of `∂ₜu = J(u) ∂ₛu` on an
open set `Ω ⊆ ℂ`, with image in `K` and uniformly bounded energy, has a subsequence converging
in `C^∞` on compact subsets of `Ω \ Z`, for a finite set `Z` of bubbling points at which energy
at least `δ` concentrates. The limit is smooth on `Ω \ Z`, takes values in `K` and solves the same
equation there
(`TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_iteratedFDeriv_subseq_off_finset`). This
upgrades the locally uniform convergence of
`TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset` to convergence with all
derivatives, the convergence modulo bubbling of McDuff–Salamon, Section 4.6, in the flat model.

The bubbling points and the derivative bounds on compact subsets of `Ω \ Z` are
`TauCeti.exists_pos_forall_exists_strictMono_finset_norm_fderiv_le`. With these bounds, the
compactness theorem for the nonlinear Cauchy–Riemann equation under gradient bounds
`TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le`
applies on `Ω \ Z` to the equation `∂ₛu + J(u) ∂ₜu = 0`, which follows from `∂ₜu = J(u) ∂ₛu`
since `J(u)² = -1`. That theorem asks for data smooth on all of `V`, so `J` is first replaced by a
globally smooth map agreeing with it on `K`
(`ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed`); along maps with values in `K` the
equations do not see the difference.

The rescaled bubbles at the points of `Z` are not constructed here.

## Main results

* `TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_iteratedFDeriv_subseq_off_finset`:
  bounded-energy `J`-holomorphic maps with compact target image have a subsequence converging in
  `C^∞` on compact subsets of the complement of finitely many bubbling points.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and Appendix B.4.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {J : V → V →L[ℝ] V} {W K : Set V}

/-- **Smooth compactness off finitely many bubbling points.** Let `J` be smooth on an open set
`W` containing a compact set `K`, with `J(x)² = -1` on `K`. There is a threshold `δ > 0` with the
following property. Let `Ω ⊆ ℂ` be open and let `uₖ` be `C³` solutions of `∂ₜu = J(u) ∂ₛu` on
`Ω` with image in `K`, integrable energy density and energy `∫ ‖∂ₛuₖ‖² ≤ E`. Then there are a
subsequence `φ`, a finite set `Z ⊆ Ω` with `#Z * δ ≤ E`, and a map `v` such that:

* along `φ`, every disc about a point of `Z` eventually carries energy at least `δ` in `Ω`;
* `v` is smooth on `Ω \ Z`, solves `∂ₜv = J(v) ∂ₛv` there and maps it into `K`;
* the derivatives of every order of the `u_{φ n}` converge to those of `v`, locally uniformly on
  `Ω \ Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_iteratedFDeriv_subseq_off_finset
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ∞ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) :
    ∃ δ > 0, ∀ ⦃Ω : Set ℂ⦄ ⦃u : ℕ → ℂ → V⦄ ⦃E : ℝ⦄, IsOpen Ω →
      (∀ k, ContDiffOn ℝ 3 (u k) Ω) →
      (∀ k, ∀ y ∈ Ω, fderiv ℝ (u k) y I = J (u k y) (fderiv ℝ (u k) y 1)) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, IntegrableOn (fun y ↦ ‖fderiv ℝ (u k) y 1‖ ^ 2) Ω) →
      (∀ k, ∫ y in Ω, ‖fderiv ℝ (u k) y 1‖ ^ 2 ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → V), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ‖fderiv ℝ (u (φ n)) y 1‖ ^ 2) ∧
        ContDiffOn ℝ ∞ v (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, fderiv ℝ v y I = J (v y) (fderiv ℝ v y 1)) ∧
        MapsTo v (Ω \ ↑Z) K ∧
        ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ k (u (φ n)))
          (iteratedFDeriv ℝ k v) atTop (Ω \ ↑Z) := by
  obtain ⟨δ, hδ, hδprop⟩ := exists_pos_forall_exists_strictMono_finset_norm_fderiv_le hW
    (hJ.of_le (WithTop.coe_le_coe.2 le_top)) hK hKW hJsq
  -- A globally smooth structure agreeing with `J` on `K`, where all the maps take their values.
  obtain ⟨J', hJ', -, -, hJ'K⟩ :=
    hJ.exists_contDiff_eventuallyEq_on_isClosed (n := ⊤) hK.isClosed hW hKW
  have hJJ' : EqOn J' J K := fun x hx ↦ (hJ'K x hx).eq_of_nhds
  refine ⟨δ, hδ, fun Ω u E hΩ hu hCR huK hint hE ↦ ?_⟩
  obtain ⟨ψ, hψ, Z, hZΩ, hZE, hconc, hb⟩ := hδprop hΩ hu hCR huK hint hE
  let D : Opens ℂ := ⟨Ω \ ↑Z, hΩ.sdiff Z.finite_toSet.isClosed⟩
  have hDΩ : (D : Set ℂ) ⊆ Ω := sdiff_subset
  have hsq (k : ℕ) (z : ℂ) (hz : z ∈ Ω) : J' (u k z) * J' (u k z) = -1 :=
    ContinuousLinearMap.ext fun w ↦ by
      simpa [hJJ' (huK k hz)] using hJsq _ (huK k hz) w
  -- On `D` the maps solve `∂ₛu + J'(u) ∂ₜu = 0`, a weak equation with smooth global data.
  obtain ⟨σ, v, hσ, hv, -, hconv⟩ :=
    exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
      (Ω := D) (p := ⊤) (J := fun _ _ ↦ J') (η := fun _ _ _ ↦ 0) (J₀ := fun _ ↦ J')
      (η₀ := fun _ _ ↦ 0) (u := fun n ↦ u (ψ n)) ENNReal.coe_lt_top
      (fun _ ↦ hJ'.comp contDiff_snd) (fun _ ↦ contDiff_const)
      (fun _ ↦ tendstoLocallyUniformly_const _) (fun _ ↦ tendstoLocallyUniformly_const _)
      (fun _ ↦ ae_restrict_of_forall_mem D.isOpen.measurableSet fun z hz ↦ hsq _ z (hDΩ hz))
      (fun n ↦ isWeakCauchyRiemannOn_of_contDiffOn (((hu (ψ n)).of_le (by norm_num)).mono hDΩ)
        fun z hz ↦ by
          rw [hCR (ψ n) z (hDΩ hz), hJJ' (huK _ (hDΩ hz)), hJsq _ (huK _ (hDΩ hz)), add_neg_cancel])
      (fun C hCD _ ↦ ⟨K, hK, fun n ↦ (huK (ψ n)).mono_left (hCD.trans hDΩ)⟩)
      fun C hCD hC ↦ hb C hC hCD
  -- The limit is the pointwise limit of the maps, and of their derivatives.
  have hval (z : ℂ) (hz : z ∈ (D : Set ℂ)) :
      Tendsto (fun n ↦ u (ψ (σ n)) z) atTop (𝓝 (v z)) :=
    (tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1 (hconv 0)).tendsto_at hz
  have hder (z : ℂ) (hz : z ∈ (D : Set ℂ)) (w : ℂ) :
      Tendsto (fun n ↦ fderiv ℝ (u (ψ (σ n))) z w) atTop (𝓝 (fderiv ℝ v z w)) := by
    simpa [Function.comp_def, iteratedFDeriv_one_apply] using
      ((continuous_eval_const (fun _ : Fin 1 ↦ w)).tendsto _).comp ((hconv 1).tendsto_at hz)
  have hvK : MapsTo v D K := fun z hz ↦ hK.isClosed.mem_of_tendsto (hval z hz)
    (Eventually.of_forall fun n ↦ huK _ (hDΩ hz))
  refine ⟨ψ ∘ σ, Z, v, hψ.comp hσ, hZΩ, hZE, fun z hz ε hε ↦
    hσ.tendsto_atTop.eventually (hconc z hz ε hε), hv, fun z hz ↦ ?_, hvK, hconv⟩
  -- The equation passes to the limit pointwise, since `J` is continuous at `v z ∈ K`.
  have hJc : ContinuousAt J (v z) := hJ.continuousOn.continuousAt (hW.mem_nhds (hKW (hvK hz)))
  refine tendsto_nhds_unique (hder z hz I) ?_
  simpa only [hCR _ z (hDΩ hz), Function.comp_def] using
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      ((hJc.tendsto.comp (hval z hz)).prodMk_nhds (hder z hz 1))

end TauCeti
