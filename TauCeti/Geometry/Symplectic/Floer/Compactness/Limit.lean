/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
public import TauCeti.Geometry.Symplectic.Floer.DerivativeConvergence
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Floer.ParameterAugmentation
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of Floer solutions off the bubbling points

Let `(V, ω)` be a finite-dimensional symplectic vector space, `K = K_s ds + K_t dt` a
perturbation and `J(z, x)` a family of `ω`-tame almost complex structures on `V`, depending on the
domain point `z ∈ ℝ × ℝ`. The compactness theorem for Floer solutions
(`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`) extracts
from a sequence `uₖ` of solutions of `(du - X_K)^{0,1} = 0` with image in a compact set and energy
at most `E` a subsequence converging locally uniformly to a continuous map `v` off a finite set `Z`
of bubbling points. This file shows that, for smooth solutions, `v` is a Floer solution on the
complement of `Z` and the convergence holds in `C¹`:

* `v` is `C¹` on `Ω \ Z`, the derivatives `duₖ` converge to `dv` locally uniformly on `Ω \ Z`,
  and `v` solves `(dv - X_K)^{0,1} = 0` at every point of `Ω \ Z`;
* the energy of `v` over `Ω \ Z` is finite and at most `E`.

This is the statement of Gromov–Floer convergence away from the bubbling points: the limit is a
component of the limiting configuration, to which the bubbles at the points of `Z` and the
cylinders breaking off at the ends are to be attached.

The first point is the `C¹` convergence theorem for the coordinate equation
`∂ₜu - X(z, u) i = J(z, u)(∂ₛu - X(z, u) 1)`
(`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_floer`), read in the coordinate
`Complex.equivRealProdCLM` of the domain. For the equation
`∂ₜu - X(z, u)(0, 1) = J(z, u)(∂ₛu - X(z, u)(1, 0))` on `ℝ × ℝ`, with `C¹` data `J` and `X`, where
`J² = -1` along the solutions, and a finite-dimensional normed target, it is
`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub`; this form also applies
to the coordinate expressions of Floer solutions in a chart of a manifold. When the data also depend
on a parameter `pₙ → p₀` in a finite-dimensional normed space, as do the data
`J(cₙ + εₙ z, x)` and `εₙ X(cₙ + εₙ z, x)` of rescaled solutions, the derivatives converge to a
solution of the equation at `p₀`
(`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric`, by adjoining
the parameter to the target); this is the form used for rescaled solutions. In the form of the Floer
equation used here it is `TauCeti.SymplecticForm.tendstoLocallyUniformlyOn_fderiv_of_floer`. The
Floer equation is the coordinate equation for the Hamiltonian one-form `X = X_K`
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub`).
The second point comes from the accounting of the energy at the bubbling points below.

Applied to translates of one solution, the `C¹` convergence also describes its ends: where the loops
of a solution with bounded derivative converge uniformly to an orbit of the Hamiltonian, the defect
`∂t u - X_{H_t}(u)` tends to zero uniformly
(`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_of_tendstoUniformly`).

The energy that the limit loses is accounted for at the bubbling points. The energy densities
converge to that of `v` locally uniformly on `Ω \ Z`
(`TauCeti.SymplecticForm.tendstoLocallyUniformlyOn_floerEnergyDensity`), so along a further
subsequence every bubbling point `z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of
the discs `B_ε(z)` converge to `m z` plus the energy of `v` on the punctured disc. Moreover
`∫_{Ω \ Z} e(v) + ∑ m z ≤ E`
(`SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`,
from
`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`).
The mass of `z` is the energy available to the bubbles at `z`: the area of a bubble obtained by
rescaling at `z` is at most the lower limit of the energies of every disc about `z`
(`TauCeti.SymplecticForm.lintegral_symplecticForm_le_liminf_of_tendsto_rescale`). Since the
masses are at least `δ`, this accounting also gives the bound `∫_{Ω \ Z} e(v) ≤ E` of the `C¹`
theorem, which is read off from it.

The same holds for solutions in a symplectic chart of a manifold, in the namespace
`TauCeti.SmoothTwoForm` of `TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold`:
`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset` and
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`.

## Main results

* `TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub`: smooth solutions of
  the coordinate Floer equation on `ℝ × ℝ` with locally bounded derivatives converging pointwise
  converge in `C¹` to a solution.
* `TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric`: the same
  `C¹` convergence over converging parameters `pₙ → p₀`, for a finite-dimensional normed target,
  by adjoining the parameter.
* `TauCeti.SymplecticForm.tendstoLocallyUniformlyOn_fderiv_of_floer`: smooth Floer solutions
  with locally bounded derivatives converging pointwise converge in `C¹` to a Floer solution.
* `TauCeti.SymplecticForm.tendstoLocallyUniformly_fderiv_of_eventually_floer`: the derivatives
  converge also along a countably generated filter, for maps that solve the equation only
  eventually, near each point.
* `TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_of_tendstoUniformly`: the defect of a
  solution decays along an end where its loops converge uniformly to an orbit.
* `TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset`:
  smooth Floer solutions of bounded energy converge in `C¹` off finitely many bubbling points to a
  Floer solution of energy at most `E`.
* `SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`:
  along a further subsequence every bubbling point carries an energy mass of at least `δ`, and the
  energy of the limit and the masses together are at most `E`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Section 4.6 (convergence away from the bubbling points) and
  Section 8.1 (inhomogeneous equations).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The derivatives of solutions of the coordinate Floer equation converge.** Let `J` and `X` be
`C¹` on an open set `W ⊆ (ℝ × ℝ) × V`, and let `Ω ⊆ ℝ × ℝ` be open. Let `uₙ` be smooth solutions of
`∂ₜu - X(z, u)(0, 1) = J(z, u)(∂ₛu - X(z, u)(1, 0))` on `Ω`, along which `J² = -1`, whose
derivatives are bounded on each compact subset of `Ω` uniformly in `n`, and which converge
pointwise on `Ω` to a map `v` whose graph over `Ω` lies in `W`. Then `v` is `C¹` on `Ω`,
`duₙ → dv` locally uniformly on `Ω`, and `v` solves the equation on `Ω`. This is
`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_floer` read in the coordinate
`Complex.equivRealProdCLM` of the domain. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub
    {J : (ℝ × ℝ) × V → V →L[ℝ] V} {X : (ℝ × ℝ) × V → ℝ × ℝ →L[ℝ] V}
    {W : Set ((ℝ × ℝ) × V)} {Ω : Set (ℝ × ℝ)} (hW : IsOpen W) (hJ : ContDiffOn ℝ 1 J W)
    (hX : ContDiffOn ℝ 1 X W) (hΩ : IsOpen Ω) {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V}
    (hvW : ∀ z ∈ Ω, (z, v z) ∈ W) (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) Ω)
    (hJsq : ∀ n, ∀ z ∈ Ω, ∀ w, J (z, u n z) (J (z, u n z) w) = -w)
    (hfl : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z stdComplexLineImag - X (z, u n z) stdComplexLineImag =
      J (z, u n z) (fderiv ℝ (u n) z stdComplexLineReal - X (z, u n z) stdComplexLineReal))
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, fderiv ℝ v z stdComplexLineImag - X (z, v z) stdComplexLineImag =
        J (z, v z) (fderiv ℝ v z stdComplexLineReal - X (z, v z) stdComplexLineReal) := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set g : ℂ × V → (ℝ × ℝ) × V := fun q ↦ (e q.1, q.2)
  have hg {n : WithTop ℕ∞} : ContDiff ℝ n g := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  -- Derivatives of `u n ∘ e` are bounded on compact subsets of `e ⁻¹' Ω`.
  have hbd' : ∀ C, IsCompact C → C ⊆ e ⁻¹' Ω →
      ∃ M, ∀ n, ∀ y ∈ C, ‖fderiv ℝ (u n ∘ e) y‖ ≤ M := by
    intro C hC hCΩ
    obtain ⟨M, hM⟩ := hbd (e '' C) (hC.image e.continuous) (image_subset_iff.2 hCΩ)
    refine ⟨M * ‖(e : ℂ →L[ℝ] ℝ × ℝ)‖, fun n y hy ↦ ?_⟩
    rw [e.comp_right_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM n _ (mem_image_of_mem e hy)) (norm_nonneg _))
  -- The theorem in the complex coordinate, for `u n ∘ e` on `e ⁻¹' Ω`.
  obtain ⟨hv', hconv', heq'⟩ := tendstoLocallyUniformlyOn_fderiv_of_floer
    (J := fun q ↦ J (g q)) (X := fun q ↦ X (g q) ∘L (e : ℂ →L[ℝ] ℝ × ℝ))
    (W := g ⁻¹' W) (Ω := e ⁻¹' Ω) (u := fun n ↦ u n ∘ e) (v := v ∘ e)
    (hW.preimage (hg (n := 0)).continuous) (hJ.comp hg.contDiffOn (mapsTo_preimage g W))
    ((hX.comp hg.contDiffOn (mapsTo_preimage g W)).clm_comp contDiffOn_const)
    (hΩ.preimage e.continuous) (fun y hy ↦ hvW (e y) hy)
    (fun n ↦ (hu n).comp e.contDiff.contDiffOn (mapsTo_preimage e Ω))
    (fun n y hy w ↦ hJsq n (e y) hy w)
    (fun n y hy ↦ fderiv_comp_equivRealProdCLM_I_sub_iff_fderiv_stdComplexLineImag_sub.2
      (hfl n (e y) hy)) hbd' (fun y hy ↦ hlim (e y) hy)
  -- Back to the original coordinates.
  have hmaps : MapsTo e.symm Ω (e ⁻¹' Ω) := fun z hz ↦ by simpa using hz
  have hfd (w : ℝ × ℝ → V) (z : ℝ × ℝ) :
      fderiv ℝ w z = fderiv ℝ (w ∘ e) (e.symm z) ∘L (e.symm : ℝ × ℝ →L[ℝ] ℂ) := by
    rw [e.comp_right_fderiv, e.apply_symm_apply, ContinuousLinearMap.comp_assoc]
    simp
  refine ⟨?_, ?_, fun z hz ↦ ?_⟩
  · have h := hv'.comp e.symm.contDiff.contDiffOn hmaps
    exact h.congr fun z _ ↦ by simp
  · have h := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ V).flip
      (e.symm : ℝ × ℝ →L[ℝ] ℂ)).uniformContinuous.comp_tendstoLocallyUniformlyOn
        (hconv'.comp e.symm hmaps e.symm.continuous.continuousOn)
    convert h using 1 <;> funext <;> exact hfd _ _
  · have h := (fderiv_comp_equivRealProdCLM_I_sub_iff_fderiv_stdComplexLineImag_sub
      (u := v) (y := e.symm z)).1 (heq' (e.symm z) (hmaps hz))
    rwa [show equivRealProdCLM (e.symm z) = z from e.apply_symm_apply z] at h

/-- **The derivatives of solutions of the coordinate Floer equation converge over converging
parameters.** Let `J` and `X` depend on a parameter `p` of a finite-dimensional normed space `P` as
well as on the domain point `z ∈ ℝ × ℝ` and the target point `x ∈ V`, jointly `C¹` on an open set
`W ⊆ (P × (ℝ × ℝ)) × V`, and let `Ω ⊆ ℝ × ℝ` be open. Let `uₙ` be smooth solutions of
`∂ₜu - X((pₙ, z), u)(0, 1) = J((pₙ, z), u)(∂ₛu - X((pₙ, z), u)(1, 0))` on `Ω`, along which
`J² = -1`, whose derivatives are bounded on each compact subset of `Ω` uniformly in `n`. If
`pₙ → p₀` and `uₙ → v` pointwise on `Ω`, with `((p₀, z), v z) ∈ W` for `z ∈ Ω`, then `v` is `C¹`
on `Ω`, `duₙ → dv` locally uniformly on `Ω`, and `v` solves the equation for `p₀` on `Ω`. This
applies for instance to rescaled solutions, whose data `J(cₙ + εₙ z, x)` and `εₙ X(cₙ + εₙ z, x)`
depend on the parameter `(cₙ, εₙ)`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {J : (P × (ℝ × ℝ)) × V → V →L[ℝ] V} {X : (P × (ℝ × ℝ)) × V → ℝ × ℝ →L[ℝ] V}
    {W : Set ((P × (ℝ × ℝ)) × V)} {Ω : Set (ℝ × ℝ)} (hW : IsOpen W) (hJ : ContDiffOn ℝ 1 J W)
    (hX : ContDiffOn ℝ 1 X W) (hΩ : IsOpen Ω) {p : ℕ → P} {p₀ : P} {u : ℕ → ℝ × ℝ → V}
    {v : ℝ × ℝ → V} (hp : Tendsto p atTop (𝓝 p₀)) (hvW : ∀ z ∈ Ω, ((p₀, z), v z) ∈ W)
    (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) Ω)
    (hJsq : ∀ n, ∀ z ∈ Ω, ∀ w, J ((p n, z), u n z) (J ((p n, z), u n z) w) = -w)
    (hfl : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z stdComplexLineImag -
        X ((p n, z), u n z) stdComplexLineImag =
      J ((p n, z), u n z) (fderiv ℝ (u n) z stdComplexLineReal -
        X ((p n, z), u n z) stdComplexLineReal))
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, fderiv ℝ v z stdComplexLineImag - X ((p₀, z), v z) stdComplexLineImag =
        J ((p₀, z), v z)
          (fderiv ℝ v z stdComplexLineReal - X ((p₀, z), v z) stdComplexLineReal) := by
  -- Apply the theorem for a single datum to the solutions `z ↦ ((pₙ, 0), uₙ z)` of the data
  -- adjoining the parameter, whose derivatives are those of `uₙ` in the second factor.
  set L := ContinuousLinearMap.inr ℝ (P × P) V
  set S := ContinuousLinearMap.snd ℝ (P × P) V
  have hSL : S ∘L L = ContinuousLinearMap.id ℝ V := by
    ext x
    simp [S, L]
  have hdL (a : P × P) (f : ℝ × ℝ → V) (z : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ (a, f w)) z = L ∘L fderiv ℝ f z :=
    fderiv_const_prodMk a f z
  obtain ⟨hGc, hconv, hsol⟩ := tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub
    (J := augmentedJ J) (X := augmentedX X) (hW.preimage augmentedPoint.continuous)
    (contDiffOn_augmentedJ hJ) (contDiffOn_augmentedX hX) hΩ
    (u := fun n w ↦ ((p n, 0), u n w)) (v := fun w ↦ ((p₀, 0), v w))
    (fun z hz ↦ by simpa using hvW z hz) (fun n ↦ contDiffOn_const.prodMk (hu n))
    (fun n z hz w ↦ by ext <;> simp [hJsq n z hz])
    (fun n z hz ↦ by ext <;> simp [hdL, L, hfl n z hz])
    (fun C hC hCΩ ↦ by
      obtain ⟨M, hM⟩ := hbd C hC hCΩ
      exact ⟨‖L‖ * M, fun n z hz ↦ by
        rw [hdL]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hM n z hz) (norm_nonneg _))⟩)
    (fun z hz ↦ ((hp.prodMk_nhds tendsto_const_nhds).prodMk_nhds (hlim z hz)))
  refine ⟨?_, ?_, fun z hz ↦ ?_⟩
  · exact (S.contDiff.comp_contDiffOn hGc).congr fun z _ ↦ rfl
  · -- `duₙ = S ∘ d((pₙ, 0), uₙ)` and `dv = S ∘ d((p₀, 0), v)`.
    have h := (ContinuousLinearMap.compL ℝ (ℝ × ℝ) _ V
      S).uniformContinuous.comp_tendstoLocallyUniformlyOn hconv
    simp only [Function.comp_def, hdL, ContinuousLinearMap.compL_apply,
      ← ContinuousLinearMap.comp_assoc, hSL, ContinuousLinearMap.id_comp] at h
    exact h
  · have h := congrArg Prod.snd (hsol z hz)
    simpa [hdL, L] using h

end TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}

/-- **The derivatives of Floer solutions converge.** Let `K = K_s ds + K_t dt` be `C²` and `J(z, x)`
be `C¹` on an open set `W ⊆ (ℝ × ℝ) × V`, and let `Ω ⊆ ℝ × ℝ` be open. Let `uₙ` be smooth solutions
of the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on `Ω`, whose derivatives are bounded on
each compact subset of `Ω` uniformly in `n`, and which converge pointwise on `Ω` to a map `v` whose
graph over `Ω` lies in `W`. Then `v` is `C¹` on `Ω`, `duₙ → dv` locally uniformly on `Ω`, and `v`
solves the Floer equation on `Ω`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_floer (ω : SymplecticForm V)
    {W : Set ((ℝ × ℝ) × V)} {Ω : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) W) (hKt : ContDiffOn ℝ 2 (uncurry Kt) W)
    (hJ : ContDiffOn ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hΩ : IsOpen Ω) {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} (hvW : ∀ z ∈ Ω, (z, v z) ∈ W)
    (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) Ω)
    (hfl : ∀ n, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V) := by
  have hfl' (w : ℝ × ℝ → V) (z : ℝ × ℝ) :=
    ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub (Ks := Ks) (Kt := Kt)
      (J := J) (u := w) (z := z)
  obtain ⟨hv, hconv, heq⟩ := Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub
    (J := fun p ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (X := uncurry (ω.hamiltonianOneForm Ks Kt)) hW hJ
    (ω.contDiffOn_uncurry_hamiltonianOneForm hW hKs hKt) hΩ hvW hu
    (fun n z _ w ↦ AlmostComplexStructure.apply_apply _ w)
    (fun n z hz ↦ (hfl' (u n) z).1 (hfl n z hz)) hbd hlim
  exact ⟨hv, hconv, fun z hz ↦ (hfl' v z).2 (heq z hz)⟩

/-- **Pointwise limits of maps that eventually solve a Floer equation are limits in `C¹`.** Let
`K = K_s ds + K_t dt` be `C²` and `J(z, x)` be `C¹`. Let `w_k` be smooth maps, whose derivatives are
bounded on each compact set uniformly in `k`, that converge pointwise to a map `f` along a countably
generated filter. If near every point the `w_k` eventually solve the Floer equation
`(dw - X_K)^{0,1} = 0` for `J(z, w)`, then their derivatives converge to that of `f`, locally
uniformly. Compare `tendstoLocallyUniformlyOn_fderiv_of_floer`, for sequences of solutions. -/
theorem tendstoLocallyUniformly_fderiv_of_eventually_floer {ω : SymplecticForm V}
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {f : ℝ × ℝ → V}
    (hw : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (w k))
    (hbd : ∀ C, IsCompact C → ∃ M, ∀ k, ∀ z ∈ C, ‖fderiv ℝ (w k) z‖ ≤ M)
    (hF : ∀ z₀ : ℝ × ℝ, ∃ Ω ∈ 𝓝 z₀, ∀ᶠ k in l, ∀ z ∈ Ω,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w k z))
        (ω.perturbedFDeriv Ks Kt (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hlim : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (f z))) :
    TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ f) l := by
  -- Uniform convergence on compact sets is detected by sequences.
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun C hC ↦
    tendstoUniformlyOn_iff_seq_tendstoUniformlyOn.2 fun k hk ↦
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 fun U hU z₀ _ ↦ ?_
  -- Near `z₀` a tail of the sequence solves the equation.
  obtain ⟨Ω', hΩ', h⟩ := hF z₀
  obtain ⟨Ω, hΩΩ', hΩ, hz₀⟩ := _root_.mem_nhds_iff.1 hΩ'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hk.eventually h)
  obtain ⟨t, ht, hev⟩ := (ω.tendstoLocallyUniformlyOn_fderiv_of_floer isOpen_univ
    hKs.contDiffOn hKt.contDiffOn hJ.contDiffOn hΩ (fun _ _ ↦ mem_univ _)
    (fun n ↦ (hw (k (n + N))).contDiffOn)
    (fun n z hz ↦ hN _ (Nat.le_add_left N n) z (hΩΩ' hz))
    (fun C hC _ ↦ (hbd C hC).imp fun _ hM n ↦ hM _)
    fun z _ ↦ ((hlim z).comp hk).comp (tendsto_add_atTop_nat N)).2.1 U hU z₀ hz₀
  rw [hΩ.nhdsWithin_eq hz₀] at ht
  refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, ?_⟩
  rw [← map_add_atTop_eq_nat N]
  exact hev

/-- **The defect decays where the loops converge to an orbit.** Let `u` be a map that is smooth, has
derivative bounded by `M` and solves the Floer equation of `(Jₑ_t, 0, H_t)` on the windows
`|s - s₀| < 1`, for `s₀` eventually along a translation-invariant filter `l`. If its loops converge
uniformly along `l` to a solution `x` of `x' = X_{H_t}(x)`, then the defect `∂t u - X_{H_t}(u)`
tends to zero along `l`, uniformly in `t ∈ [0, 1]`: the derivatives of the translates of `u`
converge to the derivative of the stationary cylinder `(s, t) ↦ x(t)`. -/
theorem tendstoUniformlyOn_sliceDefect_of_tendstoUniformly {ω : SymplecticForm V}
    {u : ℝ × ℝ → V} {H : ℝ → V → ℝ} {Je : ℝ → V → AlmostComplexStructure V}
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : ∀ a, Tendsto (· + a) l l)
    (hu : ∀ᶠ s₀ in l, ContDiffOn ℝ (⊤ : ℕ∞) u (Ioo (s₀ - 1) (s₀ + 1) ×ˢ univ)) {M : ℝ}
    (hM : ∀ᶠ s₀ in l, ∀ z : ℝ × ℝ, z.1 ∈ Ioo (s₀ - 1) (s₀ + 1) → ‖fderiv ℝ u z‖ ≤ M)
    (hF : ∀ᶠ s₀ in l, ∀ z : ℝ × ℝ, z.1 ∈ Ioo (s₀ - 1) (s₀ + 1) →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Je z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hlim : TendstoUniformly (fun s t ↦ u (s, t)) x l) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 l
      (Icc 0 1) := by
  refine tendstoUniformlyOn_sliceDefect_of_fderiv
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) (hH.of_le one_le_two)).continuous hx
    hlim.tendstoUniformlyOn (tendstoUniformlyOn_iff_seq_tendstoUniformlyOn.2 fun σ hσ ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hσ.eventually (hF.and (hu.and hM)))
  -- The translates `w_n = u(· + (σ_{n + N}, 0))` solve one equation on the window `|s| < 1`.
  set w : ℕ → ℝ × ℝ → V := fun n z ↦ u (z + (σ (n + N), 0))
  have hwin (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1 ×ˢ univ) :
      (z + (σ (n + N), 0)).1 ∈ Ioo (σ (n + N) - 1) (σ (n + N) + 1) := by
    simp only [Prod.fst_add, mem_Ioo]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hdw (n : ℕ) (z : ℝ × ℝ) : fderiv ℝ (w n) z = fderiv ℝ u (z + (σ (n + N), 0)) :=
    fderiv_comp_add_right _
  have hconv := (ω.tendstoLocallyUniformlyOn_fderiv_of_floer (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ H w.2) (J := fun w ↦ Je w.2) (W := univ) (Ω := Ioo (-1 : ℝ) 1 ×ˢ univ)
    (u := w) (v := fun z ↦ x z.2) isOpen_univ contDiffOn_const
    (contDiff_uncurry_cylindrical hH).contDiffOn
    (hJe.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    (isOpen_Ioo.prod isOpen_univ) (fun _ _ ↦ mem_univ _)
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2.1.comp
      (contDiff_id.add contDiff_const).contDiffOn fun z hz ↦ ⟨hwin n hz, mem_univ _⟩)
    (fun n z hz ↦ ?_) (fun C _ hC ↦ ⟨M, fun n z hz ↦
      (hdw n z).symm ▸ (hN (n + N) (Nat.le_add_left N n)).2.2 _ (hwin n (hC hz))⟩)
    fun z _ ↦ ?_).2.1
  · have h := hconv.tendstoUniformlyOn_slice_right (a := (0 : ℝ)) (K := Icc 0 1) isCompact_Icc
      fun t _ ↦ ⟨by simp, mem_univ t⟩
    intro U hU
    rw [← Filter.map_add_atTop_eq_nat N, eventually_map]
    refine (h U hU).mono fun n hn t ht ↦ ?_
    have hxt : fderiv ℝ (fun z : ℝ × ℝ ↦ x z.2) (0, t) =
        (fderiv ℝ x t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      ((hx t).differentiableAt.hasFDerivAt.comp (0, t) hasFDerivAt_snd).fderiv
    simpa [hdw, hxt] using hn t ht
  · have hz' := (hN (n + N) (Nat.le_add_left N n)).1 (z + (σ (n + N), 0)) (hwin n hz)
    rw [Prod.snd_add, add_zero] at hz'
    rw [← ω.perturbedFDeriv_comp_add_right] at hz'
    simpa using hz'
  · have h := (hlim.tendsto_at z.2).comp ((hl z.1).comp (hσ.comp (tendsto_add_atTop_nat N)))
    refine h.congr fun n ↦ ?_
    simp only [w, Function.comp_apply]
    congr 1
    ext <;> simp [add_comm]

/-- **The energy of the bubbling points.** In the situation of
`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset`, a
further subsequence `φ` attaches to every bubbling point `z ∈ Z` a mass `m z ≥ δ`: for every small
`ε > 0` the Floer energy of `u_{φ n}` over the disc `B_ε(z)` converges to `m z` plus the energy of
the limit `v` over the punctured disc, and the energy of `v` over `Ω \ Z` together with the masses
is at most `E`, so no energy is created in the limit. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset
    (ω : SymplecticForm V) {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {K : Set V}
    (hW : IsOpen W) (hKs : ContDiffOn ℝ 3 (uncurry Ks) W)
    (hKt : ContDiffOn ℝ 3 (uncurry Kt) W)
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJt : ∀ z ∈ D, ∀ x ∈ K, ω.Tames (J z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃E : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedFDeriv Ks Kt (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity Ks Kt (u k) z ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        ContDiffOn ℝ 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0,
          Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ z in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v z) + ∑ z ∈ Z, m z ≤ E := by
  obtain ⟨δ, hδ, hconv⟩ :=
    ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset hW hKs hKt hJ hD hK hDKW hJt
  refine ⟨δ, hδ, fun Ω u E hΩ hΩD hu hfl huK hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZΩ, -, hconc, hbd, -, hvK, hlim⟩ :=
    hconv hΩ hΩD (fun k ↦ (hu k).of_le (WithTop.coe_le_coe.2 le_top)) hfl huK hint hE
  set S := Ω \ (Z : Set (ℝ × ℝ))
  have hS : IsOpen S := hΩ.sdiff Z.finite_toSet.isClosed
  have hvW (z : ℝ × ℝ) (hz : z ∈ S) : (z, v z) ∈ W := hDKW ⟨hΩD hz.1, hvK hz⟩
  obtain ⟨hv, hdlim, hveq⟩ := ω.tendstoLocallyUniformlyOn_fderiv_of_floer hW
    (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num)) (hJ.of_le (by norm_num)) hS hvW
    (fun n ↦ (hu (φ n)).mono sdiff_subset) (fun n z hz ↦ hfl (φ n) z hz.1) hbd
    (fun z hz ↦ hlim.tendsto_at hz)
  have hX := (ω.contDiffOn_uncurry_hamiltonianOneForm (n := 0) hW (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num))).continuousOn
  have hnn (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) : 0 ≤ ω.floerEnergyDensity Ks Kt (u (φ n)) z :=
    ω.floerEnergyDensity_nonneg (hJt z (hΩD hz) _ (huK (φ n) hz)) (hfl (φ n) z hz)
  -- The energy densities converge locally uniformly off the bubbling points.
  have hdens := ω.tendstoLocallyUniformlyOn_floerEnergyDensity hS hv.continuousOn
    (hv.continuousOn_fderiv_of_isOpen hS le_rfl)
    (fun z hz ↦ hX.continuousAt (hW.mem_nhds (hvW z hz))) hlim hdlim
  -- The energy of `v` over `S` is finite, and the bubbling points carry masses at least `δ`.
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration hΩ hZΩ
      hnn (fun n ↦ hint (φ n)) (fun n ↦ hE (φ n)) hdens hconc
  exact ⟨φ ∘ ψ, Z, v, m, hφ.comp hψ, hZΩ, hconcψ, hv, hvK, hlim.comp_tendsto hψ.tendsto_atTop,
    hdlim.comp_tendsto hψ.tendsto_atTop, hveq, hint_v, hδm, hm, hmE⟩

/-- **Floer solutions of bounded energy converge in `C¹` off finitely many bubbling points.** Let
`K = K_s ds + K_t dt` be `C³` and `J(z, x)` be `C²` on an open set `W ⊆ (ℝ × ℝ) × V` containing
`D × K` for compact `D ⊆ ℝ × ℝ` and `K ⊆ V`, with `J(z, x)` tamed by `ω` on `D × K`. There is a
threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions of the Floer equation
`(du - X_K)^{0,1} = 0` for `J(z, u)` on an open set `Ω ⊆ D`, with image in `K` and Floer energy
`∫_Ω ω(∂ₛuₖ - X_{K_s}, ∂ₜuₖ - X_{K_t}) ≤ E`. Then there are a subsequence `φ`, a finite set
`Z ⊆ Ω` with `#Z * δ ≤ E`, and a map `v : Ω \ Z → K` such that along `φ` every disc about a point of
`Z` eventually carries Floer energy at least `δ`, `u_{φ n} → v` and `du_{φ n} → dv` locally
uniformly on `Ω \ Z`, `v` is a `C¹` solution of the Floer equation on `Ω \ Z`, and the Floer energy
of `v` over `Ω \ Z` is finite and at most `E`. See also
`SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`
for the energy masses at the bubbling points. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset
    (ω : SymplecticForm V) {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {K : Set V}
    (hW : IsOpen W) (hKs : ContDiffOn ℝ 3 (uncurry Ks) W)
    (hKt : ContDiffOn ℝ 3 (uncurry Kt) W)
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJt : ∀ z ∈ D, ∀ x ∈ K, ω.Tames (J z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃E : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedFDeriv Ks Kt (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity Ks Kt (u k) z ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        ContDiffOn ℝ 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z) ∧
        ∫ z in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v z ≤ E := by
  obtain ⟨δ, hδ, hconv⟩ :=
    ω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset hW hKs hKt
      hJ hD hK hDKW hJt
  refine ⟨δ, hδ, fun Ω u E hΩ hΩD hu hfl huK hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hlim, hdlim, hveq, hint_v, hm, -, hmE⟩ :=
    hconv hΩ hΩD hu hfl huK hint hE
  have hv0 : 0 ≤ ∫ z in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v z :=
    setIntegral_nonneg (hΩ.sdiff Z.finite_toSet.isClosed).measurableSet fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJt z (hΩD hz.1) _ (hvK hz)) (hveq z hz)
  have hcard : Z.card * δ ≤ ∑ z ∈ Z, m z := by simpa using Z.card_nsmul_le_sum m δ hm
  have hδ0 : 0 ≤ Z.card * δ := by positivity
  exact ⟨φ, Z, v, hφ, hZΩ, by linarith, hconc, hv, hvK, hlim, hdlim, hveq, hint_v, by linarith⟩

end TauCeti.SymplecticForm
