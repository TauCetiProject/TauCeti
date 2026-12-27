/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Bound
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Floer solutions in a manifold with bounded energy density

Let `ω` be a nondegenerate two-form on a manifold `M`, such as a closed symplectic manifold, and
let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` for a perturbation `K = K_s ds + K_t dt`
and almost complex structures `J` on the tangent spaces of `M`. Without a metric on `M`, the size
of the derivative of `u` is measured through a differentiable map `e : M → F` into a normed space,
such as the Whitney embedding of a closed manifold
(`TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact`), with `J` uniformly tame with
respect to `e`: `c ‖d e v‖² ≤ ω(v, J v)` for a constant `c > 0`.

* **The energy density bounds the derivative.** If the pushforwards `d e (X_{K_s})` and
  `d e (X_{K_t})` of the Hamiltonian vector fields are at most `B`, then at a solution
  `‖d (e ∘ u)‖ ≤ 2 (√(ρ / c) + B)`, where `ρ = ω(∂ₛu - X_{K_s}, ∂ₜu - X_{K_t})` is the Floer energy
  density (`TauCeti.SmoothTwoForm.IsNondegenerate.norm_fderiv_comp_le`). Writing
  `a = ∂ₛu - X_{K_s}`, the Floer equation says `∂ₜu - X_{K_t} = J a`, and `ρ = ω(a, J a)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_eq_symplecticFormAt`) bounds
  both `c ‖d e a‖²` and `c ‖d e (J a)‖² ≤ ω(J a, J J a) = ρ`.
* **Lipschitz bounds where the energy density is bounded.** On a convex set where the density is at
  most `A`, the map `e ∘ u` is Lipschitz with constant `2 (√(A / c) + B)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.lipschitzOnWith_comp_of_floerEnergyDensity_le`).
* **Annuli of bounded energy density have bounded image.** If `ρ ≤ A` on an annulus
  `t₁ ≤ |w - w₀| ≤ t₂` of the complex coordinate `w` of `ℝ × ℝ` (`Complex.equivRealProdCLM`), any
  two of its points have images within `2 (√(A / c) + B) (π t₂ + (t₂ - t₁))` through `e`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.dist_le_of_floerEnergyDensity_le_annulus`).
* **Circles of small scaled energy density have small image.** If `|w - w₀|² ρ ≤ η` on the circle
  `|w - w₀| = t`, any two of its points have images within `2π (√(η / c) + B t)` through `e`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_circle`). This
  bounds the images of the circles of the necks in bubbling. The same bound on an annulus
  `t₁ ≤ |w - w₀| ≤ t₂`, `t₁ > 0`, gives images within `2 (√(η / c) / t₁ + B) (π t₂ + (t₂ - t₁))`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_annulus`),
  which is small on the collars of bounded modulus of a neck. The energy density is nonnegative
  where the structures are uniformly tame with respect to `e`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_nonneg_of_mul_sq_le`).
* **The energy density bounds every two-form.** If `M` is compact and a retract of an open subset
  of `F` through `e`, then for a continuous two-form `φ` on `M` the integrand
  `‖φ(∂ₛu, ∂ₜu)‖` is at most `A (ρ + B²)` for a constant `A` depending only on `φ` and `c`
  (`IsNondegenerate.exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity_add_sq`, in the
  namespace `TauCeti.SmoothTwoForm`), so at most `A ρ` where the perturbation vanishes, and at most
  `A (ρ + 1)` for a constant `A` depending on `φ`, `c` and `B`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity`).
* **Compactness where the energy density is bounded.** A sequence of solutions on an open set
  `Ω` of the domain with values in a compact set `K ⊆ M`, on which `e` is injective, and with
  energy densities bounded on every compact subset of `Ω`, has a subsequence converging locally
  uniformly on `Ω` through `e`, and pointwise in `M`, to a continuous limit with values in `K`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_tendstoLocallyUniformlyOn_comp`).
  The derivative bounds make the maps `e ∘ uₙ` equicontinuous, the Arzelà–Ascoli theorem applies
  to them, and since `e` restricts to a closed embedding of `K` their limit is read back in `K`
  (`IsCompact.exists_tendsto_of_tendsto_comp`).
* **Compactness on exhausting discs.** The same holds for solutions defined on closed discs of
  radii `Rₙ → ∞`, with energy densities bounded on these discs by a common constant: a subsequence
  converges locally uniformly on all of `ℝ × ℝ`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_tendstoLocallyUniformly_comp`). This
  applies to the rescaled solutions at a bubbling point.

These are steps of Gromov–Floer compactness for a manifold target. Away from the bubbling points
the energy densities are locally bounded along a subsequence, so by the second result the solutions
converge there; and the rescaled solutions at a bubbling point converge by the third
(`TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit`). This file gives only continuous limits.
The limit off the bubbling points is shown to be `C¹` in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling`, and the rescaled solutions are shown to
converge in `C¹` to a nonconstant bubble in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit`
(`IsNondegenerate.exists_rescale_tendstoLocallyUniformly_fderiv_extChartAt_comp`, in the namespace
`TauCeti.SmoothTwoForm`).
Locating the bubbling points, which needs a lower bound on the energy concentrating at each of
them, is not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ} {e : M → F}

/-- **The energy density bounds the derivative, measured through `e`.** Let `u` solve the Floer
equation `(du - X_K)^{0,1} = 0` at `z` for a structure `J` on `T_(u z) M` which is uniformly tame
with respect to `e : M → F`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and let the pushforwards
`d e (X_{K_s})` and `d e (X_{K_t})` of the Hamiltonian vector fields at `u z` be at most `B`. Then
`‖d (e ∘ u)(z)‖ ≤ 2 (√(ρ / c) + B)` for the Floer energy density `ρ` of `u` at `z`. -/
theorem IsNondegenerate.norm_fderiv_comp_le (hω : ω.IsNondegenerate)
    {J : AlmostComplexStructure (TangentSpace I (u z))} {c B : ℝ} (hc : 0 < c)
    (he : MDifferentiableAt I 𝓘(ℝ, F) e (u z)) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hJc : ∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J v))
    (hBs : ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    ‖fderiv ℝ (e ∘ u) z‖ ≤ 2 * (√(ω.floerEnergyDensity Ks Kt u z / c) + B) := by
  set σ := hω.symplecticFormAt (u z)
  set a := ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal with ha
  have him : ω.perturbedMFDeriv Ks Kt u z stdComplexLineImag = J a := by
    simpa only [ContinuousLinearMap.coe_coe] using h.apply_stdComplexLineImag
  -- The energy density is `ω(a, J a)`, and it also equals `ω(J a, J (J a))`.
  have hρ : ω.floerEnergyDensity Ks Kt u z = σ a (J a) :=
    hω.floerEnergyDensity_eq_symplecticFormAt h
  have hρ' : ω.floerEnergyDensity Ks Kt u z = σ (J a) (J (J a)) := by
    rw [hρ, AlmostComplexStructure.apply_apply, ← σ.neg_eq (J a) a]
    simp
  have hroot {b : TangentSpace I (u z)}
      (hb : c * ‖mvfderiv I e (u z) b‖ ^ 2 ≤ ω.floerEnergyDensity Ks Kt u z) :
      ‖mvfderiv I e (u z) b‖ ≤ √(ω.floerEnergyDensity Ks Kt u z / c) := by
    refine (abs_norm (mvfderiv I e (u z) b)).symm.le.trans (Real.abs_le_sqrt ?_)
    rwa [le_div_iff₀ hc, mul_comm]
  have hra := hroot (hρ ▸ hJc a)
  have hrJa := hroot (hρ' ▸ hJc (J a))
  -- The chain rule for `e ∘ u`, with `∂ₛu = a + X_{K_s}` and `∂ₜu = J a + X_{K_t}`.
  have hd (w : ℝ × ℝ) : fderiv ℝ (e ∘ u) z w =
      mvfderiv I e (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w) :=
    (mvfderiv_eq_fderiv_apply (e ∘ u) z w).symm.trans (mvfderiv_comp_apply z he hu _)
  have hs : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal =
      a + ω.hamiltonianVectorField (Ks z) (u z) := by
    rw [ha, perturbedMFDeriv_apply_stdComplexLineReal, sub_add_cancel]
  have ht : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag =
      J a + ω.hamiltonianVectorField (Kt z) (u z) := by
    rw [← him, perturbedMFDeriv_apply_stdComplexLineImag, sub_add_cancel]
  have hs' : ‖fderiv ℝ (e ∘ u) z (1, 0)‖ ≤ √(ω.floerEnergyDensity Ks Kt u z / c) + B := by
    rw [← stdComplexLineReal_eq, hd, hs, map_add]
    exact (norm_add_le _ _).trans (add_le_add hra hBs)
  have ht' : ‖fderiv ℝ (e ∘ u) z (0, 1)‖ ≤ √(ω.floerEnergyDensity Ks Kt u z / c) + B := by
    rw [← stdComplexLineImag_eq, hd, ht, map_add]
    exact (norm_add_le _ _).trans (add_le_add hrJa hBt)
  calc ‖fderiv ℝ (e ∘ u) z‖ ≤ ‖fderiv ℝ (e ∘ u) z (1, 0)‖ + ‖fderiv ℝ (e ∘ u) z (0, 1)‖ :=
        (fderiv ℝ (e ∘ u) z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one
    _ ≤ _ := by linarith

/-- **A bound on the energy density bounds the derivative, measured through `e`.** Under the
hypotheses of `TauCeti.SmoothTwoForm.IsNondegenerate.norm_fderiv_comp_le`, if the Floer energy
density of `u` at `z` is at most `A`, then `‖d (e ∘ u)(z)‖ ≤ 2 (√(A / c) + B)`. -/
theorem IsNondegenerate.norm_fderiv_comp_le_of_floerEnergyDensity_le (hω : ω.IsNondegenerate)
    {J : AlmostComplexStructure (TangentSpace I (u z))} {c A B : ℝ} (hc : 0 < c)
    (he : MDifferentiableAt I 𝓘(ℝ, F) e (u z)) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hJc : ∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J v))
    (hBs : ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hA : ω.floerEnergyDensity Ks Kt u z ≤ A) :
    ‖fderiv ℝ (e ∘ u) z‖ ≤ 2 * (√(A / c) + B) :=
  (hω.norm_fderiv_comp_le hc he hu hJc hBs hBt h).trans (by gcongr)

/-- **Where the energy density is bounded, solutions are Lipschitz through `e`.** Let `u` solve
the Floer equation `(du - X_K)^{0,1} = 0` on a convex set `s ⊆ ℝ × ℝ`, for structures `J` uniformly
tame with respect to `e : M → F`, `c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and with the pushforwards
`d e (X_{K_s})`, `d e (X_{K_t})` along `u` at most `B`. If the Floer energy density of `u` is at
most `A` on `s`, then `e ∘ u` is Lipschitz on `s` with constant `2 (√(A / c) + B)`. -/
theorem IsNondegenerate.lipschitzOnWith_comp_of_floerEnergyDensity_le (hω : ω.IsNondegenerate)
    {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    {c A B : ℝ} (hc : 0 < c) (he : ∀ z ∈ s, MDifferentiableAt I 𝓘(ℝ, F) e (u z))
    (hu : ∀ z ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hJc : ∀ z ∈ s, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z v))
    (hBs : ∀ z ∈ s, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ∀ z ∈ s, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    (hfloer : ∀ z ∈ s, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hρ : ∀ z ∈ s, ω.floerEnergyDensity Ks Kt u z ≤ A) :
    LipschitzOnWith (2 * (√(A / c) + B)).toNNReal (e ∘ u) s := by
  refine hs.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact mdifferentiableAt_iff_differentiableAt.1 ((he z hz).comp z (hu z hz))
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc (he z hz) (hu z hz) (hJc z hz)
      (hBs z hz) (hBt z hz) (hfloer z hz) (hρ z hz)).trans (Real.le_coe_toNNReal _)

/-- **Uniform tameness through `e` makes the energy density nonnegative.** If `u` solves the Floer
equation `(du - X_K)^{0,1} = 0` at `z` for a structure `J` on `T_(u z) M` with
`c ‖d e v‖² ≤ ω(v, J v)` for some `c ≥ 0`, then the Floer energy density of `u` at `z`, which is
`ω(a, J a)` for `a = ∂ₛu - X_{K_s}`, is nonnegative. -/
theorem IsNondegenerate.floerEnergyDensity_nonneg_of_mul_sq_le (hω : ω.IsNondegenerate)
    {J : AlmostComplexStructure (TangentSpace I (u z))} {c : ℝ} (hc : 0 ≤ c)
    (hJc : ∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J v))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    0 ≤ ω.floerEnergyDensity Ks Kt u z :=
  hω.floerEnergyDensity_eq_symplecticFormAt h ▸ (mul_nonneg hc (sq_nonneg _)).trans (hJc _)

open Complex in
open scoped Real in
/-- **An annulus of bounded energy density has bounded image.** Let `u` be `C¹` and solve the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on an open set `U ⊆ ℝ × ℝ` containing the
annulus `t₁ ≤ |w - w₀| ≤ t₂`, read in the complex coordinate. Let `e : M → F` be differentiable
at the points of `u(U)`, with the structures uniformly tame with respect to `e` along `u`,
`c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most
`B` along `u`. If the Floer energy density is at most `A` on the annulus, then any two of its
points have images within `2 (√(A / c) + B) (π t₂ + (t₂ - t₁))` of each other through `e`. -/
theorem IsNondegenerate.dist_le_of_floerEnergyDensity_le_annulus (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (he : ∀ z ∈ U, MDifferentiableAt I 𝓘(ℝ, F) e (u z)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z (u z) v))
    (hBs : ∀ z ∈ U, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ∀ z ∈ U, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    {w₀ : ℂ} {t₁ t₂ A : ℝ}
    (hAU : ∀ w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}, equivRealProdCLM w ∈ U)
    (hρ : ∀ w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂},
      ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ A)
    {z z' : ℂ} (hz : z ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂})
    (hz' : z' ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}) :
    dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) ≤
      2 * (√(A / c) + B) * (π * t₂ + (t₂ - t₁)) := by
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hL'1 : ‖(L' : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      have h := norm_le_norm_equivRealProdCLM_symm (L' w)
      rw [L'.symm_apply_apply] at h
      rwa [one_mul, ContinuousLinearEquiv.coe_coe]
  have hud {w : ℂ} (hw : w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}) :=
    (hu.mdifferentiableOn one_ne_zero).mdifferentiableAt (hU.mem_nhds (hAU w hw))
  -- On the annulus `ρ ≤ A` bounds the derivative of `e ∘ u ∘ L'`.
  have hfd (w : ℂ) (hw₁ : t₁ ≤ ‖w - w₀‖) (hw₂ : ‖w - w₀‖ ≤ t₂) :
      ‖fderiv ℝ ((e ∘ u) ∘ L') w‖ ≤ 2 * (√(A / c) + B) := by
    have hwU := hAU w ⟨hw₁, hw₂⟩
    rw [L'.comp_right_fderiv]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hL'1)).trans ?_
    exact hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc (he _ hwU) (hud ⟨hw₁, hw₂⟩)
      (hJc _ hwU) (hBs _ hwU) (hBt _ hwU) (hfl _ hwU) (hρ w ⟨hw₁, hw₂⟩)
  rw [dist_eq_norm]
  exact norm_sub_le_of_norm_fderiv_le_annulus (u := (e ∘ u) ∘ L')
    (fun w hw₁ hw₂ ↦ (mdifferentiableAt_iff_differentiableAt.1
      ((he _ (hAU w ⟨hw₁, hw₂⟩)).comp _ (hud ⟨hw₁, hw₂⟩))).comp w L'.differentiableAt)
    hfd hz hz'

open Complex in
open scoped Real in
/-- **A circle of small scaled energy density has small image.** Let `u` be `C¹` and solve the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on an open set `U ⊆ ℝ × ℝ` containing the
circle `|w - w₀| = t`, `t > 0`, read in the complex coordinate. Let `e : M → F` be differentiable
at the points of `u(U)`, with the structures uniformly tame with respect to `e` along `u`,
`c ‖d e v‖² ≤ ω(v, J v)` with `c > 0`, and the pushforwards `d e (X_{K_s})`, `d e (X_{K_t})` at most
`B` along `u`. If `|w - w₀|² ρ(w) ≤ η` on the circle, for the Floer energy density `ρ`, then any two
points of the circle have images within `2π (√(η / c) + B t)` of each other through `e`. -/
theorem IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_circle (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (he : ∀ z ∈ U, MDifferentiableAt I 𝓘(ℝ, F) e (u z)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z (u z) v))
    (hBs : ∀ z ∈ U, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ∀ z ∈ U, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    {w₀ : ℂ} {t η : ℝ} (ht : 0 < t) (hcU : ∀ w : ℂ, ‖w - w₀‖ = t → equivRealProdCLM w ∈ U)
    (hη : ∀ w : ℂ, ‖w - w₀‖ = t →
      ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ η)
    {z z' : ℂ} (hz : ‖z - w₀‖ = t) (hz' : ‖z' - w₀‖ = t) :
    dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) ≤
      2 * π * (√(η / c) + B * t) := by
  -- On the circle `ρ ≤ η / t²`, and the circle is the annulus `t ≤ |w - w₀| ≤ t`.
  have hρη (w : ℂ) (hw : w ∈ {w : ℂ | t ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t}) :
      ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ η / t ^ 2 := by
    have hwt : ‖w - w₀‖ = t := le_antisymm hw.2 hw.1
    rw [le_div_iff₀ (by positivity), mul_comm, ← hwt]
    exact hη w hwt
  refine (hω.dist_le_of_floerEnergyDensity_le_annulus hU hu hfl he hc hJc hBs hBt
    (fun w hw ↦ hcU w (le_antisymm hw.2 hw.1)) hρη ⟨hz.ge, hz.le⟩ ⟨hz'.ge, hz'.le⟩).trans_eq ?_
  rw [show η / t ^ 2 / c = η / c / t ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg t),
    Real.sqrt_sq ht.le]
  field_simp
  ring

open Complex in
open scoped Real in
/-- **An annulus of small scaled energy density has small image.** Let `u` be `C¹` and solve the
Floer equation `(du - X_K)^{0,1} = 0` for structures `J(z, u)` on an open set
`U ⊆ ℝ × ℝ` containing the annulus `t₁ ≤ |w - w₀| ≤ t₂`, `t₁ > 0`, read in the complex coordinate.
Under the hypotheses on `e`, `c` and `B` of
`TauCeti.SmoothTwoForm.IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_circle`, if
`|w - w₀|² ρ(w) ≤ η` on the annulus, for the Floer energy density `ρ`, then any two of its points
have images within `2 (√(η / c) / t₁ + B) (π t₂ + (t₂ - t₁))` of each other through `e`. On an
annulus of bounded modulus `t₂ / t₁` this is a multiple of `√(η / c) + B t₁`. -/
theorem IsNondegenerate.dist_le_of_sq_mul_floerEnergyDensity_le_annulus (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (he : ∀ z ∈ U, MDifferentiableAt I 𝓘(ℝ, F) e (u z)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ v,
      c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J z (u z) v))
    (hBs : ∀ z ∈ U, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B)
    (hBt : ∀ z ∈ U, ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B)
    {w₀ : ℂ} {t₁ t₂ η : ℝ} (ht₁ : 0 < t₁)
    (hAU : ∀ w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}, equivRealProdCLM w ∈ U)
    (hη : ∀ w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂},
      ‖w - w₀‖ ^ 2 * ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ η)
    {z z' : ℂ} (hz : z ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂})
    (hz' : z' ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}) :
    dist (e (u (equivRealProdCLM z))) (e (u (equivRealProdCLM z'))) ≤
      2 * (√(η / c) / t₁ + B) * (π * t₂ + (t₂ - t₁)) := by
  -- On the annulus `ρ ≤ η / t₁²`, since `ρ ≥ 0` by uniform tameness.
  have hρη (w : ℂ) (hw : w ∈ {w : ℂ | t₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ t₂}) :
      ω.floerEnergyDensity Ks Kt u (equivRealProdCLM w) ≤ η / t₁ ^ 2 := by
    have hwU := hAU w hw
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₁.le hw.1 2)
      (hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le (hJc _ hwU) (hfl _ hwU))).trans (hη w hw)
  refine (hω.dist_le_of_floerEnergyDensity_le_annulus hU hu hfl he hc hJc hBs hBt hAU hρη hz
    hz').trans_eq ?_
  rw [show η / t₁ ^ 2 / c = η / c / t₁ ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg t₁),
    Real.sqrt_sq ht₁.le]

/-- **Floer solutions in a manifold converge where their energy density is bounded.** Let `uₙ`
solve the Floer equation `(du - X_{Kₙ})^{0,1} = 0` on an open set `Ω ⊆ ℝ × ℝ`, for perturbations
`Kₙ = K_{s,n} ds + K_{t,n} dt` and structures `Jₙ`, with values in a compact set `K ⊆ M`. Let
`e : M → F` be a map into a normed space, differentiable at the points of `K` and injective on
`K`, with the structures uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, Jₙ v)` with
`c > 0`, and the pushforwards `d e (X_{K_{s,n}})`, `d e (X_{K_{t,n}})` along the solutions at most
`B`. If the Floer
energy densities of the `uₙ` are uniformly bounded on every compact subset of `Ω`, then a
subsequence converges, locally uniformly on `Ω` after applying `e` and pointwise in `M`, to a map
`v` continuous on `Ω` with values in `K`. -/
theorem IsNondegenerate.exists_strictMono_tendstoLocallyUniformlyOn_comp (hω : ω.IsNondegenerate)
    {K : Set M} (hK : IsCompact K) (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : InjOn e K)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℕ → ℝ × ℝ → M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    (J : ∀ n z, AlmostComplexStructure (TangentSpace I (u n z))) {c B : ℝ} (hc : 0 < c)
    (hu : ∀ n, ∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u n) z) (huK : ∀ n, MapsTo (u n) Ω K)
    (hJc : ∀ n, ∀ z ∈ Ω, ∀ v,
      c * ‖mvfderiv I e (u n z) v‖ ^ 2 ≤ hω.symplecticFormAt (u n z) v (J n z v))
    (hBs : ∀ n, ∀ z ∈ Ω,
      ‖mvfderiv I e (u n z) (ω.hamiltonianVectorField (Ks n z) (u n z))‖ ≤ B)
    (hBt : ∀ n, ∀ z ∈ Ω,
      ‖mvfderiv I e (u n z) (ω.hamiltonianVectorField (Kt n z) (u n z))‖ ≤ B)
    (hfloer : ∀ n, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n z)
      (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) z).toLinearMap)
    (hρ : ∀ C, IsCompact C → C ⊆ Ω →
      ∃ A, ∀ n, ∀ z ∈ C, ω.floerEnergyDensity (Ks n) (Kt n) (u n) z ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × ℝ → M, ContinuousOn v Ω ∧ MapsTo v Ω K ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop Ω ∧
      ∀ z ∈ Ω, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hdiff (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ Ω) : DifferentiableAt ℝ (e ∘ u n) z :=
    mdifferentiableAt_iff_differentiableAt.1
      ((he _ (huK n hz)).comp z (hu n z hz))
  -- The energy density bounds the derivatives of the `e ∘ uₙ` on compact subsets of `Ω`.
  have hbd (C : Set (ℝ × ℝ)) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
      ∃ L, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (e ∘ u n) z‖ ≤ L := by
    obtain ⟨A, hA⟩ := hρ C hC hCΩ
    exact ⟨2 * (√(A / c) + B), fun n z hz ↦ hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc
      (he _ (huK n (hCΩ hz))) (hu n z (hCΩ hz)) (hJc n z (hCΩ hz)) (hBs n z (hCΩ hz))
      (hBt n z (hCΩ hz)) (hfloer n z (hCΩ hz)) (hA n z hz)⟩
  have hequi : EquicontinuousOn (fun n ↦ e ∘ u n) Ω :=
    equicontinuousOn_of_forall_isCompact_norm_fderiv_le hΩ
      (fun n z hz ↦ (hdiff n hz).differentiableWithinAt) hbd
  -- Arzelà–Ascoli for the maps `e ∘ uₙ`, with values in the compact set `e(K)`.
  have hec : ContinuousOn e K := fun x hx ↦ (he x hx).continuousAt.continuousWithinAt
  obtain ⟨φ, hφ, G, hGc, hconvG⟩ :=
    TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn hΩ hequi
      fun z hz ↦ ⟨e '' K, hK.image_of_continuousOn hec, fun n ↦ mem_image_of_mem e (huK n hz)⟩
  -- The limit is read back in `K` through `e`.
  obtain ⟨v, hv, hvK, hev, hpt⟩ := hK.exists_tendsto_of_tendsto_comp hec he_inj
    (fun z hz ↦ .of_forall fun n ↦ huK (φ n) hz) hGc fun z hz ↦ hconvG.tendsto_at hz
  exact ⟨φ, hφ, v, hv, hvK, hconvG.congr_right hev.symm, hpt⟩

/-- **Floer solutions in a manifold with bounded energy density on exhausting discs converge.**
Let `uₙ` solve the Floer equation `(du - X_{Kₙ})^{0,1} = 0` on the closed discs
`closedBall 0 (Rₙ)` of `ℝ × ℝ`, where `Rₙ → ∞`, with values there in a compact set `K ⊆ M`
and Floer energy density at most `A`. Let `e : M → F` be a map into a normed space,
differentiable at the points of `K` and injective on `K`, with the structures uniformly tame with
respect to `e`,
`c ‖d e v‖² ≤ ω(v, Jₙ v)` with `c > 0`, and the pushforwards `d e (X_{K_{s,n}})`,
`d e (X_{K_{t,n}})` along the solutions at most `B` on these discs. Then a subsequence converges,
locally uniformly on `ℝ × ℝ` after applying `e` and pointwise in `M`, to a continuous map
`v : ℝ × ℝ → M` with values in `K`. -/
theorem IsNondegenerate.exists_strictMono_tendstoLocallyUniformly_comp (hω : ω.IsNondegenerate)
    {K : Set M} (hK : IsCompact K) (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : InjOn e K)
    {u : ℕ → ℝ × ℝ → M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    (J : ∀ n z, AlmostComplexStructure (TangentSpace I (u n z))) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {c A B : ℝ} (hc : 0 < c)
    (hu : ∀ n, ∀ z ∈ Metric.closedBall 0 (R n), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u n) z)
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall 0 (R n)) K)
    (hJc : ∀ n, ∀ z ∈ Metric.closedBall 0 (R n), ∀ v,
      c * ‖mvfderiv I e (u n z) v‖ ^ 2 ≤ hω.symplecticFormAt (u n z) v (J n z v))
    (hBs : ∀ n, ∀ z ∈ Metric.closedBall 0 (R n),
      ‖mvfderiv I e (u n z) (ω.hamiltonianVectorField (Ks n z) (u n z))‖ ≤ B)
    (hBt : ∀ n, ∀ z ∈ Metric.closedBall 0 (R n),
      ‖mvfderiv I e (u n z) (ω.hamiltonianVectorField (Kt n z) (u n z))‖ ≤ B)
    (hfloer : ∀ n, ∀ z ∈ Metric.closedBall 0 (R n),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n z)
        (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) z).toLinearMap)
    (hρ : ∀ n, ∀ z ∈ Metric.closedBall 0 (R n),
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) z ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ × ℝ → M, Continuous v ∧ (∀ z, v z ∈ K) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      ∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- The energy density bounds the derivatives of the `e ∘ uₙ` on the discs, which are convex, so
  -- these maps are uniformly Lipschitz there.
  have hL (n : ℕ) : LipschitzOnWith (2 * (√(A / c) + B)).toNNReal (e ∘ u n)
      (Metric.closedBall 0 (R n)) :=
    hω.lipschitzOnWith_comp_of_floerEnergyDensity_le (convex_closedBall 0 (R n)) (J n) hc
      (fun z hz ↦ he _ (huK n hz)) (hu n) (hJc n) (hBs n) (hBt n) (hfloer n) (hρ n)
  -- Arzelà–Ascoli along the exhausting discs, for maps with values in the compact set `e(K)`.
  have hec : ContinuousOn e K := fun x hx ↦ (he x hx).continuousAt.continuousWithinAt
  have hKe : IsCompact (e '' K) := hK.image_of_continuousOn hec
  obtain ⟨φ, hφ, g, hg⟩ :=
    TauCeti.exists_subseq_tendstoLocallyUniformly_of_lipschitzOnWith_closedBall hKe hR hL
      fun n z hz ↦ mem_image_of_mem e (huK n hz)
  -- Every point eventually lies in the discs, so the values there eventually lie in `K`, and the
  -- limit is read back in `K` through `e`.
  have hin (z : ℝ × ℝ) : ∀ᶠ n in atTop, z ∈ Metric.closedBall 0 (R (φ n)) :=
    ((hR.comp hφ.tendsto_atTop).eventually_ge_atTop ‖z‖).mono fun n hn ↦
      mem_closedBall_zero_iff.2 hn
  obtain ⟨v, hv, hvK, hev, hpt⟩ := hK.exists_tendsto_of_tendsto_comp (Ω := univ)
    (x := fun n ↦ u (φ n)) hec he_inj (fun z _ ↦ (hin z).mono fun n hn ↦ huK (φ n) hn)
    g.continuous.continuousOn fun z _ ↦ hg.tendsto_at z
  refine ⟨φ, hφ, v, continuousOn_univ.1 hv, fun z ↦ hvK (mem_univ z), ?_,
    fun z ↦ hpt z (mem_univ z)⟩
  convert hg using 1
  exact funext fun z ↦ hev (mem_univ z)

/-! ### Two-forms along Floer solutions -/

section TwoForm

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : RoughForm I M G 2} {R : F → M}
  {V : Set F}

/-- **The energy density bounds every two-form along a Floer solution.** Let `ω` be a nondegenerate
two-form on a compact manifold `M` which is a retract of an open subset `V` of a normed space `F`,
through `e : M → V` and `R : V → M` of class `C¹` with `R ∘ e = id`, and let `φ` be a continuous
two-form on `M`. For `c > 0` there is a constant `A ≥ 0` such that, for every `B`,
`‖φ(∂_s u, ∂_t u)‖ ≤ A (ρ + B²)` at every point `z` where `u` solves the Floer equation
`(du - X_K)^{0,1} = 0` for a structure `J` with `c ‖d e v‖² ≤ ω(v, J v)` and data `K` whose
Hamiltonian vector fields have pushforwards by `e` at most `B`; here `ρ` is the energy density of
`u` at `z`. Where the perturbation vanishes, `B = 0` gives the bound `A ρ`. -/
theorem IsNondegenerate.exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity_add_sq
    [CompactSpace M] (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (hV : IsOpen V) (heV : ∀ x, e x ∈ V)
    (hR : ContMDiffOn 𝓘(ℝ, F) I 1 R V) (hRe : ∀ x, R (e x) = x) {c : ℝ} (hc : 0 < c) :
    ∃ A, 0 ≤ A ∧ ∀ ⦃B : ℝ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃Ks Kt : ℝ × ℝ → M → ℝ⦄
      ⦃J : AlmostComplexStructure (TangentSpace I (u z))⦄, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      (∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J v)) →
      ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B →
      ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap →
      ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤
        A * (ω.floerEnergyDensity Ks Kt u z + B ^ 2) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨A, hA₀, hA⟩ := hφ.exists_forall_norm_apply_mfderiv_le_sq he hV heV hR hRe
  refine ⟨A * (8 * max c⁻¹ 1), by positivity, fun B u z Ks Kt J hu hJ hBs hBt hfl ↦ ?_⟩
  have hρ := hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le hJ hfl
  have hd := hω.norm_fderiv_comp_le hc (he.mdifferentiableAt one_ne_zero) hu hJ hBs hBt hfl
  set ρ := ω.floerEnergyDensity Ks Kt u z
  refine (hA u z hu).trans ?_
  rw [mul_assoc]
  gcongr
  calc ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤ (2 * (√(ρ / c) + B)) ^ 2 := by gcongr
    _ ≤ 8 * (√(ρ / c) ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (√(ρ / c) - B)]
    _ = 8 * (c⁻¹ * ρ + B ^ 2) := by rw [Real.sq_sqrt (by positivity)]; ring
    _ ≤ 8 * max c⁻¹ 1 * (ρ + B ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left c⁻¹ 1) hρ,
        mul_le_mul_of_nonneg_right (le_max_right c⁻¹ 1) (sq_nonneg B)]

/-- **The energy density bounds every two-form along a Floer solution, for bounded data.** Under the
hypotheses of `IsNondegenerate.exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity_add_sq`,
for `c > 0` and `B` there is a constant `A ≥ 0` such that `‖φ(∂_s u, ∂_t u)‖ ≤ A (ρ + 1)` at every
point `z` where `u` solves the Floer equation `(du - X_K)^{0,1} = 0` for a structure `J` with
`c ‖d e v‖² ≤ ω(v, J v)` and data `K` whose Hamiltonian vector fields have pushforwards by `e` at
most `B`; here `ρ` is the energy density of `u` at `z`. -/
theorem IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity [CompactSpace M]
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (hV : IsOpen V) (heV : ∀ x, e x ∈ V) (hR : ContMDiffOn 𝓘(ℝ, F) I 1 R V)
    (hRe : ∀ x, R (e x) = x) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃Ks Kt : ℝ × ℝ → M → ℝ⦄
      ⦃J : AlmostComplexStructure (TangentSpace I (u z))⦄, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      (∀ v, c * ‖mvfderiv I e (u z) v‖ ^ 2 ≤ hω.symplecticFormAt (u z) v (J v)) →
      ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Ks z) (u z))‖ ≤ B →
      ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (Kt z) (u z))‖ ≤ B →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap →
      ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤
        A * (ω.floerEnergyDensity Ks Kt u z + 1) := by
  obtain ⟨A, hA₀, hA⟩ :=
    hω.exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity_add_sq hφ he hV heV hR hRe hc
  refine ⟨A * max (B ^ 2) 1, by positivity, fun u z Ks Kt J hu hJ hBs hBt hfl ↦
    (hA hu hJ hBs hBt hfl).trans ?_⟩
  have hρ := hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le hJ hfl
  rw [mul_assoc]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right (le_max_right (B ^ 2) 1) hρ, le_max_left (B ^ 2) 1]

end TwoForm

end TauCeti.SmoothTwoForm
