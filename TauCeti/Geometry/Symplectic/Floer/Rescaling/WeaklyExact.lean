/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration

/-!
# No energy concentration on an open domain in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Let `uₙ` be smooth solutions of the Floer equation
`(du - X_K)^{0,1} = 0` on an open set `U` of the domain, with Floer energy at most `E₀` over `U`,
for structures `J(z, x)` whose frozen structures `J(z, ·)` are smooth almost complex structures.

If energy `δ > 0` concentrated at a point `z₀ ∈ U`, every disc about `z₀` eventually carrying
energy at least `δ`, then rescaling at `z₀` would produce a bubble: a plane holomorphic for the
frozen structure `J(z₀, ·)`, whose area is at least a positive quantum and at most the lower limit
of the energies of a disc about `z₀`, hence at most `E₀` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_forall_closedBall_subset_forall_exists_rescale_of_concentration`). In a weakly exact
manifold a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact`).
So energy concentrates nowhere in `U` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact`).

This is the form in which compactness theorems whose bubbling points are characterized by energy
concentration, such as those for solutions on exhausting domains, lose their bubbling points in a
weakly exact manifold. The same statement for Floer cylinders, with their energy over a period
strip, is `not_forall_eventually_le_setIntegral_ball_of_isWeaklyExact`, in the same namespace.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}
  {U : Set (ℝ × ℝ)}

/-- **No energy concentration on an open domain in a closed weakly exact manifold.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, and let `U` be an open subset
of the domain. Let the structures `J(z, x)` and the Hamiltonian vector fields of `K_s` and `K_t`,
read in the chart at every point of `M`, be `C¹` on `U × (extChartAt I x).target`, with each frozen
structure `J(z, ·)`, `z ∈ U`, a smooth almost complex structure tamed by `ω`. Let `e : M → F` be an
injective `C¹` map, such as the Whitney embedding, for which the structures are uniformly tame and
the pushforwards of the Hamiltonian vector fields bounded over every compact subset of `U`. Let
`uₙ` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` on `U`, with Floer energy
`∫⁻_U ρ(uₙ)` at most `E₀`. Then energy `δ > 0` does not
concentrate at any point `z₀ ∈ U`: it is not the case that every disc about `z₀` eventually
carries energy at least `δ` in `U`. -/
theorem not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val) (hU : IsOpen U)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {E₀ : ℝ≥0}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hE : ∀ n, ∫⁻ y in U, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) y) ≤ E₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r ∩ U, ω.floerEnergyDensity Ks Kt (u n) y := by
  intro hconc
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨r, κ, hbub⟩ := hω.exists_forall_closedBall_subset_forall_exists_rescale_of_concentration
    hU hJ hXs hXt hJt hJ₀ hJc hB he he_inj
  obtain ⟨hr, hrU, hκ, hbub⟩ := hbub z₀ hz₀
  have hballU : ball z₀ (r z₀) ⊆ U := ball_subset_closedBall.trans hrU
  -- The energy concentrating at `z₀` in `U` concentrates there in the disc of radius `r z₀`.
  have hconc' (ρ : ℝ) (hρ : 0 < ρ) : ∀ᶠ n in atTop,
      δ ≤ ∫ y in ball z₀ ρ ∩ ball z₀ (r z₀), ω.floerEnergyDensity Ks Kt (u n) y := by
    have hball : ball z₀ (min ρ (r z₀)) ∩ U = ball z₀ ρ ∩ ball z₀ (r z₀) :=
      (inter_eq_left.2 ((ball_subset_ball (min_le_right ρ (r z₀))).trans hballU)).trans
        (ext fun _ ↦ mem_ball.trans lt_min_iff)
    simpa only [hball] using hconc _ (lt_min hρ hr)
  -- So `z₀` carries a bubble, of area at least the quantum `κ z₀`.
  obtain ⟨φ, -, -, w, -, -, -, -, -, hw, hhol, hκw, hle⟩ :=
    hbub hδ (fun n ↦ (hu n).mono hballU) (fun n y hy ↦ hfl n y (hballU hy)) hconc'
  -- Its area is at most the energy of the disc of radius `r z₀`, hence finite.
  have hfin := ((hle _ hr).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
    (lintegral_mono_set hballU).trans (hE (φ n))))).trans_lt ENNReal.coe_lt_top
  -- In a weakly exact manifold the bubble has area zero, below the quantum.
  exact hκ.not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hW (hJt z₀ hz₀)
    (hJ₀ z₀ hz₀) (hw.of_le (by simp)) hhol hfin.ne hκw)

end TauCeti.SmoothTwoForm.IsNondegenerate
