/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Bubble

/-!
# Bubbles at the bubbling points of continuation cylinders in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold.
Continuation maps between the Floer complexes of two period-one Hamiltonians `H₀` and `H₁` count
continuation cylinders: maps `u : ℝ × ℝ → M` of period one in `t` solving the Floer equation
`∂ₛu + J_{(s, t)}(u) (∂ₜu - X_{H_{(s, t)}}(u)) = 0` for the continuation homotopy
`H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` (`TauCeti.Floer.continuationHomotopy`) and almost
complex structures `J_{(s, t)}` independent of `s` for `s ≤ 0` and for `s ≥ 1`. Continuation
cylinders are also the levels that break off along the ends of the families of pairs of pants
comparing the pair-of-pants products of two choices of Floer data. Gromov–Floer compactness for
continuation cylinders of bounded energy gives a subsequence converging in `C¹` off the translates
`Z + (0, n)` of a finite set `Z` of bubbling points in the strip `ℝ × [0, 1)` to a continuation
cylinder `v` of finite energy, at each of which energy at least a fixed `δ > 0` concentrates and a
mass `m z ≥ δ` is lost, with `∫ ρ(v) + ∑ m z ≤ E₀` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_continuationHomotopy`,
in `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`).

This file proves that every bubbling point carries a bubble (in the same namespace,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_continuationHomotopy`):
along a further subsequence, the solutions rescaled at points converging to `z ∈ Z`, by factors
tending to zero, converge to a smooth plane in `M`, holomorphic for the structure `J_z` frozen at
the bubbling point, whose area is at least a quantum `κ z > 0` fixed before the sequence and at
most the mass `m z` lost at `z`. Unlike for Floer cylinders, the frozen structure depends on both
coordinates of `z`, since in the region `0 < s < 1` the structures `J_{(s, t)}` vary with `s`.
Summed over `Z`, the areas of the bubbles and the energy of the limit together are at most `E₀`,
which is the energy budget for iterating the bubbling to sphere trees. The theorem is the case
`a = 0`, `b = 1` of compactness with bubbles for Floer data of period one in `t` and independent
of `s` for `s ≤ a` and for `s ≥ b` (in the same namespace,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_translates_of_ends`, in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Bubble`): the continuation homotopy of
`C³` Hamiltonians is `C³` (`TauCeti.Floer.contMDiff_uncurry_continuationHomotopy`), of period one
in `t`, and equal to `H₀` for `s ≤ 0` and to `H₁` for `s ≥ 1`.

When `ω` is closed and `M` Hausdorff, every bubbling point carries a pseudoholomorphic sphere (in
the same namespace,
`exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_continuationHomotopy`): each
bubble extends to a smooth map `b` of the Riemann sphere, pseudoholomorphic for the frozen
structure `J_z`, and the symplectic area of its class `b_*[S²] ∈ π₂(M)` is the area of the bubble,
so it lies between `κ z` and `m z`. This is the same case `a = 0`, `b = 1` of compactness with
sphere bubbles for such data (in the same namespace,
`exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_translates_of_ends`).

Iterating to sphere trees and the breaking of continuation cylinders along the ends are not treated
here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the compactness of Floer cylinders and continuation
  cylinders.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of
  inhomogeneous equations for the frozen structure).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {H₀ H₁ : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Gromov–Floer compactness for continuation cylinders in a closed manifold, with a bubble at
every bubbling point.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
let `H₀` and `H₁` be `C³` Hamiltonians of period one in time, and let `J(z, x)` be almost complex
structures on the tangent spaces of `M`, tamed by `ω`, `C²` in the charts of `M`, of period one in
`t`, independent of `s` for `s ≤ 0` and for `s ≥ 1`, with every frozen structure `J_z` a smooth
almost complex structure. Let `e : M → F` be an injective `C¹` map into a normed space, such as
the Whitney embedding. There are a threshold `δ > 0` and quanta `κ z > 0` with the following
property. Let `uₖ : ℝ × ℝ → M` be smooth continuation cylinders from `H₀` to `H₁`, that is,
solutions of the Floer equation `∂ₛu + J_z(u) (∂ₜu - X_{H_z}(u)) = 0` for the continuation
homotopy `H_z`, of period one in `t`, with integrable Floer energy density over the strip
`ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then the subsequence `φ`, the finite set `Z`
of bubbling points in the strip, the limit `v` and the masses `m` of the compactness theorem with
masses for continuation cylinders (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_continuationHomotopy`)
can be chosen so that, besides its conclusions, every bubbling point `z ∈ Z` carries a bubble:
there are a further subsequence `ψ`, centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth
plane `w : ℝ × ℝ → M`, holomorphic for the frozen structure `J_z`, such that the rescaled maps
`y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` lies between `κ z` and the mass `m z` lost at `z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (hJs : ∀ z, ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) :=
  hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_translates_of_ends
    contMDiff_const (contMDiff_uncurry_continuationHomotopy hH₀ hH₁) hJ hJt hJs (fun _ _ ↦ rfl)
    (continuationHomotopy_add_one hH₀per hH₁per) hJper (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀
    (fun _ _ _ ↦ rfl) (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj

/-- **Gromov–Floer compactness for continuation cylinders in a closed manifold, with a
pseudoholomorphic sphere at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_continuationHomotopy`, with
`ω` moreover closed and `M` Hausdorff, its conclusions hold with spheres in place of planes: every
bubbling point `z ∈ Z` carries a smooth map `b` of the Riemann sphere, pseudoholomorphic for the
frozen structure `J_z`, to which the rescaled maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge locally
uniformly through `e` on the plane, read in the real coordinates `y = (Re ζ, Im ζ)`, and the
symplectic area `ω(B)` of its class `B = b_*[S²] ∈ π₂(M, b ∞)` lies between the quantum `κ z` and
the mass `m z` lost at `z`. In particular `B` has positive area. -/
theorem exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_continuationHomotopy
    [T2Space M] (hω : ω.IsNondegenerate) (hωc : ω.IsClosed)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (hJs : ∀ z, ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y ≤ A) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J' : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J' x v) ∧
          ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (b : OnePoint ℂ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y)))
            (fun y ↦ e (b (Complex.equivRealProdCLM.symm y : ℂ))) atTop ∧
          ∃ hb : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) b,
          IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J' b ∧
          sphereIntegral ω.val (b OnePoint.infty)
            (HomotopyGroup.map ⟨b, hb.continuous⟩ rfl ⟦riemannSphereSquare⟧) ∈ Icc (κ z) (m z) :=
  hω.exists_pos_forall_exists_sphereIntegral_mem_Icc_subseq_off_finset_translates_of_ends hωc
    contMDiff_const (contMDiff_uncurry_continuationHomotopy hH₀ hH₁) hJ hJt hJs (fun _ _ ↦ rfl)
    (continuationHomotopy_add_one hH₀per hH₁per) hJper (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
    (fun _ t hs ↦ continuationHomotopy_eq_of_nonpos hs t) hJ₀
    (fun _ _ _ ↦ rfl) (fun _ t hs ↦ continuationHomotopy_eq_of_one_le hs t) hJ₁ he he_inj

end TauCeti.SmoothTwoForm.IsNondegenerate
