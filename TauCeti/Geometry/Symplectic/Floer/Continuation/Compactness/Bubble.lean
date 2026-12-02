/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Closed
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
continuation cylinders of bounded energy gives a subsequence converging off the translates
`Z + (0, n)` of a finite set `Z` of bubbling points in the strip `ℝ × [0, 1)`, at each of which
energy at least a fixed `δ > 0` concentrates (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy`, in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Closed`).

This file proves that every bubbling point carries a bubble (in the same namespace,
`exists_pos_forall_exists_rescale_subseq_off_finset_continuationHomotopy`): along a further
subsequence, the solutions rescaled at points converging to `z ∈ Z`, by factors tending to zero,
converge to a smooth plane in `M`, holomorphic for the structure `J_z` frozen at the bubbling
point, whose area is at least a quantum `κ z > 0` fixed before the sequence and at most the energy
concentrating at `z`. Unlike for Floer cylinders, the frozen structure depends on both coordinates
of `z`, since in the region `0 < s < 1` the structures `J_{(s, t)}` vary with `s`. The bubble comes
from the bubble at an energy concentration point for Floer data on the whole plane (in the same
namespace, `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂`, in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Bubble`), whose hypotheses hold for the
continuation homotopy of `C³` Hamiltonians since it is `C³`
(`TauCeti.Floer.contMDiff_uncurry_linearHomotopy`).

The area of a bubble is bounded here by the energies concentrating at its bubbling point, not by
the mass lost there, which needs the energy of the limit cylinder. The bubbles are planes;
extending them to spheres of `M`, iterating to sphere trees and the breaking of continuation
cylinders along the ends are not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the compactness of Floer cylinders and continuation
  cylinders.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of
  inhomogeneous equations for the frozen structure).
-/

public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {e : M → F}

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
of bubbling points in the strip and the limit `v` of the compactness theorem for continuation
cylinders (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy`) can be
chosen so that, besides its conclusions, every bubbling point `z ∈ Z` carries a bubble: there are
a further subsequence `ψ`, centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and a smooth plane
`w : ℝ × ℝ → M`, holomorphic for the frozen structure `J_z`, such that the rescaled maps
`y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` is at least `κ z` and, for every `r > 0`, at most the lower limit of the
energies of the `u_{φ (ψ n)}` over the disc of radius `r` about `z`. -/
theorem exists_pos_forall_exists_rescale_subseq_off_finset_continuationHomotopy
    (hω : ω.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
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
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ n)) y ≤ A) ∧
        ContinuousOn v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∀ r > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
            liminf (fun n ↦ ∫⁻ y in ball z r, ENNReal.ofReal (ω.floerEnergyDensity
              (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u (φ (ψ n))) y)) atTop := by
  have hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (continuationHomotopy H₀ H₁)) := by
    rw [continuationHomotopy_eq_linearHomotopy]
    exact contMDiff_uncurry_linearHomotopy smoothTransition.contDiff hH₀ hH₁
  obtain ⟨δ, hδ, hcomp⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy
      hH₀ hH₁ hH₀per hH₁per hJ hJt hJper hJ₀ hJ₁ he he_inj
  obtain ⟨κ, hκ, hbub⟩ := hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂
    (Ks := fun _ _ ↦ 0) contMDiff_const (hK.of_le (by norm_num)) (fun α ↦ (hJ α).of_le one_le_two)
    hJt hJs he he_inj
  refine ⟨δ, hδ, κ, hκ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    hcomp (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  -- Energy at least `δ` concentrates at every bubbling point along `φ`.
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt,
    fun z hz ↦ hbub hδ (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n)) (hconc z hz)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
