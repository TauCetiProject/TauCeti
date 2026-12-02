/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed

/-!
# Compactness of continuation cylinders in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold. Continuation maps between the Floer complexes of two period-one Hamiltonians
`H₀` and `H₁` count *continuation cylinders*: maps `u : ℝ × ℝ → M` of period one in `t`, that is,
maps on the cylinder `ℝ × S¹`, solving the Floer equation
`∂ₛu + J_{(s, t)}(u) (∂ₜu - X_{H_{(s, t)}}(u)) = 0` for the continuation homotopy
`H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` (`TauCeti.Floer.continuationHomotopy`), which is `H₀`
for `s ≤ 0` and `H₁` for `s ≥ 1`, and for almost complex structures `J_{(s, t)}` which are likewise
independent of `s` for `s ≤ 0` and for `s ≥ 1`. Continuation cylinders are also the levels that
break off along the ends of the families of pairs of pants comparing the pair-of-pants products of
two choices of Floer data.

This file proves Gromov–Floer compactness off finitely many bubbling points for continuation
cylinders on the whole cylinder, with one threshold `δ`: a sequence of continuation cylinders of
bounded energy has a subsequence converging off the translates `Z + (0, n)` of a finite set `Z` in
the strip `ℝ × [0, 1)` with `#Z * δ` at most the energy bound (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy`).
It is the case `a = 0`, `b = 1` of the theorem for Floer data of period one in `t` and independent
of `s` for `s ≤ a` and `s ≥ b`, in the same namespace,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`, whose
hypotheses on the Hamiltonian part hold for the continuation homotopy of `C³` Hamiltonians: it is
`C³` (`TauCeti.Floer.contMDiff_uncurry_linearHomotopy`), of period one in `t`, and equal to `H₀`
for `s ≤ 0` and to `H₁` for `s ≥ 1` (`TauCeti.Floer.continuationHomotopy_of_nonpos`,
`TauCeti.Floer.continuationHomotopy_of_one_le`). As in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed`, sizes in `M` are measured
through an injective `C¹` map `e : M → F` into a normed space, such as the Whitney embedding; the
solutions converge locally uniformly after applying `e`, and pointwise in `M`. For a symplectic
vector space target, compactness of continuation cylinders on compact windows of height at most
one is in `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness`.

Energy may escape along the cylinder as `s → ±∞`, which is how broken configurations of a
continuation cylinder and Floer cylinders arise; that and the regularity of the limit are not
treated here. The bubbles at the points of `Z` are in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Bubble`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on the compactness of Floer cylinders and continuation
  cylinders.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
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

/-- **Continuation cylinders in a closed manifold converge off finitely many bubbling points.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H₀` and `H₁` be `C³`
Hamiltonians of period one in time, and let `J(z, x)` be almost complex structures on the tangent
spaces of `M`, tamed by `ω`, `C²` in the charts of `M`, of period one in `t`, and independent of `s`
for `s ≤ 0` and for `s ≥ 1`. Let `e : M → F` be an injective `C¹` map into a normed space, such as
the Whitney embedding. There is a threshold `δ > 0` with the following property. Let
`uₖ : ℝ × ℝ → M` be `C³` continuation cylinders from `H₀` to `H₁`, that is, solutions of the Floer
equation `∂ₛu + J_z(u) (∂ₜu - X_{H_z}(u)) = 0` for the continuation homotopy `H_z`, of period one
in `t`, with integrable Floer energy density over the strip `ℝ × [0, 1)` and Floer energy over it
at most `E₀`. Then there are a subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`,
and a map `v` of period one in `t`, continuous off the translates `Z + (0, n)` of `Z`, such that
along `φ` every disc about a point of `Z` eventually carries Floer energy at least `δ`, the energy
densities are uniformly bounded on every compact set disjoint from the translates of `Z`, and the
solutions converge to `v` off the translates of `Z`, locally uniformly after applying `e` and
pointwise in `M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_continuationHomotopy
    (hω : ω.IsNondegenerate) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
        ∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (continuationHomotopy H₀ H₁)) := by
    rw [continuationHomotopy_eq_linearHomotopy]
    exact contMDiff_uncurry_linearHomotopy smoothTransition.contDiff hH₀ hH₁
  exact hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends
    contMDiff_const hK hJ hJt (fun _ _ ↦ rfl)
    (fun s t ↦ funext fun x ↦ by simp [continuationHomotopy_def, hH₀per t, hH₁per t]) hJper
    (a := 0) (b := 1) (fun _ _ _ ↦ rfl)
    (fun s t hs ↦ funext fun x ↦ by
      rw [continuationHomotopy_of_nonpos (z := (s, t)) hs,
        continuationHomotopy_of_nonpos (z := (0, t)) le_rfl])
    hJ₀ (fun _ _ _ ↦ rfl)
    (fun s t hs ↦ funext fun x ↦ by
      rw [continuationHomotopy_of_one_le (z := (s, t)) hs,
        continuationHomotopy_of_one_le (z := (1, t)) le_rfl])
    hJ₁ he he_inj

end TauCeti.SmoothTwoForm.IsNondegenerate
