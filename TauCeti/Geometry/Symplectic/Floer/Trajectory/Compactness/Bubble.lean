/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Bubbles at the bubbling points of Floer cylinders in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
let `H` be a Hamiltonian and let `J_t(x)` be almost complex structures on the tangent spaces of
`M` tamed by `ω`. A Floer cylinder is a map `u : ℝ × ℝ → M` of period one in `t` solving
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, the Floer equation for the cylindrical perturbation
`K = H_t dt`. Floer cylinders are counted by the Floer differential, and they are the levels that
break off along the ends of pairs of pants and of PSS planes. Gromov–Floer compactness for Floer
cylinders of bounded energy gives a subsequence converging off the translates `Z + (0, n)` of a
finite set `Z` of bubbling points in the strip `ℝ × [0, 1)`, at each of which energy at least a
fixed `δ > 0` concentrates (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical`, in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Closed`). This file proves that every
bubbling point carries a bubble: a smooth plane in `M`, holomorphic for the structure `J_t`
frozen at the time `t` of the bubbling point, whose area is at least a quantum fixed before the
sequence.

* **A bubble at every energy concentration point** (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂`).
  Let `K = K_s ds + K_t dt` and `J(z, ·)` be Floer data on the whole plane `ℝ × ℝ`, such as the
  continuation homotopy between two Hamiltonians and structures interpolating between two families.
  Where energy at least `δ > 0` concentrates at a point `z₀` along smooth solutions of the Floer
  equation for `K` and `J`, a subsequence rescaled at points `cₙ → z₀` by factors `εₙ → 0`
  converges, after applying an injective `C¹` map `e : M → F` such as the Whitney embedding,
  locally uniformly to a smooth plane `w`, holomorphic for the frozen structure `J(z₀, ·)`, of area
  at least `κ z₀ > 0` and, for every `r > 0`, at most the lower limit of the energies of the
  solutions over the disc of radius `r` about `z₀`. Neither periodicity in `t` nor a bound on the
  energy is used. For the data `H_t dt` and `J_t` of Floer cylinders this is
  `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_cylindrical`, in the same
  namespace, with the bubble holomorphic for `J_{t₀}`.
* **Compactness with bubbles** (in the same namespace,
  `exists_pos_forall_exists_rescale_subseq_off_finset_translates_cylindrical`). In the
  compactness theorem for Floer cylinders, every bubbling point `z ∈ Z` carries such a bubble
  along a further subsequence. The same for continuation cylinders is in
  `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Bubble`.

The plane `ℝ × ℝ` is not compact, so the bubble at `z₀` comes from the quanta and bubbles on
closed discs of an open domain
(`exists_forall_closedBall_subset_forall_exists_rescale_of_concentration`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), applied to the whole domain `ℝ × ℝ`: on every compact
set of the domain the structures `J(z, ·)` are uniformly tame with respect to `e` (in the same
namespace, `exists_pos_forall_mul_norm_mvfderiv_sq_le`) and the pushforwards through `e` of the
Hamiltonian vector fields `X_{K_s}` and `X_{K_t}` are bounded (in the same namespace,
`exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact`). The quantum `κ z₀` comes
from energy quantization for the frozen structure `J(z₀, ·)` on the compact manifold `M`, so it is
chosen before the sequence. The Hausdorff property of `M`, which the rescaling theorem uses,
follows from the injectivity of `e`.

The area of a bubble is bounded here by the energies concentrating at its bubbling point, not by
the mass lost there, which needs the energy of the limit cylinder. The bubbles are planes;
extending them to spheres of `M`, iterating to sphere trees and the breaking of Floer cylinders
along the ends are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of
  inhomogeneous equations for the frozen structure).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **A bubble at every energy concentration point of Floer solutions on the plane in a closed
manifold.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `K = K_s ds + K_t dt`
be a perturbation datum on the plane `ℝ × ℝ` with `C²` components, and let `J(z, x)` be structures
on the tangent spaces of `M`, tamed by `ω` and `C¹` read in the chart at every point of `M`, with
every frozen structure `J(z, ·)` a smooth almost complex structure. Let `e : M → F` be an injective
`C¹` map into a normed space, such as the Whitney embedding. There are quanta `κ z > 0` with the
following property. Let `uₙ : ℝ × ℝ → M` be smooth solutions of the Floer equation
`(du - X_K)^{0,1} = 0` for `J(z, u)`, and suppose that energy at least `δ > 0` concentrates at a
point `z₀`: every disc about `z₀` eventually carries energy at least `δ`. Then there are a
subsequence `φ`, centres `cₙ → z₀`, scales `εₙ > 0` with `εₙ → 0`, and a smooth plane
`w : ℝ × ℝ → M`, holomorphic for the frozen structure `J(z₀, ·)`, such that the rescaled maps
`y ↦ u_{φ n}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` is at least `κ z₀` and, for every `r > 0`, at most the lower limit of the
energies of the `u_{φ n}` over the disc of radius `r` about `z₀`. -/
theorem exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂
    (hω : ω.IsNondegenerate) {Ks Kt : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, 0 < δ →
      (∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n)) →
      (∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
        (ω.perturbedMFDeriv Ks Kt (u n) z).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r, ω.floerEnergyDensity Ks Kt (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r,
            ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) y)) atTop := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry K))
      (α : M) :
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α K) (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1) (fun _ _ _ ↦ hK.contMDiffAt) α
  -- On every compact set `D` of the domain the structures are uniformly tame and the pushforwards
  -- of the Hamiltonian vector fields are bounded.
  obtain ⟨r, κ, hrκ⟩ := hω.exists_forall_closedBall_subset_forall_exists_rescale_of_concentration
    (U := univ) isOpen_univ hJ (hX hKs) (hX hKt) (fun z _ ↦ hJt z) (fun z _ ↦ hJ₀ z)
    (fun D hD _ ↦ (hω.exists_pos_forall_mul_norm_mvfderiv_sq_le hD isCompact_univ
      (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
      (fun z _ x _ ↦ hJt z x) he).imp
      fun _ ⟨hc, hJc⟩ ↦ ⟨hc, fun z hz x ↦ hJc z hz x (mem_univ x)⟩)
    (fun D hD _ ↦
      have ⟨Bs, hBs⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD
        he fun _ _ _ ↦ hKs.contMDiffAt.of_le one_le_two
      have ⟨Bt, hBt⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD
        he fun _ _ _ ↦ hKt.contMDiffAt.of_le one_le_two
      ⟨max Bs Bt, fun z hz x ↦
        ⟨(hBs z hz x).trans (le_max_left _ _), (hBt z hz x).trans (le_max_right _ _)⟩⟩)
    he he_inj
  refine ⟨κ, fun z ↦ (hrκ z (mem_univ z)).2.2.1, fun z₀ u δ hδ hu hfl hconc ↦ ?_⟩
  obtain ⟨hr, -, -, hbub⟩ := hrκ z₀ (mem_univ z₀)
  -- Energy concentrating at `z₀` concentrates on the discs about `z₀` inside the disc of radius
  -- `r z₀`.
  refine hbub hδ (fun n ↦ (hu n).contMDiffOn) (fun n y _ ↦ hfl n y) fun ρ hρ ↦ ?_
  have hball : ball z₀ ρ ∩ ball z₀ (r z₀) = ball z₀ (min ρ (r z₀)) := by
    ext y
    simp only [mem_inter_iff, mem_ball, lt_min_iff]
  rw [hball]
  exact hconc _ (lt_min hρ hr)

/-- **A bubble at every energy concentration point of Floer cylinders in a closed manifold.** Let
`ω` be a nondegenerate two-form on a closed manifold `M`, let `H` be a `C²` Hamiltonian, and let
`J_t(x)` be structures on the tangent spaces of `M`, tamed by `ω` and `C¹` read in the chart at
every point of `M`, with every frozen structure `J_t` a smooth almost complex structure. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There are
quanta `κ z > 0` with the following property. Let `uₙ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, and suppose that energy at least `δ > 0`
concentrates at a point `z₀ = (s₀, t₀)`: every disc about `z₀` eventually carries energy at least
`δ`. Then there are a subsequence `φ`, centres `cₙ → z₀`, scales `εₙ > 0` with `εₙ → 0`, and a
smooth plane `w : ℝ × ℝ → M`, holomorphic for `J_{t₀}`, such that the rescaled maps
`y ↦ u_{φ n}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` is at least `κ z₀` and, for every `r > 0`, at most the lower limit of the
energies of the `u_{φ n}` over the disc of radius `r` about `z₀`. -/
theorem exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, 0 < δ →
      (∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n)) →
      (∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u n z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u n) z).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z₀.2 (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r, ENNReal.ofReal (ω.floerEnergyDensity
            (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y)) atTop :=
  -- The data `J_t` and `H_t dt` are data on the plane which do not depend on `s`.
  hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂ contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 1) hH hJ α).1)
    (fun z ↦ hJt z.2) (fun z ↦ hJ₀ z.2) he he_inj

/-- **Gromov–Floer compactness for Floer cylinders in a closed manifold, with a bubble at every
bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H` be a `C³`
Hamiltonian of period one in time, and let `J_t(x)` be almost complex structures on the tangent
spaces of `M`, of period one in `t`, tamed by `ω` and `C²` in the charts of `M`, with every frozen
structure `J_t` a smooth almost complex structure. Let `e : M → F` be an injective `C¹` map into a
normed space, such as the Whitney embedding. There are a threshold `δ > 0` and quanta `κ z > 0`
with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer energy density
over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then the subsequence `φ`, the
finite set `Z` of bubbling points in the strip and the limit `v` of the compactness theorem for
Floer cylinders (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical`) can
be chosen so that, besides its conclusions, every bubbling point `z = (s, t) ∈ Z` carries a
bubble: there are a further subsequence `ψ`, centres `cₙ → z`, scales `εₙ > 0` with `εₙ → 0` and
a smooth plane `w : ℝ × ℝ → M`, holomorphic for the frozen structure `J_t`, such that the rescaled
maps `y ↦ u_{φ (ψ n)}(cₙ + εₙ y)` converge to `w` locally uniformly through `e`, and the area
`∫ ω(∂ₛw, ∂ₜw)` of `w` is at least `κ z` and, for every `r > 0`, at most the lower limit of the
energies of the `u_{φ (ψ n)}` over the disc of radius `r` about `z`. -/
theorem exists_pos_forall_exists_rescale_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧ ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} →
          ∃ A, ∀ n, ∀ y ∈ C,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y ≤ A) ∧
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
            J z.2 (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∀ r > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
            liminf (fun n ↦ ∫⁻ y in ball z r, ENNReal.ofReal (ω.floerEnergyDensity
              (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ (ψ n))) y)) atTop := by
  obtain ⟨δ, hδ, hcomp⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_cylindrical
      hH hHper hJ hJper hJt he he_inj
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_cylindrical
      (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le one_le_two) hJt hJ₀ he he_inj
  refine ⟨δ, hδ, κ, hκ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt⟩ :=
    hcomp (fun k ↦ (hu k).of_le (by norm_cast)) hper hfl hint hE
  -- Energy at least `δ` concentrates at every bubbling point along `φ`.
  exact ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvper, hconv, hpt,
    fun z hz ↦ hbub hδ (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n)) (hconc z hz)⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
