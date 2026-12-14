/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Concentration
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Bubbles of Floer solutions on the plane in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
let `K = K_s ds + K_t dt` be a perturbation datum on the whole plane `ℝ × ℝ` with `C²` components,
and let `J(z, x)` be almost complex structures on the tangent spaces of `M`, tamed by `ω`, `C¹` in
the charts of `M`, with every frozen structure `J(z, ·)` a smooth almost complex structure. Such
data are, for instance, the cylindrical data `H_t dt` and `J_t` of Floer cylinders, the
continuation homotopy between two Hamiltonians with structures interpolating between two families,
and the perturbation of a PSS plane read in real coordinates.

* **A bubble at every energy concentration point** (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂`).
  Where energy at least `δ > 0` concentrates at a point `z₀` along smooth solutions of the Floer
  equation for `K` and `J`, a subsequence rescaled at points `cₙ → z₀` by factors `εₙ → 0`
  converges, after applying an injective `C¹` map `e : M → F` such as the Whitney embedding,
  locally uniformly to a smooth plane `w`, holomorphic for the frozen structure `J(z₀, ·)`, of area
  at least `κ z₀ > 0` and, for every `r > 0`, at most the lower limit of the energies of the
  solutions over the disc of radius `r` about `z₀`. The quanta `κ` are chosen before the point and
  the sequence. Neither periodicity in `t` nor a bound on the energy is used.

The plane `ℝ × ℝ` is not compact, so the bubble at `z₀` comes from the quanta and bubbles on
closed discs of an open domain
(`exists_forall_closedBall_subset_forall_exists_rescale_of_concentration`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), applied to the whole domain `ℝ × ℝ`: on every compact
set of the domain the structures `J(z, ·)` are uniformly tame with respect to `e` (in the same
namespace, `exists_pos_forall_mul_norm_mvfderiv_sq_le`) and the pushforwards through `e` of the
Hamiltonian vector fields `X_{K_s}` and `X_{K_t}` are bounded (in the same namespace,
`exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact`). The quantum `κ z₀` comes
from energy quantization for the frozen structure `J(z₀, ·)` on the compact manifold `M`. The
Hausdorff property of `M`, which the rescaling theorem uses, follows from the injectivity of `e`.

The bubbles are planes; extending them to spheres of `M` is not treated here.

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
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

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

end TauCeti.SmoothTwoForm.IsNondegenerate
