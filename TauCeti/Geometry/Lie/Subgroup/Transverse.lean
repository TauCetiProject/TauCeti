/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
import TauCeti.Analysis.Normed.Algebra.Exponential.Projection
import TauCeti.Analysis.Normed.Algebra.Exponential.RightCorrection

/-!
# Transversality at the identity

A projection onto the tangent space determines a tangent frame by
`TauCeti.exists_isTangentFrame_of_projection`. Near the identity, the only element
`g` of `N` with `π (ρ g - 1) = 0` is the identity.
The theorem `Subgroup.IsTangentFrame.exists_transverse_correction` moves nearby
elements to the slice by left and right multiplication in `N`. The parameters
lie in a fixed ball, and the inverse parameter change has Lipschitz constant two.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Set Filter Topology Metric NormedSpace TauCeti
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal

open Subgroup

namespace TauCeti

variable {G R : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ) {N : Subgroup G} (hN : IsClosed (N : Set G))
  (π : R →ₗ[ℝ] linearTangent ρ N)
  (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)

include hρ hN hπ in
/-- Near the identity the transverse slice meets the subgroup only
at the identity. -/
theorem eventually_eq_one_of_mem_of_apply_sub_one_eq_zero :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ N → π ((ρ g).val - 1) = 0 → g = 1 := by
  obtain ⟨k, B, P, h, hp⟩ := exists_isTangentFrame_of_projection hN π hπ
  obtain ⟨r, hr, he⟩ :=
    nhds_basis_closedBall.mem_iff.mp (eventually_eq_zero_of_apply_exp_sub_one_eq_zero h.left_inv)
  have hh : ∀ᶠ b in 𝓝 (1 : N), π ((ρ b.val).val - 1) = 0 → b.val = 1 := by
    filter_upwards [h.image_mem_nhds_one hρ hr] with b hb
    obtain ⟨z, hz, rfl⟩ := hb
    intro hz'
    have hp' := (hp _).mpr hz'
    simp only [h.map_linearExp hρ.injective, TauCeti.expUnit_coe] at hp'
    have he' := he hz hp'
    simp [he', linearExp_zero hρ.injective]
  rw [nhds_subtype] at hh
  filter_upwards [eventually_comap.mp hh] with g hg hn
  exact hg ⟨g, hn⟩ rfl

end TauCeti

namespace Subgroup

variable {k : ℕ} {G R X ι : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] {N : Subgroup G}

variable {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ)
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  (h : IsTangentFrame ρ N B P)

include hρ h in
/-- There is a radius `r > 0` with the following property. For each neighborhood `V` of `1`
and each `g` sufficiently close to `1`, a map `θ` sends `closedBall 0 r` into `closedBall 0 1`.
On the first ball, `θ` is antilipschitz with constant `2`. For every `u` in this ball, the
corrected element `z = linearExp ρ (B u) * g * (linearExp ρ (B (θ u)))⁻¹` belongs to `V`
and lies in the transverse slice given by `P ((ρ z).val - 1) = 0`. -/
theorem IsTangentFrame.exists_transverse_correction :
    ∃ r : ℝ, 0 < r ∧ ∀ V ∈ 𝓝 (1 : G), ∀ᶠ g in 𝓝 (1 : G),
      ∃ θ : (Fin k → ℝ) → Fin k → ℝ,
        MapsTo θ (closedBall 0 r) (closedBall 0 1) ∧
        AntilipschitzWith 2 ((closedBall (0 : Fin k → ℝ) r).domRestrict θ) ∧
        ∀ u ∈ closedBall (0 : Fin k → ℝ) r,
          linearExp ρ (B u) * g * (linearExp ρ (B (θ u)))⁻¹ ∈ V ∧
          P ((ρ (linearExp ρ (B u) * g * (linearExp ρ (B (θ u)))⁻¹)).val - 1) = 0 := by
  let := hρ.isInducing.isTopologicalGroup ρ
  obtain ⟨φ, r, hr, he, hs⟩ := exists_right_correction h.left_inv
  let D := closedBall (0 : Fin k → ℝ) r
  let f (u) := linearExp ρ (B u)
  let θ (g : G) (u) := φ (u, (ρ g).val)
  let F (p : (Fin k → ℝ) × G) := f p.1 * p.2 * (f (θ p.2 p.1))⁻¹
  have hf : Continuous f := TauCeti.continuous_linearExp hρ.isEmbedding B.continuous h.mem
  have hc : Continuous (fun g ↦ (ρ g).val) := Units.continuous_val.comp hρ.continuous
  refine ⟨r, hr, fun V hv ↦ ?_⟩
  have hD : ∀ᶠ g in 𝓝 (1 : G), ∀ u ∈ D, F (u, g) ∈ V := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro u hu
    have ht : ContinuousAt (fun p : (Fin k → ℝ) × G ↦ θ p.2 p.1) (u, 1) :=
      (he u hu).2.comp_of_eq
        (continuous_fst.prodMk (hc.comp continuous_snd)).continuousAt (by simp)
    have hh : ContinuousAt F (u, 1) :=
      ((hf.comp continuous_fst).continuousAt.mul continuous_snd.continuousAt).mul
        (hf.continuousAt.comp ht).inv
    exact (hh.comp (x := (1, u)) continuous_swap.continuousAt)
      (show V ∈ 𝓝 (F (u, 1)) by simpa [F, θ, (he u hu).1] using hv)
  have ht := hc.tendsto 1
  simp only [map_one, Units.val_one] at ht
  filter_upwards [ht.eventually hs, hD] with g hg hw'
  refine ⟨θ g, fun _ hu ↦ (hg.1 _ hu).1, ?_, fun u hu ↦ ?_⟩
  · apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa only [NNReal.coe_ofNat, Set.domRestrict_apply] using hg.2 _ u.property _ v.property
  refine ⟨hw' u hu, ?_⟩
  rw [← h.linearExp_neg hρ.injective]
  simp only [map_mul, h.map_linearExp hρ.injective, Units.val_mul, TauCeti.expUnit_coe]
  exact (hg.1 u hu).2

end Subgroup
