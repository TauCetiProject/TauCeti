/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.RightCorrection

/-!
# Transversality at the identity

A projection onto the tangent space gives the coordinate system
for the transverse correction. Near the identity no other element
of the subgroup satisfies the transverse equation.
-/

public section

open Set Filter Topology Metric NormedSpace
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {G R : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ) {N : Subgroup G} (hN : IsClosed (N : Set G))
  (π : R →ₗ[ℝ] linearTangent ρ N)
  (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)

include hN hπ in
/-- Choose a finite coordinate frame for the given tangent projection. -/
theorem exists_frame_of_projection :
    ∃ (k : ℕ) (B : (Fin k → ℝ) →L[ℝ] R) (P : R →L[ℝ] (Fin k → ℝ)),
      IsTangentFrame ρ N B P ∧ ∀ z, P z = 0 ↔ π z = 0 := by
  let T := linearTangent ρ N
  let k := Module.finrank ℝ T
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (Fin k → ℝ) T
    (by rw [Module.finrank_pi, Fintype.card_fin])
  let B := T.subtype ∘ₗ e.toLinearMap
  let P := e.symm.toLinearMap ∘ₗ π
  refine ⟨k, B.toContinuousLinearMap, P.toContinuousLinearMap, ⟨hN, ?_, ?_⟩, ?_⟩
  · change LinearMap.range (T.subtype ∘ₗ e.toLinearMap) = T
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]
  · intro z
    change e.symm ((π.comp (linearTangent ρ N).subtype) (e z)) = z
    rw [hπ, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
  intro z
  change e.symm (π z) = 0 ↔ π z = 0
  exact e.symm.map_eq_zero_iff

variable {k : ℕ} {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}

private theorem eventually_exp_eq_zero (hl : Function.LeftInverse P B) :
    ∀ᶠ z in 𝓝 (0 : Fin k → ℝ), P (exp (B z) - 1) = 0 → z = 0 := by
  have hf : HasStrictFDerivAt exp (1 : R →L[ℝ] R) (B 0) := by
    simpa using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R))
  have hd := P.hasStrictFDerivAt.comp _ ((hf.comp _ B.hasStrictFDerivAt).sub_const 1)
  obtain ⟨S, hs, h⟩ := hd.approximates_deriv_on_nhds (c := 1 / 2) (Or.inr (by positivity))
  filter_upwards [hs] with z hz
  intro he
  have hb := h z hz 0 (mem_of_mem_nhds hs)
  simp [he, hl z] at hb
  exact norm_le_zero_iff.mp (by linarith)

include hρ hN hπ in
/-- Near the identity the transverse slice meets the subgroup only
at the identity. -/
theorem eventually_eq_one_of_transverse :
    ∀ᶠ g in 𝓝 (1 : G), g ∈ N → π ((ρ g).val - 1) = 0 → g = 1 := by
  obtain ⟨k, B, P, h, hp⟩ := exists_frame_of_projection hN π hπ
  obtain ⟨r, hr, he⟩ :=
    nhds_basis_closedBall.mem_iff.mp (eventually_exp_eq_zero h.left_inv)
  have hh : ∀ᶠ b in 𝓝 (1 : N), π ((ρ b.val).val - 1) = 0 → b.val = 1 := by
    filter_upwards [h.image_mem_nhds_one hρ hr] with b hb
    obtain ⟨z, hz, rfl⟩ := hb
    intro hz'
    have hp' := (hp _).mpr hz'
    simp only [h.map_exp hρ, TauCeti.expUnit_coe] at hp'
    have he' := he hz hp'
    simp [he', linearExp_zero hρ]
  rw [nhds_subtype] at hh
  filter_upwards [eventually_comap.mp hh] with g hg hn
  exact hg ⟨g, hn⟩ rfl

end Subgroup
