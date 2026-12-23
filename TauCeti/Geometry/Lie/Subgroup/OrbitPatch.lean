/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.TangentFrame
import TauCeti.Geometry.Lie.Subgroup.LogProduct
import TauCeti.Topology.Algebra.GroupAction.Covering

/-!
# Separation of exponential patches on an orbit

Suppose that the stabilizer of `x` is discrete. Near `x`, the orbit map
is injective on small exponential patches. If two patches for the same
frame meet, the logarithm of the change of center belongs to the tangent
space of the subgroup. The radius depends on an upper bound for the
norm of the frame and is uniform in the closed subgroup.

The argument combines local injectivity of the orbit map with the
uniform domain for logarithms of products in
`TauCeti.eventually_log_exp_mul_exp_mem_linearLieSubalgebra`.
-/

@[expose] public section

open Function Set Filter Topology NormedSpace Metric Subgroup TauCeti
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MulAction

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [MulAction G X]

/-- The points of an orbit with coordinates in a given set. -/
noncomputable def expPatch [CompleteSpace R] {ι : Type*} (ρ : G →* Rˣ) (B : ι → R)
    (x : X) (A : Set ι) : Set X :=
  (fun z ↦ linearExp ρ (B z) • x) '' A

variable [FiniteDimensional ℝ R] [TopologicalSpace G] {ρ : G →* Rˣ}

section

variable [TopologicalSpace X] [ContinuousSMul G X] {H : Subgroup G} {x : X}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}

/-- A tangent frame maps compact coordinate sets to compact orbit patches. -/
theorem _root_.Subgroup.IsTangentFrame.isCompact_expPatch
    (hρ : IsClosedEmbedding ρ) (h : IsTangentFrame ρ H B P)
    {A : Set (Fin k → ℝ)} (ha : IsCompact A) : IsCompact (expPatch ρ B x A) :=
  ha.image ((h.continuous_linearExp hρ).smul continuous_const)

end

/-- A radius at which each frame of norm at most `N` has injective
patches. Intersecting patches have a tangent change of center. -/
def IsOrbitSeparationRadius (ρ : G →* Rˣ) (k : ℕ) (x : X) (N : ℝ≥0) (r : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ {H : Subgroup G} {B : (Fin k → ℝ) →L[ℝ] R}
      {P : R →L[ℝ] (Fin k → ℝ)}, IsTangentFrame ρ H B P → ‖B‖ ≤ N →
    (∀ b ∈ U, InjOn (fun g : G ↦ g • (b • x))
      ((fun v ↦ linearExp ρ (B v)) '' closedBall 0 r)) ∧
    (∀ b ∈ U, ∀ c ∈ U, ¬Disjoint (expPatch ρ B (b • x) (closedBall 0 r))
      (expPatch ρ B (c • x) (closedBall 0 r)) →
      log (ρ (b * c⁻¹)).val ∈ linearTangent ρ H)

variable (hρ : IsClosedEmbedding ρ) [IsTopologicalGroup G]

include hρ in
/-- For a fixed bound on the frame norm, the radii for separation
can be chosen independently of the subgroup. -/
theorem exists_isOrbitSeparationRadius (k : ℕ) (x : X) [DiscreteTopology (stabilizer G x)]
    (N : ℝ≥0) : ∃ r : ℝ, 0 < r ∧ IsOrbitSeparationRadius ρ k x N r := by
  obtain ⟨W, how, h1w, hi⟩ := TauCeti.isLocallyInjective_smul_const (y := x) (1 : G)
  have hw := how.mem_nhds h1w
  have hw' : {p : G × G | p.1 * p.2 ∈ W} ∈ 𝓝 (1, 1) :=
    continuous_mul.continuousAt (by simpa using hw)
  obtain ⟨V, hv, U, hu, hvu⟩ := mem_nhds_prod_iff.mp hw'
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    (eventually_forall_mem_of_map_eq_expUnit hρ.isInducing hv)
  obtain ⟨t, ht, ht'⟩ := nhds_basis_closedBall.mem_iff.mp
    (eventually_log_exp_mul_exp_mem_linearLieSubalgebra R)
  let r := min s t / (N + 1 : ℝ)
  have hr : 0 < r := div_pos (lt_min hs ht) (by positivity)
  have hr' : (N : ℝ) * r ≤ min s t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans
      ((le_div_iff₀' (by positivity : 0 < (N + 1 : ℝ))).mp le_rfl)
  refine ⟨r, hr, U, hu, ?_⟩
  intro H B P h hb
  have hb' {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r) : ‖B z‖ ≤ min s t :=
    (B.le_of_opNorm_le hb z).trans
      ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) N.coe_nonneg).trans hr')
  have hm {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r) {a} (ha : a ∈ U) :
      linearExp ρ (B z) * a ∈ W :=
    hvu (show (linearExp ρ (B z), a) ∈ V ×ˢ U from
      ⟨hs' (mem_closedBall_zero_iff.mpr ((hb' hz).trans (min_le_left ..))) _
        (h.map_linearExp hρ.injective z), ha⟩)
  constructor
  · rintro b hb _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact mul_right_cancel (hi (hm hz hb) (hm hw hb)
      (by simpa only [mul_smul] using he))
  intro b hb c hc hd
  obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, he⟩ := not_disjoint_iff.mp hd
  have he' : linearExp ρ (B w) * c = linearExp ρ (B z) * b :=
    hi (hm hw hc) (hm hz hb) (by simpa only [mul_smul] using he)
  have hbc : b * c⁻¹ = (linearExp ρ (B z))⁻¹ * linearExp ρ (B w) := by
    rw [← mul_inv_eq_iff_eq_mul] at he'
    rw [← he']
    group
  have ht'' : (B (-z), B w) ∈ closedBall (0 : R × R) t := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by simpa using (hb' hz).trans (min_le_right ..))
      ((hb' hw).trans (min_le_right ..))
  rw [hbc, ← h.linearExp_neg hρ.injective, map_mul, h.map_linearExp hρ.injective,
    h.map_linearExp hρ.injective, Units.val_mul, TauCeti.expUnit_coe, TauCeti.expUnit_coe]
  apply mem_linearTangent_iff_mem_linearLieSubalgebra.mpr
  exact ht' ht'' _ (hρ.isClosedMap _ h.closed)
    (mem_linearTangent_iff_mem_linearLieSubalgebra.mp (h.mem _))
    (mem_linearTangent_iff_mem_linearLieSubalgebra.mp (h.mem _))

end MulAction
