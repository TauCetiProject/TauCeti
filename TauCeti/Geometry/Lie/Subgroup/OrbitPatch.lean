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
# Covering an orbit and separating exponential patches

Let `ρ : G →* Rˣ` be a closed embedding into the units of a finite-dimensional
real normed algebra. Suppose `G` acts on `X`. For a tangent frame of a closed subgroup
`H`, any coordinate neighborhood of zero gives an exponential patch at `x`.
Countably many translates of this patch cover the orbit of `x` under `H`
(`Subgroup.IsTangentFrame.exists_expPatch_cover`).

For separation, suppose also that the stabilizer of `x` is discrete.
Fix an upper bound on the norm of the tangent frame. A single radius and a single
identity neighborhood work for all frame dimensions and
all closed subgroups. For every representative `b` in that neighborhood, the orbit map at
`b • x` is injective on the small exponential image. If the patches for the same frame at
`b • x` and `c • x` meet, with both `b` and `c` in that neighborhood, then
`log (ρ (b * c⁻¹)).val` lies in the tangent space of the subgroup.

The uniform radius lets us compare patches for a sequence of closed subgroups.
Patches with centers whose relative logarithm is not tangent must be disjoint.
The argument combines local injectivity of the orbit map with the
uniform domain for logarithms of products in
`TauCeti.eventually_log_exp_mul_exp_mem_linearLieSubalgebra`.
-/

public section

open Function Set Filter Topology NormedSpace Metric Subgroup TauCeti MulAction
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace MonoidHom

variable {k : ℕ} {G R X : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [MulAction G X]

/-- The part of the orbit of `x` parametrized by the points `linearExp ρ (B z) • x`
for `z ∈ A`. The exponential describes the action when each `B z` is tangent to the group. -/
noncomputable def expPatch [CompleteSpace R] {ι : Type*} (ρ : G →* Rˣ) (B : ι → R)
    (x : X) (A : Set ι) : Set X :=
  (fun z ↦ linearExp ρ (B z) • x) '' A

/-- The exponential patch is the image of its coordinate set under the orbit chart. -/
theorem expPatch_def [CompleteSpace R] {ι : Type*} (ρ : G →* Rˣ) (B : ι → R)
    (x : X) (A : Set ι) :
    ρ.expPatch B x A = (fun z ↦ linearExp ρ (B z) • x) '' A := by
  rw [expPatch]

/-- A larger coordinate set gives a larger exponential patch. -/
@[gcongr]
theorem expPatch_mono [CompleteSpace R] {ι : Type*} {ρ : G →* Rˣ} {B : ι → R}
    {x : X} {A A' : Set ι} (h : A ⊆ A') : ρ.expPatch B x A ⊆ ρ.expPatch B x A' := by
  rw [expPatch_def, expPatch_def]
  exact image_mono h

/-- A point of the patch has a coordinate in the specified set. -/
@[simp, grind =]
theorem mem_expPatch_iff [CompleteSpace R] {ι : Type*} {ρ : G →* Rˣ} {B : ι → R}
    {x y : X} {A : Set ι} :
    y ∈ ρ.expPatch B x A ↔ ∃ z ∈ A, linearExp ρ (B z) • x = y :=
  Iff.rfl

variable [FiniteDimensional ℝ R] {ρ : G →* Rˣ}

/-- If the representation is injective and the parameter values are tangent to `H`,
the exponential patch lies in the orbit under `H`. -/
theorem _root_.Function.Injective.expPatch_subset_orbit {ι : Type*} {B : ι → R}
    {H : Subgroup G} {x : X} {A : Set ι} (hρ : Injective ρ)
    (hb : ∀ z ∈ A, B z ∈ linearTangent ρ H) :
    ρ.expPatch B x A ⊆ orbit H x := by
  rintro y hy
  obtain ⟨z, hz, rfl⟩ := mem_expPatch_iff.mp hy
  exact ⟨⟨_, linearExp_mem hρ (hb z hz)⟩, rfl⟩

variable [TopologicalSpace G]

open TopologicalSpace in
/-- For a closed linear embedding and a tangent frame of `H`, countably many translates
of the exponential patch of any neighborhood of zero cover the orbit of `x` under `H`. -/
theorem _root_.Subgroup.IsTangentFrame.exists_expPatch_cover {H : Subgroup G}
    {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
    (h : IsTangentFrame ρ H B P) (hρ : IsClosedEmbedding ρ) (x : X)
    {A : Set (Fin k → ℝ)} (ha : A ∈ 𝓝 0) :
    ∃ f : ℕ → H, orbit H x ⊆ ⋃ n, (f n • ·) ⁻¹' ρ.expPatch B x A := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.isEmbedding.secondCountableTopology
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp ha
  refine ⟨denseSeq H, ?_⟩
  rintro _ ⟨a, rfl⟩
  have ht : Tendsto (· * a) (𝓝 a⁻¹) (𝓝 1) := by
    simpa using (continuous_mul_const a).tendsto a⁻¹
  obtain ⟨n, z, hz, he⟩ := (denseRange_denseSeq H).mem_nhds (ht (h.image_mem_nhds_one hρ hr))
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [mem_preimage]
  dsimp only at he
  rw [← mul_smul, ← he]
  exact MonoidHom.mem_expPatch_iff.mpr ⟨z, hsub hz, rfl⟩

/-- Suppose `ρ` induces the topology of `G` and the action is continuous. If `B` is continuous
on a compact set `A` and takes tangent values there, its exponential patch is compact. -/
theorem _root_.Topology.IsInducing.isCompact_expPatch [TopologicalSpace X]
    [ContinuousSMul G X] {E : Type*} [TopologicalSpace E] {H : Subgroup G}
    {B : E → R} {x : X} {A : Set E} (hρ : IsInducing ρ) (hc : ContinuousOn B A)
    (hb : ∀ z ∈ A, B z ∈ linearTangent ρ H) (ha : IsCompact A) :
    IsCompact (ρ.expPatch B x A) := by
  rw [expPatch_def]
  apply ha.image_of_continuousOn
  intro z hz
  exact (hρ.tendsto_linearExp (hc z hz)
    (eventually_mem_nhdsWithin.mono hb)).smul tendsto_const_nhds

/-- There is a neighborhood `U` of the identity that works for every subgroup `H`,
every frame dimension and every tangent frame `B` of norm at most `N`.
For `b ∈ U`, the orbit map at `b • x` is injective on the exponential image of
the closed ball of radius `r` in frame coordinates. If the patches at `b • x` and
`c • x` meet for `b, c ∈ U`, then `log (ρ (b * c⁻¹)).val` is tangent to `H`. -/
def IsOrbitSeparationRadius (ρ : G →* Rˣ) (x : X) (N : ℝ≥0) (r : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ {k : ℕ} {H : Subgroup G} {B : (Fin k → ℝ) →L[ℝ] R}
      {P : R →L[ℝ] (Fin k → ℝ)}, IsTangentFrame ρ H B P → ‖B‖ ≤ N →
    (∀ b ∈ U, InjOn (fun g : G ↦ g • (b • x))
      ((fun v ↦ linearExp ρ (B v)) '' closedBall 0 r)) ∧
    (∀ b ∈ U, ∀ c ∈ U, ¬Disjoint (ρ.expPatch B (b • x) (closedBall 0 r))
      (ρ.expPatch B (c • x) (closedBall 0 r)) →
      log (ρ (b * c⁻¹)).val ∈ linearTangent ρ H)

/-- One neighborhood gives injectivity and tangent separation for all admissible frames. -/
theorem isOrbitSeparationRadius_iff {x : X} {N : ℝ≥0} {r : ℝ} :
    ρ.IsOrbitSeparationRadius x N r ↔
      ∃ U ∈ 𝓝 (1 : G), ∀ {k : ℕ} {H : Subgroup G} {B : (Fin k → ℝ) →L[ℝ] R}
          {P : R →L[ℝ] (Fin k → ℝ)}, IsTangentFrame ρ H B P → ‖B‖ ≤ N →
        (∀ b ∈ U, InjOn (fun g : G ↦ g • (b • x))
          ((fun v ↦ linearExp ρ (B v)) '' closedBall 0 r)) ∧
        (∀ b ∈ U, ∀ c ∈ U, ¬Disjoint (ρ.expPatch B (b • x) (closedBall 0 r))
          (ρ.expPatch B (c • x) (closedBall 0 r)) →
          log (ρ (b * c⁻¹)).val ∈ linearTangent ρ H) :=
  Iff.rfl

/-- A separation radius also works for smaller radii and smaller frame bounds. -/
theorem IsOrbitSeparationRadius.mono {x : X} {N N' : ℝ≥0} {r r' : ℝ}
    (h : ρ.IsOrbitSeparationRadius x N r) (hN : N' ≤ N) (hr : r' ≤ r) :
    ρ.IsOrbitSeparationRadius x N' r' := by
  obtain ⟨U, hu, hU⟩ := isOrbitSeparationRadius_iff.mp h
  refine isOrbitSeparationRadius_iff.mpr ⟨U, hu, ?_⟩
  intro k H B P hB hb
  obtain ⟨hi, ht⟩ := hU hB (hb.trans hN)
  exact ⟨fun b hb ↦ (hi b hb).mono (image_mono (closedBall_subset_closedBall hr)),
    fun b hb c hc hbc ↦ ht b hb c hc fun hd ↦ hbc (hd.mono
      (expPatch_mono (closedBall_subset_closedBall hr))
      (expPatch_mono (closedBall_subset_closedBall hr)))⟩

/-- With a discrete stabilizer, a bound on the frame norm gives a positive separation
radius independent of the closed subgroup and the dimension of the frame. -/
theorem _root_.Topology.IsClosedEmbedding.exists_isOrbitSeparationRadius
    (hρ : IsClosedEmbedding ρ) (x : X) [DiscreteTopology (stabilizer G x)]
    (N : ℝ≥0) : ∃ r : ℝ, 0 < r ∧ ρ.IsOrbitSeparationRadius x N r := by
  have := hρ.isInducing.isTopologicalGroup ρ
  obtain ⟨W, hw, hi⟩ := isLocallyInjective_iff_nhds.mp
    (TauCeti.isLocallyInjective_smul_const (y := x)) (1 : G)
  obtain ⟨U, hu, hmul⟩ := exists_nhds_one_split hw
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    (eventually_forall_mem_of_map_eq_expUnit hρ.isInducing hu)
  obtain ⟨t, ht, ht'⟩ := nhds_basis_closedBall.mem_iff.mp
    (eventually_log_exp_mul_exp_mem_linearLieSubalgebra R)
  let r := min s t / (N + 1 : ℝ)
  have hr : 0 < r := div_pos (lt_min hs ht) (by positivity)
  have hr' : (N : ℝ) * r ≤ min s t :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans
      ((le_div_iff₀' (by positivity : 0 < (N + 1 : ℝ))).mp le_rfl)
  refine ⟨r, hr, isOrbitSeparationRadius_iff.mpr ⟨U, hu, ?_⟩⟩
  intro k H B P h hb
  have hb' {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r) : ‖B z‖ ≤ min s t :=
    (B.le_of_opNorm_le_of_le hb (mem_closedBall_zero_iff.mp hz)).trans hr'
  have hm {z : Fin k → ℝ} (hz : z ∈ closedBall 0 r) {a} (ha : a ∈ U) :
      linearExp ρ (B z) * a ∈ W :=
    hmul _ (hs' (mem_closedBall_zero_iff.mpr ((hb' hz).trans (min_le_left ..))) _
      (h.map_linearExp z)) _ ha
  constructor
  · rintro b hb _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact mul_right_cancel (hi (hm hz hb) (hm hw hb)
      (by simpa only [mul_smul] using he))
  intro b hb c hc hd
  obtain ⟨_, hz₀, hw₀⟩ := not_disjoint_iff.mp hd
  obtain ⟨z, hz, rfl⟩ := mem_expPatch_iff.mp hz₀
  obtain ⟨w, hw, he⟩ := mem_expPatch_iff.mp hw₀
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
  rw [hbc, ← h.linearExp_neg hρ.injective]
  simp only [map_mul, h.map_linearExp, Units.val_mul, TauCeti.expUnit_coe]
  apply mem_linearTangent_iff_mem_linearLieSubalgebra.mpr
  exact ht' ht'' _ (hρ.isClosedMap _ h.closed)
    (mem_linearTangent_iff_mem_linearLieSubalgebra.mp (h.mem _))
    (mem_linearTangent_iff_mem_linearLieSubalgebra.mp (h.mem _))

end MonoidHom
