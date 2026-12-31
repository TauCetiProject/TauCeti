/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.GroupTheory.GroupAction.Orbit.Stabilizer.Sum

/-!
# Unfolding sums over orbits

Let a discrete subgroup `Γ` of a second countable locally compact group `G` act on a set `Y`, and
let `k_y` (`y ∈ Y`) be measurable functions on `G` with `k_{γ • y} (γ x) = k_y (x)`. The
integral over `Γ \ G` of the sum of the `k_z` over the orbit of `y` is the integral of `k_y` over
`Γ_y \ G`, where `Γ_y` is the stabiliser of `y`
(`Subgroup.integral_tsum_orbit_eq_integral_stabilizer`). The hypothesis is that the sum of the
norms `‖k_z‖` over the orbit has finite integral over `Γ \ G`, or equivalently that `k_y` is
integrable over `Γ_y \ G`; integrability over `Γ \ G` of the sum of the `k_z` themselves does not
suffice, since it allows cancellation. This is the unfolding of Poincaré-type series. The same holds
for a group `Γ` acting on `Y` and embedded in `G` by an injective homomorphism with discrete image
(`MonoidHom.integral_tsum_orbit_eq_integral_map_stabilizer`).

More generally, if `Y` is countable and `C ⊂ Y` is a block, in the sense that `γ` carries a point of
`C` into `C` exactly when `γ` lies in a subgroup `S ⊂ Γ`, and `∑_{y ∈ D} ‖k_y‖` has finite integral
over `Γ \ G`, or equivalently `∑_{y ∈ C} ‖k_y‖` has finite integral over `S \ G`, then the integral
over `Γ \ G` of the sum over the union `D` of the translates of `C` is the integral over `S \ G` of
the sum over `C` (`Subgroup.integral_tsum_block`). For the action of `Γ` on the cosets of a
subgroup `S ⊂ Γ`, this says that the integral over `Γ \ G` of `∑_{q ∈ Γ / S} F ((r q)⁻¹ x)`, for
coset representatives `r q`, is the integral of `F` over `S \ G` when `F` is left `S`-invariant
(`Subgroup.integral_tsum_quotient_eq_integral`). If `F` is left `Γ`-invariant, this is the formula
`∫_{S\G} F = [Γ : S] ∫_{Γ\G} F` for a finite cover
(`Subgroup.integral_cutoffMeasure_eq_relIndex_smul`).

Integrals over `Γ \ G` are integrals against `Γ.cutoffMeasure μ`
(`TauCeti/MeasureTheory/Group/OrbitCutoff/Basic.lean`).

## References

The statements and proofs are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean`
(`New.tsum_cutoff_smul_mem_block`, `New.lintegral_tsum_block`,
`New.integral_tsum_eq_integral_tsum_block`, `New.tsum_integral_eq_integral_tsum_block`,
`New.integral_tsum_block`, `New.integral_tsum_orbit_eq_integral_stabilizer`). The version for an
embedded group is adapted from `New.integral_tsum_orbit_of_lt_top_or_integrable` in the same file of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
commit `bc0e48a9c6`, Apache 2.0, descended from grh-lean).
`Subgroup.integral_tsum_quotient_eq_integral` is adapted from
`New.Grading.integral_tsum_ratBessel_quot` in `src/Lib/Weil/Periods/Unfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the representatives are `Quotient.out`.
-/

public section

open MeasureTheory Measure Set MulAction ProbabilityTheory

open scoped ENNReal

namespace Subgroup

variable {G Y : Type*} [Group G] {Γ S : Subgroup G} [MulAction Γ Y] {C D : Set Y}

open scoped Classical in
/-- Let `γ ∈ Γ` carry a point of `C` into `C` exactly when `γ ∈ S`, and let `D` be the union of the
translates of `C`. If the values of `β` along each `S`-orbit in `G` sum to one, then the sum of
`β (γ x)` over the `γ` that carry `y` into `C` is `1` if `y ∈ D` and `0` otherwise. -/
private theorem tsum_ite_smul_mem_eq (hS : S ≤ Γ) (hC : ∀ γ : Γ, ∀ y ∈ C, γ • y ∈ C ↔ ↑γ ∈ S)
    (hD : ∀ y, y ∈ D ↔ ∃ γ : Γ, γ • y ∈ C) {β : G → ℝ≥0∞} (hβ : ∀ x, ∑' s : S, β (s * x) = 1)
    (y : Y) (x : G) :
    ∑' γ : Γ, (if γ • y ∈ C then β (γ * x) else 0) = if y ∈ D then 1 else 0 := by
  split_ifs with hy
  · obtain ⟨γ₀, hγ₀⟩ := (hD y).1 hy
    -- `(γ γ₀) • y ∈ C` exactly when `γ ∈ S`
    have hmem (γ : Γ) : (γ * γ₀) • y ∈ C ↔ γ ∈ S.subgroupOf Γ := by
      rw [mul_smul, hC _ _ hγ₀, Subgroup.mem_subgroupOf]
    calc ∑' γ : Γ, (if γ • y ∈ C then β (γ * x) else 0)
      _ = ∑' γ : Γ, C.indicator (fun _ ↦ β (γ * x)) (γ • y) := by simp only [indicator_apply]
      _ = ∑' s : S.subgroupOf Γ, β (↑((s : Γ) * γ₀) * x) :=
          TauCeti.MulAction.tsum_indicator_smul_eq_tsum_subgroup hmem fun _ γ ↦ β (γ * x)
      _ = ∑' s : S, β (s * (γ₀ * x)) := by
          rw [← (Subgroup.subgroupOfEquivOfLe hS).toEquiv.tsum_eq]
          simp [mul_assoc]
      _ = 1 := hβ _
  · simp [not_exists.1 (mt (hD y).2 hy)]

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [Countable Y] {μ : Measure G} [μ.IsHaarMeasure]

/-- **Unfolding over a block, for nonnegative functions.** Let `γ ∈ Γ` carry a point of `C ⊂ Y`
into `C` exactly when `γ ∈ S ⊂ Γ`, and let `D` be the union of the translates of `C`. For
measurable `g_y ≥ 0` with `g_{γ • y} (γ x) = g_y (x)`,
`∫_{Γ\G} ∑_{y ∈ D} g_y = ∫_{S\G} ∑_{y ∈ C} g_y`. -/
theorem lintegral_tsum_block (hS : S ≤ Γ) (hC : ∀ γ : Γ, ∀ y ∈ C, γ • y ∈ C ↔ ↑γ ∈ S)
    (hD : ∀ y, y ∈ D ↔ ∃ γ : Γ, γ • y ∈ C) {g : Y → G → ℝ≥0∞} (hg : ∀ y, Measurable (g y))
    (hg_inv : ∀ (γ : Γ) y x, g (γ • y) (γ * x) = g y x) :
    ∫⁻ x, ∑' y : D, g y x ∂Γ.cutoffMeasure μ = ∫⁻ x, ∑' y : C, g y x ∂S.cutoffMeasure μ := by
  classical
  -- With the chosen cutoff `β` of `S`, unfold `β x ∑_C g_y x` along `Γ`, and substitute
  -- `y ↦ γ • y` in the term of `γ`.
  have : DiscreteTopology S := .of_subset (s := (Γ : Set G)) inferInstance hS
  have : Countable Γ := countable_of_Lindelof_of_discrete
  let β : G → ℝ≥0∞ := (count : Measure S).orbitCutoff
  have hβ := isOrbitCutoff_count_iff.1 (isOrbitCutoff_orbitCutoff (count : Measure S) (X := G))
  have hβ_one (x : G) : ∑' s : S, β (s * x) = 1 := hβ.2 x
  have h_term (γ : Γ) (x : G) : β (γ * x) * ∑' y : C, g y (γ * x) =
      ∑' y : Y, (if γ • y ∈ C then β (γ * x) else 0) * g y x := by
    rw [tsum_subtype C fun y ↦ g y (γ * x), ← (MulAction.toPerm γ).tsum_eq,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    simp only [toPerm_apply, indicator, hg_inv]
    split_ifs <;> simp
  have h_sum (x : G) : ∑' γ : Γ, β (γ * x) * ∑' y : C, g y (γ * x) = ∑' y : D, g y x := by
    simp only [h_term]
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_right, tsum_ite_smul_mem_eq hS hC hD hβ_one,
      tsum_subtype D fun y ↦ g y x]
    exact tsum_congr fun y ↦ by by_cases hy : y ∈ D <;> simp [hy, indicator]
  calc ∫⁻ x, ∑' y : D, g y x ∂Γ.cutoffMeasure μ
    _ = ∫⁻ x, ∫⁻ γ : Γ, β (γ • x) * ∑' y : C, g y (γ • x) ∂count ∂Γ.cutoffMeasure μ := by
        simp only [lintegral_count, ← h_sum, Subgroup.smul_def, smul_eq_mul]
    _ = ∫⁻ x, β x * ∑' y : C, g y x ∂μ :=
        lintegral_cutoffMeasure_lintegral (f := fun x ↦ β x * ∑' y : C, g y x)
          (hβ.1.mul (Measurable.tsum fun y : C ↦ hg y))
    _ = ∫⁻ x, ∑' y : C, g y x ∂S.cutoffMeasure μ := by
        rw [Subgroup.cutoffMeasure, cutoffMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hβ.1
          (Measurable.tsum fun y : C ↦ hg y)]
        simp only [Pi.mul_apply, β]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **Unfolding over a block.** Let `γ ∈ Γ` carry a point of `C ⊂ Y` into `C` exactly when
`γ ∈ S ⊂ Γ`, let `D` be the union of the translates of `C`, and let the `k_y` be measurable with
`k_{γ • y} (γ x) = k_y (x)`. If `∑_{y ∈ D} ‖k_y‖` has finite integral over `Γ \ G`, or
`∑_{y ∈ C} ‖k_y‖` has finite integral over `S \ G`, then both have, `∑_{y ∈ D} k_y` is integrable
over `Γ \ G`, `∑_{y ∈ C} k_y` is integrable over `S \ G`, and
`∫_{Γ\G} ∑_{y ∈ D} k_y = ∫_{S\G} ∑_{y ∈ C} k_y`. -/
theorem integral_tsum_block (hS : S ≤ Γ) (hC : ∀ γ : Γ, ∀ y ∈ C, γ • y ∈ C ↔ ↑γ ∈ S)
    (hD : ∀ y, y ∈ D ↔ ∃ γ : Γ, γ • y ∈ C) {k : Y → G → E} (hk : ∀ y, Measurable (k y))
    (hk_inv : ∀ (γ : Γ) y x, k (γ • y) (γ * x) = k y x)
    (h_fin : ∫⁻ x, ∑' y : D, ‖k y x‖ₑ ∂Γ.cutoffMeasure μ < ∞ ∨
      ∫⁻ x, ∑' y : C, ‖k y x‖ₑ ∂S.cutoffMeasure μ < ∞) :
    ∫⁻ x, ∑' y : D, ‖k y x‖ₑ ∂Γ.cutoffMeasure μ < ∞ ∧
      ∫⁻ x, ∑' y : C, ‖k y x‖ₑ ∂S.cutoffMeasure μ < ∞ ∧
      Integrable (fun x ↦ ∑' y : D, k y x) (Γ.cutoffMeasure μ) ∧
      Integrable (fun x ↦ ∑' y : C, k y x) (S.cutoffMeasure μ) ∧
      ∫ x, ∑' y : D, k y x ∂Γ.cutoffMeasure μ = ∫ x, ∑' y : C, k y x ∂S.cutoffMeasure μ := by
  -- `(x, y) ↦ k_y x` has the same law on `(Γ \ G) × D` and on `(S \ G) × C`; then Fubini.
  let : MeasurableSpace Y := ⊤
  have h_unfold (f : E → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, ∑' y : D, f (k y x) ∂Γ.cutoffMeasure μ = ∫⁻ x, ∑' y : C, f (k y x) ∂S.cutoffMeasure μ :=
    lintegral_tsum_block hS hC hD (g := fun y x ↦ f (k y x)) (fun y ↦ hf.comp (hk y))
      fun γ y x ↦ by simp [hk_inv]
  rw [h_unfold _ measurable_eNorm, or_self] at h_fin
  have hD_fin : ∫⁻ x, ∑' y : D, ‖k y x‖ₑ ∂Γ.cutoffMeasure μ < ∞ := by
    rwa [h_unfold _ measurable_eNorm]
  have h_meas (T : Set Y) : Measurable fun p : G × T ↦ k p.2 p.1 :=
    measurable_from_prod_countable_left fun y ↦ hk y
  have h_dist : IdentDistrib (fun p : G × D ↦ k p.2 p.1) (fun p : G × C ↦ k p.2 p.1)
      ((Γ.cutoffMeasure μ).prod count) ((S.cutoffMeasure μ).prod count) := by
    refine ⟨(h_meas D).aemeasurable, (h_meas C).aemeasurable, ext_of_lintegral _ fun f hf ↦ ?_⟩
    rw [lintegral_map hf (h_meas D), lintegral_map hf (h_meas C),
      lintegral_prod (fun p : G × D ↦ f (k p.2 p.1)) (hf.comp (h_meas D)).aemeasurable,
      lintegral_prod (fun p : G × C ↦ f (k p.2 p.1)) (hf.comp (h_meas C)).aemeasurable]
    simpa only [lintegral_count] using h_unfold f hf
  have hC_int : Integrable (fun p : G × C ↦ k p.2 p.1) ((S.cutoffMeasure μ).prod count) := by
    refine ⟨(h_meas C).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ (h_meas C).eNorm.aemeasurable]
    simpa only [lintegral_count] using h_fin
  have hD_int := h_dist.integrable_iff.2 hC_int
  refine ⟨hD_fin, h_fin,
    integrable_tsum_of_integrable_prod_count (k := fun (y : D) x ↦ k y x) hD_int,
    integrable_tsum_of_integrable_prod_count (k := fun (y : C) x ↦ k y x) hC_int, ?_⟩
  calc ∫ x, ∑' y : D, k y x ∂Γ.cutoffMeasure μ
      _ = ∫ p : G × D, k p.2 p.1 ∂(Γ.cutoffMeasure μ).prod count :=
        (integral_prod_count_eq_integral_tsum (k := fun (y : D) x ↦ k y x) hD_int).symm
      _ = ∫ p : G × C, k p.2 p.1 ∂(S.cutoffMeasure μ).prod count := h_dist.integral_eq
      _ = ∫ x, ∑' y : C, k y x ∂S.cutoffMeasure μ :=
        integral_prod_count_eq_integral_tsum (k := fun (y : C) x ↦ k y x) hC_int

omit [Countable Y] in
/-- **Unfolding over an orbit.** Let `y ∈ Y`, let `k_y` be measurable, and let
`k_{γ • y} (γ x) = k_y (x)`. Let `Γ_y` be the stabiliser of `y`, as a subgroup of `G`. If the sum of
`‖k_z‖` over the orbit of `y` has finite integral over `Γ \ G`, or `k_y` is integrable over
`Γ_y \ G`, then both hold, the sum of the `k_z` over the orbit is integrable over `Γ \ G`, and
`∫_{Γ\G} ∑_{z ∈ Γ y} k_z = ∫_{Γ_y\G} k_y`. -/
theorem integral_tsum_orbit_eq_integral_stabilizer {k : Y → G → E} {y : Y} (hk : Measurable (k y))
    (hk_inv : ∀ (γ : Γ) x, k (γ • y) (γ * x) = k y x)
    (h_fin : ∫⁻ x, ∑' z : orbit Γ y, ‖k z x‖ₑ ∂Γ.cutoffMeasure μ < ∞ ∨
      Integrable (k y) (((stabilizer Γ y).map Γ.subtype).cutoffMeasure μ)) :
    ∫⁻ x, ∑' z : orbit Γ y, ‖k z x‖ₑ ∂Γ.cutoffMeasure μ < ∞ ∧
      Integrable (fun x ↦ ∑' z : orbit Γ y, k z x) (Γ.cutoffMeasure μ) ∧
      Integrable (k y) (((stabilizer Γ y).map Γ.subtype).cutoffMeasure μ) ∧
      ∫ x, ∑' z : orbit Γ y, k z x ∂Γ.cutoffMeasure μ =
        ∫ x, k y x ∂((stabilizer Γ y).map Γ.subtype).cutoffMeasure μ := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : Countable (orbit Γ y) := (countable_range fun γ : Γ ↦ γ • y).to_subtype
  -- The functions on the orbit are left translates of `k_y`.
  have hk_smul (γ : Γ) (x : G) : k (γ • y) x = k y ((γ : G)⁻¹ * x) := by
    rw [← hk_inv γ, mul_inv_cancel_left]
  have h_meas (z : orbit Γ y) : Measurable (k z) := by
    obtain ⟨γ, hγ⟩ := mem_orbit_iff.1 z.property
    rw [← hγ, funext (hk_smul γ)]
    exact hk.comp (measurable_const_mul _)
  have h_inv (γ : Γ) (z : orbit Γ y) (x : G) : k ↑(γ • z) (γ * x) = k z x := by
    obtain ⟨γ₀, hγ₀⟩ := mem_orbit_iff.1 z.property
    rw [orbit.coe_smul, ← hγ₀, smul_smul, hk_smul, hk_smul, coe_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  -- The block is the point `y` of the orbit, and its translates cover the orbit.
  let C : Set (orbit Γ y) := {⟨y, mem_orbit_self y⟩}
  have hS : (stabilizer Γ y).map Γ.subtype ≤ Γ := by
    simpa using (stabilizer Γ y).map_le_range Γ.subtype
  have hC (γ : Γ) : ∀ z ∈ C, γ • z ∈ C ↔ ↑γ ∈ (stabilizer Γ y).map Γ.subtype := by
    have h : γ • (⟨y, mem_orbit_self y⟩ : orbit Γ y) = ⟨y, mem_orbit_self y⟩ ↔ γ • y = y := by
      rw [Subtype.ext_iff, orbit.coe_smul]
    simp [C, h]
  have hD (z : orbit Γ y) : z ∈ univ ↔ ∃ γ : Γ, γ • z ∈ C := by
    simp only [C, mem_singleton_iff]
    exact ⟨fun _ ↦ exists_smul_eq Γ z _, fun _ ↦ mem_univ z⟩
  have h_univ (x : G) : ∑' z : (univ : Set (orbit Γ y)), ‖k z x‖ₑ = ∑' z : orbit Γ y, ‖k z x‖ₑ :=
    tsum_univ fun z : orbit Γ y ↦ ‖k z x‖ₑ
  have h_univ' (x : G) : ∑' z : (univ : Set (orbit Γ y)), k z x = ∑' z : orbit Γ y, k z x :=
    tsum_univ fun z : orbit Γ y ↦ k z x
  have h_block : ∫⁻ x, ∑' z : (univ : Set (orbit Γ y)), ‖k z x‖ₑ ∂Γ.cutoffMeasure μ < ∞ ∨
      ∫⁻ x, ∑' z : C, ‖k z x‖ₑ ∂((stabilizer Γ y).map Γ.subtype).cutoffMeasure μ < ∞ :=
    h_fin.imp (fun h ↦ by simpa only [h_univ] using h)
      fun h ↦ by simpa [C, HasFiniteIntegral] using h.hasFiniteIntegral
  obtain ⟨h_orbit, -, h_int, h_int', h_eq⟩ := integral_tsum_block (μ := μ)
    (k := fun z : orbit Γ y ↦ k z) hS hC hD h_meas h_inv h_block
  simp only [C, h_univ, h_univ', tsum_fintype, Finset.univ_unique, default_coe_singleton,
    Finset.sum_singleton] at h_orbit h_int h_int' h_eq
  exact ⟨h_orbit, h_int, h_int', h_eq⟩

/-- **Unfolding over cosets.** Let `S ⊂ Γ`, let `r` choose a representative of each coset of `S` in
`Γ`, and let `F` be measurable and left `S`-invariant. If `∑_{q ∈ Γ/S} ‖F ((r q)⁻¹ x)‖` has finite
integral over `Γ \ G`, or `F` is integrable over `S \ G`, then both hold,
`∑_{q ∈ Γ/S} F ((r q)⁻¹ x)` is integrable over `Γ \ G`, and
`∫_{Γ\G} ∑_{q ∈ Γ/S} F ((r q)⁻¹ x) = ∫_{S\G} F`. -/
theorem integral_tsum_quotient_eq_integral (hS : S ≤ Γ) {r : Γ ⧸ S.subgroupOf Γ → Γ}
    (hr : Function.RightInverse r QuotientGroup.mk) {F : G → E} (hF : Measurable F)
    (hF_inv : ∀ s ∈ S, ∀ x, F (s * x) = F x)
    (h_fin : ∫⁻ x, ∑' q : Γ ⧸ S.subgroupOf Γ, ‖F ((r q : G)⁻¹ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞ ∨
      Integrable F (S.cutoffMeasure μ)) :
    ∫⁻ x, ∑' q : Γ ⧸ S.subgroupOf Γ, ‖F ((r q : G)⁻¹ * x)‖ₑ ∂Γ.cutoffMeasure μ < ∞ ∧
      Integrable (fun x ↦ ∑' q : Γ ⧸ S.subgroupOf Γ, F ((r q : G)⁻¹ * x)) (Γ.cutoffMeasure μ) ∧
      Integrable F (S.cutoffMeasure μ) ∧
      ∫ x, ∑' q : Γ ⧸ S.subgroupOf Γ, F ((r q : G)⁻¹ * x) ∂Γ.cutoffMeasure μ =
        ∫ x, F x ∂S.cutoffMeasure μ := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : Countable (Γ ⧸ S.subgroupOf Γ) := Quotient.countable
  let k (q : Γ ⧸ S.subgroupOf Γ) (x : G) : E := F ((r q : G)⁻¹ * x)
  -- The term of a coset may be read at any representative.
  have hk (γ : Γ) (x : G) : k γ x = F ((γ : G)⁻¹ * x) := by
    have h : (r γ)⁻¹ * γ ∈ S.subgroupOf Γ := QuotientGroup.eq.1 (hr _)
    simpa [k, mul_assoc] using hF_inv _ (mem_subgroupOf.1 h) ((γ : G)⁻¹ * x)
  have hk_one : k (1 : Γ) = F := funext fun x ↦ by simp [hk]
  have hk_inv (γ : Γ) (q : Γ ⧸ S.subgroupOf Γ) (x : G) : k (γ • q) (γ * x) = k q x := by
    induction q using QuotientGroup.induction_on with | _ δ
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, hk, hk]
    simp [mul_assoc]
  -- The coset `S` is a block with group `S`, and its translates are all the cosets.
  have hC (γ : Γ) : ∀ q ∈ ({((1 : Γ) : Γ ⧸ S.subgroupOf Γ)} : Set (Γ ⧸ S.subgroupOf Γ)),
      γ • q ∈ ({((1 : Γ) : Γ ⧸ S.subgroupOf Γ)} : Set (Γ ⧸ S.subgroupOf Γ)) ↔ (γ : G) ∈ S := by
    rintro _ rfl
    simp [QuotientGroup.eq, mem_subgroupOf]
  have hD (q : Γ ⧸ S.subgroupOf Γ) : q ∈ univ ↔
      ∃ γ : Γ, γ • q ∈ ({((1 : Γ) : Γ ⧸ S.subgroupOf Γ)} : Set (Γ ⧸ S.subgroupOf Γ)) :=
    ⟨fun _ ↦ exists_smul_eq Γ q _, fun _ ↦ mem_univ q⟩
  have h_univ (x : G) := tsum_univ fun q ↦ k q x
  have h_univ' (x : G) := tsum_univ fun q ↦ ‖k q x‖ₑ
  have h := integral_tsum_block (μ := μ) hS hC hD (k := k)
    (fun q ↦ hF.comp (measurable_const_mul _)) hk_inv
  simp only [h_univ, h_univ', tsum_fintype, Finset.univ_unique, default_coe_singleton,
    Finset.sum_singleton, hk_one] at h
  obtain ⟨h₁, -, h₂, h₃, h₄⟩ :=
    h (h_fin.imp_right fun h ↦ (hasFiniteIntegral_def _ _).1 h.hasFiniteIntegral)
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- For `S` of finite index in `Γ`, a measurable left `Γ`-invariant function is integrable over
`S \ G` exactly when it is integrable over `Γ \ G`. -/
theorem integrable_cutoffMeasure_iff_of_isFiniteRelIndex [S.IsFiniteRelIndex Γ] (hS : S ≤ Γ)
    {F : G → E} (hF : Measurable F) (hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) :
    Integrable F (S.cutoffMeasure μ) ↔ Integrable F (Γ.cutoffMeasure μ) := by
  have hq (q : Γ ⧸ S.subgroupOf Γ) (x : G) : F ((q.out : G)⁻¹ * x) = F x :=
    hF_inv _ (Γ.inv_mem q.out.property) x
  have : (S.subgroupOf Γ).FiniteIndex := IsFiniteRelIndex.to_finiteIndex_subgroupOf
  have := Fintype.ofFinite (Γ ⧸ S.subgroupOf Γ)
  have h := integral_tsum_quotient_eq_integral (μ := μ) hS (r := Quotient.out) Quotient.out_eq' hF
    fun s hs ↦ hF_inv s (hS hs)
  simp only [hq, tsum_fintype, Finset.sum_const] at h
  refine ⟨fun h_int ↦ ?_, fun h_int ↦ (h (.inl ?_)).2.2.1⟩
  · have h₁ := (h (.inr h_int)).2.1
    simp only [← Nat.cast_smul_eq_nsmul ℝ] at h₁
    exact (integrable_smul_iff (by simp) F).1 h₁
  · simp only [nsmul_eq_mul]
    rw [lintegral_const_mul _ hF.eNorm]
    exact ENNReal.mul_lt_top (by simp) h_int.hasFiniteIntegral

/-- **Finite covers.** For discrete subgroups `S ⊂ Γ` and a measurable left `Γ`-invariant function
`F`, `∫_{S\G} F = [Γ : S] ∫_{Γ\G} F`. If the index is infinite, both sides are zero, by the
conventions for `Subgroup.relIndex` and for integrals of functions that are not integrable. -/
theorem integral_cutoffMeasure_eq_relIndex_smul (hS : S ≤ Γ) {F : G → E} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ Γ, ∀ x, F (γ * x) = F x) :
    ∫ x, F x ∂S.cutoffMeasure μ = S.relIndex Γ • ∫ x, F x ∂Γ.cutoffMeasure μ := by
  by_cases hF_int : Integrable F (S.cutoffMeasure μ)
  · rw [← (integral_tsum_quotient_eq_integral (μ := μ) hS
      (r := Quotient.out) Quotient.out_eq' hF (fun s hs ↦ hF_inv s (hS hs)) (.inr hF_int)).2.2.2]
    simp only [hF_inv _ (Γ.inv_mem (Subtype.property _)), tsum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      integral_smul, relIndex, index_eq_card]
  rw [integral_undef hF_int]
  rcases eq_or_ne (S.relIndex Γ) 0 with h | h
  · rw [h, zero_smul]
  · have : S.IsFiniteRelIndex Γ := ⟨h⟩
    rw [integral_undef ((integrable_cutoffMeasure_iff_of_isFiniteRelIndex hS hF hF_inv).not.1
      hF_int), smul_zero]

end Subgroup

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- **Unfolding over an orbit of an embedded group.** Let `φ : Γ → G` be an injective homomorphism
with discrete image, let `Γ` act on `Y`, and let `y ∈ Y`. Let `k_y` be measurable, and let
`k_{γ • y} (φ(γ) x) = k_y (x)`. If the sum of `‖k_z‖` over the orbit of `y` has finite integral over
`φ(Γ) \ G`, or `k_y` is integrable over `φ(Γ_y) \ G` for the stabiliser `Γ_y` of `y`, then both
hold, the sum of the `k_z` over the orbit is integrable over `φ(Γ) \ G`, and
`∫_{φ(Γ)\G} ∑_{z ∈ Γ y} k_z = ∫_{φ(Γ_y)\G} k_y`. -/
theorem MonoidHom.integral_tsum_orbit_eq_integral_map_stabilizer {Γ : Type*} [Group Γ]
    [MulAction Γ Y] (φ : Γ →* G) (hφ : Function.Injective φ) [DiscreteTopology φ.range]
    {k : Y → G → E} {y : Y} (hk : Measurable (k y))
    (hk_inv : ∀ (γ : Γ) x, k (γ • y) (φ γ * x) = k y x)
    (h_fin : ∫⁻ x, ∑' z : orbit Γ y, ‖k z x‖ₑ ∂φ.range.cutoffMeasure μ < ∞ ∨
      Integrable (k y) (((stabilizer Γ y).map φ).cutoffMeasure μ)) :
    ∫⁻ x, ∑' z : orbit Γ y, ‖k z x‖ₑ ∂φ.range.cutoffMeasure μ < ∞ ∧
      Integrable (fun x ↦ ∑' z : orbit Γ y, k z x) (φ.range.cutoffMeasure μ) ∧
      Integrable (k y) (((stabilizer Γ y).map φ).cutoffMeasure μ) ∧
      ∫ x, ∑' z : orbit Γ y, k z x ∂φ.range.cutoffMeasure μ =
        ∫ x, k y x ∂((stabilizer Γ y).map φ).cutoffMeasure μ := by
  -- The image of `φ` acts on `Y` through the inverse of `φ`.
  let e : Γ ≃* φ.range := MonoidHom.ofInjective hφ
  let : MulAction φ.range Y := MulAction.compHom Y e.symm.toMonoidHom
  have he (γ : Γ) : (e γ : G) = φ γ := MonoidHom.ofInjective_apply hφ
  have h_smul (γ : Γ) (z : Y) : e γ • z = γ • z := by
    rw [MulAction.compHom_smul_def, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      e.symm_apply_apply]
  have h_orbit : orbit φ.range y = orbit Γ y := by
    ext z
    simp only [mem_orbit_iff, e.surjective.exists, h_smul]
  have h_stab : (stabilizer φ.range y).map φ.range.subtype = (stabilizer Γ y).map φ := by
    ext x
    simp only [Subgroup.mem_map, e.surjective.exists, mem_stabilizer_iff, h_smul,
      Subgroup.subtype_apply, he]
  have h := Subgroup.integral_tsum_orbit_eq_integral_stabilizer (Γ := φ.range) (μ := μ) (y := y)
    hk (e.surjective.forall.2 fun γ x ↦ by rw [h_smul, he, hk_inv])
  rw [h_orbit, h_stab] at h
  exact h h_fin
