/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Conjugation
public import TauCeti.Geometry.Lie.Subgroup.TangentFrame

/-!
# The exponential map on a subgroup tangent space

Let `ρ` be an injective representation of a group `G` in the units of a
finite-dimensional real normed algebra. The exponential maps tangent vectors
of a subgroup `H` to elements of `H`. It is continuous if `ρ` is a topological
embedding. If `ρ` is a closed embedding and `H` is closed, the exponential
maps each neighborhood of zero to a neighborhood of the identity in `H`.
In these local coordinates, conjugation by an element of the normalizer is linear.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
  groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  Lemmas 9.4–9.5 and Proposition 9.6, pp. 383–385. The conjugation identity
  gives the linear action used to compute the expansion factor for Haar measure.
-/

public section

open Set Filter TopologicalSpace NormedSpace
open scoped Topology

open TauCeti

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E G : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [Group G] {ρ : G →* Eˣ} {s : G} {H : Subgroup G}

local instance finiteDimensionalCompleteSpaceLinearChart : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- The exponential in an injective representation lifts each tangent vector to
an element of the subgroup. -/
noncomputable def tangentExp (H : Subgroup G) (hρ : Function.Injective ρ)
    (v : linearTangent ρ H) : H :=
  ⟨linearExp ρ v, linearExp_mem hρ v.property⟩

section

variable (hρ : Function.Injective ρ)

@[simp] theorem coe_tangentExp (v : linearTangent ρ H) :
    (H.tangentExp hρ v : G) = linearExp ρ v := (rfl)

theorem map_tangentExp (v : linearTangent ρ H) :
    ρ (H.tangentExp hρ v) = TauCeti.expUnit (v : E) :=
  map_linearExp hρ v.property

@[simp] theorem tangentExp_zero : H.tangentExp hρ 0 = 1 := by
  apply Subtype.ext
  rw [coe_tangentExp, Submodule.coe_zero, linearExp_zero hρ, Subgroup.coe_one]

@[simp] theorem tangentExp_neg (v : linearTangent ρ H) :
    H.tangentExp hρ (-v) = (H.tangentExp hρ v)⁻¹ := by
  apply Subtype.ext
  apply hρ
  rw [map_tangentExp, Submodule.coe_neg, Subgroup.coe_inv, map_inv, map_tangentExp,
    TauCeti.expUnit_neg]

/-- The subgroup exponential takes sums of commuting vectors to products. -/
theorem tangentExp_add_of_commute {v w : linearTangent ρ H} (h : Commute (v : E) w) :
    H.tangentExp hρ (v + w) = H.tangentExp hρ v * H.tangentExp hρ w := by
  apply Subtype.ext
  apply hρ
  rw [map_tangentExp, Submodule.coe_add, Subgroup.coe_mul, map_mul, map_tangentExp,
    map_tangentExp, TauCeti.expUnit_add_of_commute h]

/-- Each tangent vector gives a one-parameter subgroup. -/
theorem tangentExp_add_smul (v : linearTangent ρ H) (s t : ℝ) :
    H.tangentExp hρ ((s + t) • v) = H.tangentExp hρ (s • v) * H.tangentExp hρ (t • v) := by
  rw [add_smul]
  apply tangentExp_add_of_commute
  exact ((Commute.refl (v : E)).smul_left s).smul_right t

end

/-- The action of a normalizer element on the tangent space of the subgroup. -/
noncomputable def linearTangentConj (ρ : G →* Eˣ) (hn : s ∈ Subgroup.normalizer (H : Set G)) :
    linearTangent ρ H ≃ₗ[ℝ] linearTangent ρ H :=
  let e := LinearEquiv.ofEq _ _ (linearTangent_def ρ H)
  let a := linearLieSubalgebraAd (le_normalizer_map ρ (mem_map.mpr ⟨s, hn, rfl⟩))
  e.trans (a.toLinearEquiv.trans e.symm)

/-- In the ambient algebra the tangent action is conjugation by the image of `s`. -/
@[simp] theorem coe_linearTangentConj_apply (hn : s ∈ Subgroup.normalizer (H : Set G))
    (x : linearTangent ρ H) :
    (linearTangentConj ρ hn x : E) = (ρ s).val * x.val * ↑((ρ s)⁻¹) := by
  simp only [linearTangentConj, LinearEquiv.trans_apply, LinearEquiv.ofEq_symm,
    LieEquiv.coe_toLinearEquiv]
  -- Both transports along `linearTangent_def` leave the value in `E` unchanged.
  let z : (H.map ρ).linearLieSubalgebra :=
    ⟨x, mem_linearTangent_iff_mem_linearLieSubalgebra.mp x.property⟩
  exact linearLieSubalgebraAd_apply (le_normalizer_map ρ (mem_map.mpr ⟨s, hn, rfl⟩)) z

/-- The inverse tangent action is conjugation by the inverse of the image of `s`. -/
@[simp] theorem coe_linearTangentConj_symm_apply (hn : s ∈ Subgroup.normalizer (H : Set G))
    (x : linearTangent ρ H) :
    ((linearTangentConj ρ hn).symm x : E) = ↑((ρ s)⁻¹) * x.val * (ρ s).val := by
  obtain ⟨y, rfl⟩ := (linearTangentConj ρ hn).surjective x
  rw [LinearEquiv.symm_apply_apply, coe_linearTangentConj_apply, ← mul_assoc, ← mul_assoc,
    Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]

/-- The subgroup exponential intertwines the tangent action and conjugation in the subgroup. -/
theorem semiconj_tangentExp (hρ : Function.Injective ρ)
    (hn : s ∈ Subgroup.normalizer (H : Set G)) :
    Function.Semiconj (H.tangentExp hρ) (linearTangentConj ρ hn)
      (H.normalizerMonoidHom ⟨s, hn⟩) := by
  intro x
  apply Subtype.ext
  apply hρ
  rw [map_tangentExp, Subgroup.normalizerMonoidHom_apply_apply_coe,
    map_mul, map_mul, map_inv, map_tangentExp, coe_linearTangentConj_apply]
  exact TauCeti.expUnit_units_conj (ρ s) (x : E)

variable [TopologicalSpace G]

/-- For a topological embedding `ρ`, the subgroup exponential is continuous. -/
theorem continuous_tangentExp (H : Subgroup G) (hρ : Topology.IsEmbedding ρ) :
    Continuous (H.tangentExp hρ.injective) := by
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff, hρ.continuous_iff]
  simp only [Function.comp_def, map_tangentExp]
  exact TauCeti.continuous_expUnit.comp continuous_subtypeVal

/-- For a closed embedding and a closed subgroup, the subgroup exponential maps
the neighborhood filter at zero to the neighborhood filter at the identity. -/
theorem map_tangentExp_nhds_zero (hρ : Topology.IsClosedEmbedding ρ)
    (hc : IsClosed (H : Set G)) : Filter.map (H.tangentExp hρ.injective) (𝓝 0) = 𝓝 1 := by
  apply le_antisymm
  · change Tendsto (H.tangentExp hρ.injective) (𝓝 0) (𝓝 1)
    simpa only [tangentExp_zero] using (H.continuous_tangentExp hρ.isEmbedding).tendsto 0
  intro U hU
  obtain ⟨B, P, hB⟩ := TauCeti.exists_isTangentFrame (ρ := ρ) hc rfl
  let F := B.codRestrict (linearTangent ρ H) hB.mem
  have hF : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [map_zero] using F.continuous.tendsto 0
  have hV : F ⁻¹' (H.tangentExp hρ.injective ⁻¹' U) ∈ 𝓝 0 := hF (Filter.mem_map.mp hU)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  apply Filter.mem_of_superset (hB.image_mem_nhds_one hρ hr)
  rintro _ ⟨z, hz, rfl⟩
  have he : H.tangentExp hρ.injective (F z) =
      ⟨linearExp ρ (B z), hB.linearExp_mem hρ.injective z⟩ :=
    Subtype.ext (H.coe_tangentExp hρ.injective (F z))
  exact (congrArg (· ∈ U) he).mp (hsub hz)

/-- For a closed embedding `ρ` and a closed subgroup `H`, the image of the
subgroup exponential contains a neighborhood of the identity in `H`. -/
theorem range_tangentExp_mem_nhds_one (hρ : Topology.IsClosedEmbedding ρ)
    (hc : IsClosed (H : Set G)) : range (H.tangentExp hρ.injective) ∈ 𝓝 (1 : H) := by
  rw [← map_tangentExp_nhds_zero hρ hc]
  exact Filter.range_mem_map

end Subgroup
