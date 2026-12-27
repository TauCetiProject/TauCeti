/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Discrete
public import TauCeti.Geometry.Lie.FundamentalVectorField.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Subgroup.Immersed.IrrationalLine
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Manifold.LieAlgebroid.AnchorDistribution
public import TauCeti.Geometry.Manifold.LieAlgebroid.Orbit.Transformation
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Connected.TypeTags

/-!
# Checks: orbits of transformation Lie algebroids

The orbits of the transformation Lie algebroid `M ⋉ Lie(G)` of a smooth action of a Lie group `G`
on `M` are the orbits of the identity component of `G`
(`TauCeti.LieAlgebroid.orbit_ofMulAction`). This file works out three examples.

* **`ℤ/2` acting on `ℝ` by negation.** The group `ℤˣ = {±1}` is discrete, so its Lie algebra is
  zero and the anchor of the transformation algebroid vanishes
  (`TauCeti.Examples.SignAction.anchor_ofMulAction`). The orbits of the algebroid are points
  (`TauCeti.Examples.SignAction.orbit_ofMulAction`), while the orbit of `x` under the group is
  `{x, -x}` (`TauCeti.Examples.SignAction.orbit_units`). So for `x ≠ 0` an orbit of the group is
  not an orbit of the algebroid but the union of two of them
  (`TauCeti.Examples.SignAction.orbit_ofMulAction_ne_orbit_units`).
* **The irrational flow on the torus.** The real line acts on the torus `T² = (ℝ/ℤ)²` by
  `t • p = (t, θ t) + p` (`TauCeti.Examples.IrrationalFlow.smul_def`). As `ℝ` is connected, the
  orbit of `p` under the algebroid is the line `{(t, θ t) + p | t ∈ ℝ}`
  (`TauCeti.Examples.IrrationalFlow.orbit_ofMulAction`). For irrational `θ` it is injectively
  parametrized (`TauCeti.Examples.IrrationalFlow.injective_smul_const`), and it is dense
  (`TauCeti.Examples.IrrationalFlow.dense_orbit_ofMulAction`) but not closed
  (`TauCeti.Examples.IrrationalFlow.not_isClosed_orbit_ofMulAction`), so the parametrization is not
  an embedding (`TauCeti.Examples.IrrationalFlow.not_isEmbedding_smul_const_of_irrational`): the
  subspace topology of `T²` is not the topology of the line. (For rational `θ` the line closes
  up, so no slope gives an embedding: `TauCeti.Examples.IrrationalFlow.not_isEmbedding_smul_const`.)
  The intrinsic topology of the orbits, which is that of the line, is not treated here.
* **The rotations of `ℝ³`.** The orbits of the transformation algebroid of `SO(3)` acting on `ℝ³`
  are the spheres about the origin (`TauCeti.Examples.Rotation.orbit_ofMulAction`). The kernel of
  the anchor is the isotropy algebra of the rotations
  (`TauCeti.Examples.Rotation.isotropy_ofMulAction`). So the anchor has rank `2` away from the
  origin (`TauCeti.Examples.Rotation.finrank_anchorDistribution`) and rank `0` at it
  (`TauCeti.Examples.Rotation.finrank_anchorDistribution_zero`), and its rank is constant on no
  neighbourhood of the origin (`TauCeti.Examples.Rotation.exists_finrank_anchorDistribution_ne`):
  the Frobenius theorem for distributions of constant rank does not describe these orbits near
  `0`.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Section 4.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Example 4.20
  (the irrational line in the torus).
-/

public section

noncomputable section

open Function Manifold Module Set Topology
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Examples

/-! ### `ℤ/2` acting on `ℝ` by negation -/

namespace SignAction

attribute [local instance] ChartedSpace.ofDiscreteTopology lieGroup_of_discreteTopology

/-- `ℤˣ = {±1}` acts on `ℝ` by `ℝ`-linear maps, which are smooth. -/
theorem contMDiffConstSMul : ContMDiffConstSMul 𝓘(ℝ, ℝ) ∞ ℤˣ ℝ :=
  ⟨fun u ↦ by
    have h : (fun x : ℝ ↦ u • x) = fun x ↦ ((u : ℤ) : ℝ) * x := by
      funext x
      rw [Units.smul_def, zsmul_eq_mul]
    rw [h]
    exact (contDiff_const.mul contDiff_id).contMDiff⟩

attribute [local instance] contMDiffConstSMul

/-- **`ℤˣ` acts smoothly on `ℝ`**, as a discrete group acting by smooth maps, for the constant
charts of `ℤˣ` over the zero space `Fin 0 → ℝ`. -/
theorem contMDiffSMul : ContMDiffSMul 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) ∞ ℤˣ ℝ :=
  contMDiffSMul_of_discreteTopology

attribute [local instance] contMDiffSMul

/-- **The transformation algebroid of `ℤˣ` acting on `ℝ` has zero anchor**: the Lie algebra of
the discrete group `ℤˣ` is zero. -/
theorem anchor_ofMulAction :
    (LieAlgebroid.ofMulAction 𝓘(ℝ, Fin 0 → ℝ) ℤˣ 𝓘(ℝ, ℝ) ℝ).anchor = 0 := by
  have := subsingleton_groupLieAlgebra_of_discreteTopology (𝕜 := ℝ) (E := Fin 0 → ℝ) (G := ℤˣ)
  ext x ξ
  rw [Subsingleton.elim ξ 0, map_zero, map_zero]

/-- **The orbits of the transformation algebroid of `ℤˣ` acting on `ℝ` are points.** -/
theorem orbit_ofMulAction (x : ℝ) :
    (LieAlgebroid.ofMulAction 𝓘(ℝ, Fin 0 → ℝ) ℤˣ 𝓘(ℝ, ℝ) ℝ).orbit x = {x} :=
  LieAlgebroid.orbit_ofMulAction_of_totallyDisconnectedSpace x

/-- **The orbit of `x` under `ℤˣ` acting on `ℝ` is `{x, -x}`.** -/
theorem orbit_units (x : ℝ) : MulAction.orbit ℤˣ x = {x, -x} := by
  ext y
  simp only [MulAction.mem_orbit_iff, mem_insert_iff, mem_singleton_iff, Units.smul_def]
  constructor
  · rintro ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

/-- **An orbit of the group is not an orbit of its transformation algebroid**: for `x ≠ 0` the
orbit `{x, -x}` of `x` under `ℤˣ` is strictly larger than its orbit `{x}` under the algebroid. -/
theorem orbit_ofMulAction_ne_orbit_units {x : ℝ} (hx : x ≠ 0) :
    (LieAlgebroid.ofMulAction 𝓘(ℝ, Fin 0 → ℝ) ℤˣ 𝓘(ℝ, ℝ) ℝ).orbit x ≠ MulAction.orbit ℤˣ x := by
  rw [orbit_ofMulAction, orbit_units]
  intro h
  have hx' : -x ∈ ({x} : Set ℝ) := h ▸ mem_insert_of_mem x rfl
  exact hx (neg_eq_self.1 (mem_singleton_iff.1 hx'))

end SignAction

/-! ### The irrational flow on the torus -/

namespace IrrationalFlow

open Lie.IrrationalLine

/-- The circle `ℝ/ℤ`. -/
local notation "C" => AddCircle (1 : ℝ)

/-- The torus `(ℝ/ℤ)²`. -/
local notation "T²" => C × C

/-- The real line acting on the torus `(ℝ/ℤ)²` along the lines of slope `θ`: a copy of the
multiplicative group of `ℝ`, which carries the slope `θ` so that the action can be an instance. -/
def Flow (_θ : ℝ) : Type := Multiplicative ℝ

variable {θ : ℝ}

instance : TopologicalSpace (Flow θ) := inferInstanceAs (TopologicalSpace (Multiplicative ℝ))
instance : Group (Flow θ) := inferInstanceAs (Group (Multiplicative ℝ))
instance : ChartedSpace ℝ (Flow θ) := inferInstanceAs (ChartedSpace ℝ (Multiplicative ℝ))
instance : LieGroup 𝓘(ℝ) ∞ (Flow θ) := inferInstanceAs (LieGroup 𝓘(ℝ) ∞ (Multiplicative ℝ))
instance : PreconnectedSpace (Flow θ) := inferInstanceAs (PreconnectedSpace (Multiplicative ℝ))

/-- The multiplicative group of `ℝ` is the flow group. -/
def mulEquiv (θ : ℝ) : Multiplicative ℝ ≃* Flow θ := MulEquiv.refl _

/-- The time `t ∈ ℝ` as an element of the flow group. -/
def time (θ : ℝ) (t : ℝ) : Flow θ := mulEquiv θ (Multiplicative.ofAdd t)

/-- The real time of an element of the flow group. -/
def toTime (t : Flow θ) : ℝ := ((mulEquiv θ).symm t).toAdd

@[simp]
theorem toTime_time (t : ℝ) : toTime (time θ t) = t := by
  rw [toTime, time, MulEquiv.symm_apply_apply, toAdd_ofAdd]

@[simp]
theorem time_toTime (t : Flow θ) : time θ (toTime t) = t := by
  rw [toTime, time, ofAdd_toAdd, MulEquiv.apply_symm_apply]

/-- The flow group maps onto the line of slope `θ` in the torus, `t ↦ (t, θ t)`. -/
def lineHom (θ : ℝ) : Flow θ →* Multiplicative T² :=
  (hom θ).toMultiplicative.comp (mulEquiv θ).symm.toMonoidHom

theorem lineHom_apply (t : Flow θ) : lineHom θ t = Multiplicative.ofAdd (hom θ (toTime t)) :=
  (rfl)

/-- The flow by `t` moves the torus along the line of slope `θ`: `t • p = (t, θ t) + p`. -/
instance : MulAction (Flow θ) T² := MulAction.compHom T² (lineHom θ)

theorem smul_def (t : Flow θ) (p : T²) : t • p = hom θ (toTime t) + p := by
  rw [MulAction.compHom_smul_def, lineHom_apply, ofAdd_smul, vadd_eq_add]

@[simp]
theorem time_smul (t : ℝ) (p : T²) : time θ t • p = hom θ t + p := by
  rw [smul_def, toTime_time]

/-- **The flow along the lines of slope `θ` is smooth.** -/
instance : ContMDiffSMul 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (Flow θ) T² where
  contMDiff_smul := by
    have h : (fun q : Flow θ × T² ↦ q.1 • q.2) =
        (fun q : T² × T² ↦ q.1 + q.2) ∘ fun q ↦ (hom θ (toTime q.1), q.2) := by
      funext q
      rw [comp_apply, smul_def]
    -- The real time is the identity map of `ℝ`, read through the type tag.
    have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (toTime : Flow θ → ℝ) := contMDiff_id
    rw [h]
    exact (contMDiff_add (I := 𝓘(ℝ).prod 𝓘(ℝ)) (n := ∞) (G := T²)).comp
      (((isImmersion_hom θ).contMDiff.comp (ht.comp contMDiff_fst)).prodMk contMDiff_snd)

/-- **The orbits of the irrational flow are lines.** The orbit of `p` under the transformation
algebroid of the flow is the line `{(t, θ t) + p | t ∈ ℝ}`. -/
theorem orbit_ofMulAction (p : T²) :
    (LieAlgebroid.ofMulAction 𝓘(ℝ) (Flow θ) (𝓘(ℝ).prod 𝓘(ℝ)) T²).orbit p =
      range fun t ↦ hom θ t + p := by
  rw [LieAlgebroid.orbit_ofMulAction_of_preconnectedSpace]
  ext q
  rw [MulAction.mem_orbit_iff, mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨toTime t, by rw [← ht, smul_def]⟩,
    fun ⟨t, ht⟩ ↦ ⟨time θ t, by rw [time_smul, ht]⟩⟩

/-- For irrational slope, the orbit `t ↦ (t, θ t) + p` is injectively parametrized. -/
theorem injective_smul_const (hθ : Irrational θ) (p : T²) : Injective fun t ↦ hom θ t + p :=
  fun _ _ h ↦ hom_injective hθ (add_right_cancel h)

/-- The line through `p` is the translate by `p` of the line through `0`. -/
theorem range_add_const (p : T²) :
    (range fun t ↦ hom θ t + p) = Homeomorph.addRight p '' range (hom θ) := by
  rw [← range_comp, Homeomorph.coe_addRight, comp_def]

/-- **The orbits of the irrational flow are dense in the torus.** -/
theorem dense_orbit_ofMulAction (hθ : Irrational θ) (p : T²) :
    Dense ((LieAlgebroid.ofMulAction 𝓘(ℝ) (Flow θ) (𝓘(ℝ).prod 𝓘(ℝ)) T²).orbit p) := by
  rw [orbit_ofMulAction, range_add_const]
  exact (Homeomorph.addRight p).isDenseEmbedding.dense_image.2 (denseRange_hom hθ)

/-- **The orbits of the irrational flow are not closed in the torus.** -/
theorem not_isClosed_orbit_ofMulAction (hθ : Irrational θ) (p : T²) :
    ¬ IsClosed ((LieAlgebroid.ofMulAction 𝓘(ℝ) (Flow θ) (𝓘(ℝ).prod 𝓘(ℝ)) T²).orbit p) := by
  rw [orbit_ofMulAction, range_add_const, Homeomorph.isClosed_image]
  exact not_isClosed_range_hom hθ

/-- **The orbits of the irrational flow are not embedded.** For irrational `θ`, the injective
parametrization `t ↦ (t, θ t) + p` of an orbit is not an embedding: the subspace topology of the
torus on the orbit is not the topology of the real line. Otherwise the subgroup `{(t, θ t)}` of the
torus would be locally compact, hence closed. -/
theorem not_isEmbedding_smul_const_of_irrational (hθ : Irrational θ) (p : T²) :
    ¬ IsEmbedding fun t ↦ hom θ t + p := by
  intro h
  have he : IsEmbedding (hom θ) := by
    have h' := (Homeomorph.addRight (-p)).isEmbedding.comp h
    convert h' using 1
    funext t
    simp only [comp_apply, Homeomorph.coe_addRight, add_neg_cancel_right]
  -- The range of `hom θ` is homeomorphic to `ℝ`, hence locally compact, hence closed.
  have : WeaklyLocallyCompactSpace (hom θ).range :=
    (he.toHomeomorph.trans (Homeomorph.setCongr (AddMonoidHom.coe_range _).symm)).symm
      |>.isClosedEmbedding.weaklyLocallyCompactSpace
  apply not_isClosed_range_hom hθ
  rw [← AddMonoidHom.coe_range]
  exact (hom θ).range.isClosed_of_weaklyLocallyCompactSpace

/-- **No parametrized line in the torus is embedded.** The map `t ↦ (t, θ t) + p` is not an
embedding for any slope `θ`: for irrational `θ` by
`TauCeti.Examples.IrrationalFlow.not_isEmbedding_smul_const_of_irrational`, and for rational
`θ = a / b` because the line closes up, `(b, θ b) = (b, a) = 0` in the torus, so the map is not
injective. -/
theorem not_isEmbedding_smul_const (p : T²) : ¬ IsEmbedding fun t ↦ hom θ t + p := by
  by_cases hθ : Irrational θ
  · exact not_isEmbedding_smul_const_of_irrational hθ p
  intro h
  obtain ⟨q, rfl⟩ : θ ∈ range ((↑) : ℚ → ℝ) := not_not.1 hθ
  have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h0 : hom (q : ℝ) q.den = 0 := by
    rw [hom_apply, hq, Prod.mk_eq_zero, AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
    exact ⟨⟨q.den, by simp⟩, ⟨q.num, by simp⟩⟩
  have hden : (q.den : ℝ) = 0 := h.injective (by rw [h0, map_zero])
  exact q.den_ne_zero (by exact_mod_cast hden)

end IrrationalFlow

/-! ### The rotations of `ℝ³` -/

namespace Rotation

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model of the rotation group `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The transformation algebroid of the rotations of `ℝ³`. -/
local notation "𝒜" => LieAlgebroid.ofMulAction I₃ SO₃ 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)

/-- **The orbits of the rotations of `ℝ³` are the spheres about the origin.** The orbit of `m`
under the transformation algebroid of `SO(3)` is the sphere `{v | v ⬝ᵥ v = m ⬝ᵥ m}`; for `m = 0`
it is the origin. -/
theorem orbit_ofMulAction (m : Fin 3 → ℝ) : (𝒜).orbit m = {v | v ⬝ᵥ v = m ⬝ᵥ m} := by
  rw [LieAlgebroid.orbit_ofMulAction_of_preconnectedSpace]
  ext v
  rw [MulAction.mem_orbit_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩
    rw [Submonoid.smul_def, Matrix.smul_eq_mulVec]
    exact Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.1 g.property.1 m m
  · intro h
    obtain ⟨g, hg, hgm⟩ := Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq (by simp) h.symm
    exact ⟨⟨g, hg⟩, by rw [Submonoid.smul_def, Matrix.smul_eq_mulVec]; exact hgm⟩

/-- The isotropy of the transformation algebroid of the rotations at `m` is the isotropy algebra
of the rotations at `m`, the Lie algebra of the rotations about the axis through `m`. -/
theorem isotropy_ofMulAction (m : Fin 3 → ℝ) :
    (𝒜).isotropy m = ((InfinitesimalAction.fundamental I₃ SO₃ 𝓘(ℝ, Fin 3 → ℝ)
      (Fin 3 → ℝ)).isotropy m).toSubmodule := by
  ext ξ
  rw [LieAlgebroid.mem_isotropy_iff, LieAlgebroid.ofMulAction_anchor_apply, neg_eq_zero,
    LieSubalgebra.mem_toSubmodule, InfinitesimalAction.mem_isotropy_iff,
    InfinitesimalAction.fundamental_apply]

/-- The ranks of the anchor and of the isotropy of the rotations at `m` add up to `3`, the
dimension of `SO(3)`. -/
theorem finrank_anchorDistribution_add_finrank_isotropy (m : Fin 3 → ℝ) :
    finrank ℝ ((𝒜).anchorDistribution m) + finrank ℝ ((InfinitesimalAction.fundamental I₃ SO₃
      𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).isotropy m) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker ((𝒜).anchor m).toLinearMap
  rw [← LieAlgebroid.anchorDistribution_def, ← LieAlgebroid.isotropy_def,
    isotropy_ofMulAction] at h
  exact h.trans finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three

/-- **Away from the origin the anchor of the rotations has rank `2`**, the dimension of the
spheres. -/
theorem finrank_anchorDistribution {m : Fin 3 → ℝ} (hm : m ≠ 0) :
    finrank ℝ ((𝒜).anchorDistribution m) = 2 := by
  have h := finrank_anchorDistribution_add_finrank_isotropy m
  rw [finrank_isotropy_fundamental_specialOrthogonalGroup_fin_three hm] at h
  omega

/-- **At the origin the anchor of the rotations has rank `0`.** -/
theorem finrank_anchorDistribution_zero : finrank ℝ ((𝒜).anchorDistribution 0) = 0 := by
  -- Every infinitesimal rotation vanishes at the origin.
  rw [Submodule.finrank_eq_zero, LieAlgebroid.anchorDistribution_def, LinearMap.range_eq_bot]
  ext ξ
  rw [ContinuousLinearMap.coe_coe, LieAlgebroid.ofMulAction_anchor_apply,
    fundamentalVectorField_specialOrthogonalGroup, Matrix.mulVec_zero, LinearMap.zero_apply]
  exact neg_zero

/-- **The rank of the anchor of the rotations is constant on no neighbourhood of the origin.** -/
theorem exists_finrank_anchorDistribution_ne {U : Set (Fin 3 → ℝ)} (hU : U ∈ 𝓝 0) :
    ∃ m ∈ U, finrank ℝ ((𝒜).anchorDistribution m) ≠ finrank ℝ ((𝒜).anchorDistribution 0) := by
  obtain ⟨m, hmU, hm⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin :
      U ∩ {0}ᶜ ∈ 𝓝[≠] (0 : Fin 3 → ℝ))
  exact ⟨m, hmU, by rw [finrank_anchorDistribution hm, finrank_anchorDistribution_zero]; simp⟩

end Rotation

end TauCeti.Examples
