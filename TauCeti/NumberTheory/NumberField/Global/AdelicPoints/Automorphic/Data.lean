/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ModerateGrowth
public import TauCeti.Topology.Algebra.Group.Height
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Archimedean
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact

/-!
# Auxiliary choices for automorphic forms

For the affine algebraic group with coordinate Hopf algebra `H` over a
number field `K`, fix an embedding into a general linear group, an integral
model and maximal compact subgroups at infinity.

The height is evaluated on the adelic group after reassembling its coordinates; it is
also a `TauCeti.GroupHeight` (`TauCeti.AdelicPoints.AutomorphicData.groupHeight`).
Changing the embedding changes the height by at most a polynomial in either
direction and hence gives the same moderate growth condition. The height is also a
`TauCeti.GroupHeight` (`TauCeti.AdelicPoints.AutomorphicData.groupHeight`).
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField

namespace TauCeti.AdelicPoints

open PointTopology

universe u
variable (K H : Type u) [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]

/-- Auxiliary choices for automorphic forms on the points of `Spec H`. -/
structure AutomorphicData where
  /-- A closed immersion of `Spec H` into a general linear group over `K`, defining the height. -/
  embedding : GeneralLinear.ClosedImmersion K H
  /-- An integral model, also defining the restricting subgroups at finite places. -/
  integralModel : IntegralModel.SIntegerModel (𝓞 K) K H ∅
  /-- The compact subgroups at infinity. -/
  compactSubgroup : ∀ w, Subgroup (InfiniteLocalPoints K H w)
  /-- Use full maximal compact subgroups, including their components. -/
  maximal_isCompact_compactSubgroup : ∀ w, Maximal (fun U : Subgroup (InfiniteLocalPoints K H w) ↦
    IsCompact (U : Set (InfiniteLocalPoints K H w))) (compactSubgroup w)

variable {K H}

namespace AutomorphicData

/-- If `H` has finite type over `K`, then `Spec H` admits a closed matrix embedding,
an integral model and a maximal compact subgroup at each infinite place. -/
instance [Algebra.FiniteType K H] : Nonempty (AutomorphicData K H) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (GeneralLinear.ClosedImmersion K H))
  obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := 𝓞 K) (K := K) (H := H) ∅
  choose L _ hL using fun w : InfinitePlace K ↦
    exists_le_maximal_isCompact_infiniteLocalPoints (H := H) w (P := ⊥) (by simp)
  exact ⟨e, M, L, hL⟩

/-- Automorphic data exist exactly when `Spec H` is of finite type over `K`. -/
theorem nonempty_iff : Nonempty (AutomorphicData K H) ↔ Algebra.FiniteType K H :=
  ⟨fun ⟨d⟩ ↦ d.integralModel.finiteType, fun _ ↦ inferInstance⟩

variable (d : AutomorphicData K H)

theorem isCompact_compactSubgroup (w : InfinitePlace K) :
    IsCompact (d.compactSubgroup w : Set (InfiniteLocalPoints K H w)) :=
  (d.maximal_isCompact_compactSubgroup w).1

/-- The product `K_∞ = ∏_w K_w` of the chosen maximal compact subgroups. -/
def compactSubgroupAtInfinity : Subgroup (∀ w, InfiniteLocalPoints K H w) :=
  Subgroup.pi Set.univ d.compactSubgroup

theorem compactSubgroupAtInfinity_def :
    d.compactSubgroupAtInfinity = Subgroup.pi Set.univ d.compactSubgroup :=
  (rfl)

@[simp]
theorem mem_compactSubgroupAtInfinity {a : ∀ w, InfiniteLocalPoints K H w} :
    a ∈ d.compactSubgroupAtInfinity ↔ ∀ w, a w ∈ d.compactSubgroup w := by
  simp [compactSubgroupAtInfinity_def, Subgroup.mem_pi]

/-- The subgroup `K_∞` is a maximal compact subgroup of `∏_w G(K_w)`. -/
theorem maximal_isCompact_compactSubgroupAtInfinity :
    Maximal (fun U : Subgroup (∀ w, InfiniteLocalPoints K H w) ↦
      IsCompact (U : Set (∀ w, InfiniteLocalPoints K H w)))
      d.compactSubgroupAtInfinity :=
  Subgroup.maximal_isCompact_pi d.maximal_isCompact_compactSubgroup

theorem isCompact_compactSubgroupAtInfinity :
    IsCompact (d.compactSubgroupAtInfinity : Set (∀ w, InfiniteLocalPoints K H w)) :=
  d.maximal_isCompact_compactSubgroupAtInfinity.1

/-- Evaluate the global height after reassembling the adelic point. -/
def height (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) : ℝ :=
  AdelicPoints.height d.embedding.coord ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm g)

theorem height_def (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) :
    d.height g =
      AdelicPoints.height d.embedding.coord
        ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm g) :=
  (rfl)

@[fun_prop]
theorem continuous_height : Continuous d.height :=
  (AdelicPoints.continuous_height d.embedding.coord).comp
    (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm.continuous

/-- The height has compact sublevel sets on the product of the infinite and finite points. -/
theorem isCompact_setOf_height_le (t : ℝ) : IsCompact {g | d.height g ≤ t} :=
  (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm.toHomeomorph.isCompact_preimage.mpr
    (AdelicPoints.isCompact_setOf_height_le d.embedding.surjective t)

@[simp]
theorem height_infinitePlacesFiniteContinuousMulEquiv (x : AdelicPoints (𝓞 K) K H) :
    d.height (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x) =
      AdelicPoints.height d.embedding.coord x := by
  rw [height, ContinuousMulEquiv.symm_apply_apply]

variable (g h : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)

theorem one_le_height : 1 ≤ d.height g :=
  AdelicPoints.one_le_height d.embedding.coord _

@[simp]
theorem height_inv : d.height g⁻¹ = d.height g := by
  rw [height_def, map_inv, AdelicPoints.height_inv, height_def]

theorem height_mul_le : d.height (g * h) ≤ d.height g * d.height h := by
  rw [height, map_mul]
  exact AdelicPoints.height_mul_le d.embedding.coord _ _

/-- The height of the infinite component of a point is at most the height of the point. -/
theorem height_mk_one_le (x : ∀ w, InfiniteLocalPoints K H w) (u : FiniteAdelicPoints (𝓞 K) K H) :
    d.height (x, 1) ≤ d.height (x, u) := by
  refine AdelicPoints.height_le_of_finiteProjection_eq_one _
    (WithConv.ofConv_injective (AlgHom.ext fun a ↦ funext fun w ↦ ?_)) (by simp)
  have h (u) : ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm (x, u) a).1 w = x w a := by
    rw [← infinitePlaceProjection_apply_apply,
      infinitePlaceProjection_infinitePlacesFiniteContinuousMulEquiv_symm]
  rw [infiniteProjection_apply_apply, infiniteProjection_apply_apply, h, h]

/-- The height of the data as a height on the topological group `∏_w G(K_w) × G(𝔸_{K,f})`. -/
def groupHeight :
    GroupHeight ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) where
  toFun := d.height
  continuous' := d.continuous_height
  one_le' := d.one_le_height
  exists_mul_le' := ⟨1, fun x y ↦ by simpa using d.height_mul_le x y⟩
  exists_inv_le' := ⟨1, 1, fun x ↦ by simp⟩

@[simp]
theorem coe_groupHeight : ⇑d.groupHeight = d.height :=
  (rfl)

/-- The height from any other matrix embedding is bounded by a polynomial in the first. -/
theorem hasModerateGrowth_height (d' : AutomorphicData K H) :
    HasModerateGrowth d.height d'.height := by
  have h₀ x := zero_le_one.trans (d.one_le_height x)
  exact (AdelicPoints.hasModerateGrowth_height d.embedding.surjective d'.embedding.coord).comp
    (φ := (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm) (HasModerateGrowth.height h₀) h₀

/-- Moderate growth is independent of the choices made for the adelic group. -/
theorem hasModerateGrowth_height_change (d' : AutomorphicData K H) {V : Type*} [Norm V]
    (f : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H → V) :
    HasModerateGrowth d.height f ↔ HasModerateGrowth d'.height f :=
  HasModerateGrowth.height_change (fun x ↦ zero_le_one.trans (d.one_le_height x))
    (fun x ↦ zero_le_one.trans (d'.one_le_height x)) (d'.hasModerateGrowth_height d)
    (d.hasModerateGrowth_height d')

/-- Moderate growth in product coordinates is moderate growth on `G(𝔸_K)` for the height of the
closed immersion. -/
theorem hasModerateGrowth_comp_infinitePlacesFiniteContinuousMulEquiv_iff {V : Type*} [Norm V]
    {f : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H → V} :
    HasModerateGrowth (AdelicPoints.height d.embedding.coord)
        (fun x ↦ f (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x)) ↔
      HasModerateGrowth d.height f := by
  simpa only [Function.comp_def, height_infinitePlacesFiniteContinuousMulEquiv] using
    HasModerateGrowth.comp_surjective_iff (H := d.height) (f := f)
      (EquivLike.surjective (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H))

/-- The maximal compact subgroups `K_w` of the groups `G(K_w)` can be chosen to contain given
compact subgroups `U_w`, with a given matrix embedding and a given integral model of `G`. For
instance the `U_w` may be the images of maximal compact subgroups under a homomorphism `G' → G`. -/
theorem exists_forall_le_compactSubgroup {U : ∀ w, Subgroup (InfiniteLocalPoints K H w)}
    (hU : ∀ w, IsCompact (U w : Set (InfiniteLocalPoints K H w))) :
    ∃ d₁ : AutomorphicData K H, d₁.embedding = d.embedding ∧ d₁.integralModel = d.integralModel ∧
      ∀ w, U w ≤ d₁.compactSubgroup w := by
  have := d.integralModel.finiteType
  choose L hL hLmax using fun w ↦ exists_le_maximal_isCompact_infiniteLocalPoints w (hU w)
  exact ⟨⟨d.embedding, d.integralModel, L, hLmax⟩, rfl, rfl, hL⟩

/-! ### Homomorphisms of algebraic groups

A homomorphism `G' → G` of affine groups is given by a homomorphism `φ : H → H'` of Hopf algebras.
-/

section Hom

variable {H' : Type u} [CommRing H'] [HopfAlgebra K H']

/-- **Heights under homomorphisms**: the height on `G(𝔸_K)`, pulled back along a homomorphism
`G' → G`, is bounded by a polynomial in the height on `G'(𝔸_K)`. -/
theorem hasModerateGrowth_height_mapDomain (d' : AutomorphicData K H') (φ : H →ₐc[K] H') :
    HasModerateGrowth d'.height fun x ↦
      d.height (fun w ↦ BialgHom.mapDomain φ (x.1 w), BialgHom.mapDomain φ x.2) := by
  refine d'.hasModerateGrowth_comp_infinitePlacesFiniteContinuousMulEquiv_iff.1 ?_
  simp only [← infinitePlacesFiniteContinuousMulEquiv_mapDomain,
    height_infinitePlacesFiniteContinuousMulEquiv]
  refine (AdelicPoints.hasModerateGrowth_height d'.embedding.surjective
    (φ.comp d.embedding.coord)).of_norm_le fun x ↦ ?_
  simp [AdelicPoints.height_def, BialgHom.mapDomain_comp]

end Hom

end AutomorphicData

end TauCeti.AdelicPoints
