/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CenterProjection
public import TauCeti.Geometry.Lie.Adjoint.Compact
public import TauCeti.Geometry.Lie.Adjoint.Module
import TauCeti.Geometry.Lie.Subgroup.Center

/-!
# The projection onto the centre of the Lie algebra of a compact Lie group

Let `G` be a compact finite-dimensional real Lie group, possibly disconnected, with Lie algebra
`𝔤`, the tangent space at the identity. The centre `𝔷` of `𝔤` and the derived algebra `[𝔤, 𝔤]`
complement one another, `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`
(`TauCeti.Lie.isCompl_center_derivedSeries_one_groupLieAlgebra`). This file specializes the
projection `LieAlgebra.centerProjection` of a Lie algebra onto its centre along its derived
algebra to the continuous linear map

`p_𝔷 : 𝔤 → 𝔤`

(`TauCeti.Lie.centerProjection`). It vanishes on brackets and its values are central, so
`p_𝔷 ⁅X, Y⁆ = 0` and `⁅X, p_𝔷 Y⁆ = 0`.

The adjoint action `Ad(g)` of every `g ∈ G` is a Lie algebra automorphism of `𝔤`, so it preserves
both the centre and the derived algebra, and hence commutes with the projection:

`p_𝔷 (Ad(g) X) = Ad(g) (p_𝔷 X)`

(`TauCeti.Lie.centerProjection_adjointContinuousLinearMap`). This holds for every element of `G`,
not only for the identity component. The projection is in general *not* invariant,
`p_𝔷 ∘ Ad(g) ≠ p_𝔷`: on the centre, `Ad(g)` acts through the component group `G ⧸ G⁰`
(`TauCeti.Lie.componentGroupCenterRepresentation`), and in the orthogonal group `O(2)` a reflection
acts on the one-dimensional Lie algebra `𝔰𝔬(2) = 𝔷` by `-1`. So `p_𝔷` is an equivariant map from
the adjoint representation to the representation of `G` on `𝔷`, which is what makes the central
part `p_𝔷 ∘ F_A` of the curvature of a connection a form with values in the flat bundle
`P ×_Ad 𝔷` associated with a principal bundle.

Equivariance also splits fixed vectors. For a homomorphism `ρ : Γ → G` from a group `Γ`, for
instance the holonomy of a flat bundle, `p_𝔷` maps vectors fixed by `Ad ∘ ρ` to fixed vectors, so
`𝔤^Γ = 𝔷^Γ ⊕ [𝔤, 𝔤]^Γ`. When `G` is connected, `Γ` fixes all of `𝔷`, and
`dim 𝔤^Γ = dim 𝔷 + dim [𝔤, 𝔤]^Γ`.

## Main definitions

* `TauCeti.Lie.centerProjection`: the projection `p_𝔷` of `𝔤` onto its centre along `[𝔤, 𝔤]`.
* `TauCeti.Lie.AdjointModule.centerProjection`: `p_𝔷` as a map of the adjoint module.
* `TauCeti.Lie.centerSubmodule`: the centre `𝔷` as a subspace of the model space of `G`, a normed
  space.
* `TauCeti.Lie.toCenterSubmodule`: the projection `p_𝔷` as a map onto that normed space.
* `TauCeti.Lie.centerCoord`: the coordinates of `p_𝔷 X` in a basis of the centre.

## Main results

* `TauCeti.Lie.centerProjection_apply_mem_center`, `TauCeti.Lie.centerProjection_apply_eq_self_iff`,
  `TauCeti.Lie.centerProjection_apply_eq_zero_iff`: the range of `p_𝔷` is `𝔷`, on which it is the
  identity, and its kernel is `[𝔤, 𝔤]`.
* `TauCeti.Lie.centerProjection_lie`, `TauCeti.Lie.lie_centerProjection`: `p_𝔷` kills brackets and
  its values are central.
* `TauCeti.Lie.centerProjection_adjointContinuousLinearMap`: `p_𝔷` commutes with the adjoint
  action of every element of `G`.
* `TauCeti.Lie.apply_centerProjection_left_of_mem_center`,
  `TauCeti.Lie.apply_adjointContinuousLinearMap_centerProjection_left`: an `Ad`-invariant form
  pairs a vector with a central vector through its central part, so
  `b (Ad(g) (p_𝔷 X)) Y = b X (Ad(g⁻¹) (p_𝔷 Y))` when `b` is also symmetric.
* `TauCeti.Lie.sum_apply_adjointContinuousLinearMap_centerProjection_dualBasis_smul_eq`: for a
  symmetric nondegenerate invariant form, a central vector expands in the frame `Ad(g) (p_𝔷 e_j)`
  of the centre, with coefficients given by the dual basis.
* `TauCeti.Lie.invariants_adjointRepresentation_comp_eq_sup`,
  `TauCeti.Lie.finrank_invariants_adjointRepresentation_comp`: for a homomorphism `ρ : Γ → G`, the
  vectors fixed by `Ad ∘ ρ` are the sum of the fixed vectors in `𝔷` and in `[𝔤, 𝔤]`, so
  `dim 𝔤^Γ = dim 𝔷^Γ + dim [𝔤, 𝔤]^Γ`.
* `TauCeti.Lie.finrank_invariants_adjointRepresentation_comp_of_preconnectedSpace`: for connected
  `G` all of `𝔷` is fixed, and `dim 𝔤^Γ = dim 𝔷 + dim [𝔤, 𝔤]^Γ`.
* `TauCeti.Lie.finrank_centerSubmodule_eq_of_lieEquiv`: Lie groups with isomorphic Lie algebras have
  centres `𝔷` of the same dimension.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 1–3, Springer, 1989, Chapter I, §6.4
  (reductive Lie algebras: `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J. 80
  (1995), 737–756, §1 (the central part of the curvature for a compact structure group).
-/

public section

noncomputable section

open LieAlgebra Module
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable (I G) in
/-- The **projection `p_𝔷` onto the centre** of the Lie algebra `𝔤` of a compact Lie group, along
the derived algebra `[𝔤, 𝔤]`, as a continuous linear map: `LieAlgebra.centerProjection` for the
splitting `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`. -/
def centerProjection : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  haveI : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap <|
    LieAlgebra.centerProjection (isCompl_center_derivedSeries_one_groupLieAlgebra I G)

/-- The projection onto the centre is the projection of `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]` onto its first
summand. -/
theorem centerProjection_apply (X : GroupLieAlgebra I G) :
    centerProjection I G X =
      LieAlgebra.centerProjection (isCompl_center_derivedSeries_one_groupLieAlgebra I G) X :=
  (rfl)

/-- The projection onto the centre takes central values. -/
theorem centerProjection_apply_mem_center (X : GroupLieAlgebra I G) :
    centerProjection I G X ∈ center ℝ (GroupLieAlgebra I G) :=
  LieAlgebra.centerProjection_apply_mem_center _ X

/-- The projection onto the centre fixes exactly the central elements. -/
@[simp]
theorem centerProjection_apply_eq_self_iff {X : GroupLieAlgebra I G} :
    centerProjection I G X = X ↔ X ∈ center ℝ (GroupLieAlgebra I G) :=
  LieAlgebra.centerProjection_apply_eq_self_iff _

/-- The projection onto the centre vanishes exactly on the derived algebra. -/
@[simp]
theorem centerProjection_apply_eq_zero_iff {X : GroupLieAlgebra I G} :
    centerProjection I G X = 0 ↔ X ∈ derivedSeries ℝ (GroupLieAlgebra I G) 1 :=
  LieAlgebra.centerProjection_apply_eq_zero_iff _

/-- The projection onto the centre is idempotent. -/
@[simp]
theorem centerProjection_centerProjection (X : GroupLieAlgebra I G) :
    centerProjection I G (centerProjection I G X) = centerProjection I G X :=
  LieAlgebra.centerProjection_centerProjection _ X

/-- **The projection onto the centre kills brackets**: `p_𝔷 ⁅X, Y⁆ = 0`. -/
@[simp]
theorem centerProjection_lie (X Y : GroupLieAlgebra I G) : centerProjection I G ⁅X, Y⁆ = 0 :=
  LieAlgebra.centerProjection_lie _ X Y

/-- **The values of the projection onto the centre are central**: `⁅X, p_𝔷 Y⁆ = 0`. -/
@[simp]
theorem lie_centerProjection (X Y : GroupLieAlgebra I G) : ⁅X, centerProjection I G Y⁆ = 0 :=
  LieAlgebra.lie_centerProjection _ X Y

/-- **The projection onto the centre commutes with the adjoint action** of every element of the
group, `p_𝔷 (Ad(g) X) = Ad(g) (p_𝔷 X)`: `Ad(g)` is a Lie algebra automorphism, so it preserves
both the centre and the derived algebra. No connectedness of `G` is needed. -/
theorem centerProjection_adjointContinuousLinearMap (g : G) (X : GroupLieAlgebra I G) :
    centerProjection I G (adjointContinuousLinearMap (I := I) g X) =
      adjointContinuousLinearMap (I := I) g (centerProjection I G X) := by
  rw [← tangentAd_apply, ← tangentAd_apply]
  exact LieAlgebra.centerProjection_map _ (tangentAd g) X

/-- The adjoint action undoes itself on a central vector through the projection onto the centre:
`Ad(g) (p_𝔷 (Ad(g⁻¹) z)) = z` for central `z`. -/
theorem adjointContinuousLinearMap_centerProjection_adjointContinuousLinearMap_inv (g : G)
    {z : GroupLieAlgebra I G} (hz : z ∈ center ℝ (GroupLieAlgebra I G)) :
    adjointContinuousLinearMap (I := I) g
      (centerProjection I G (adjointContinuousLinearMap (I := I) g⁻¹ z)) = z := by
  rw [centerProjection_adjointContinuousLinearMap, centerProjection_apply_eq_self_iff.2 hz,
    adjointContinuousLinearMap_adjointContinuousLinearMap_inv]

/-! ### The projection on the adjoint module -/

namespace AdjointModule

variable (I G) in
/-- The projection `p_𝔷` onto the centre of the Lie algebra of a compact Lie group along the derived
algebra (`TauCeti.Lie.centerProjection`), as a map of the adjoint module. -/
def centerProjection : AdjointModule I G →L[ℝ] AdjointModule I G :=
  (of (I := I) (G := G)).toContinuousLinearMap ∘L Lie.centerProjection I G ∘L
    (of (I := I) (G := G)).symm.toContinuousLinearMap

@[simp]
theorem centerProjection_of (X : GroupLieAlgebra I G) :
    centerProjection I G (of X) = of (Lie.centerProjection I G X) := by
  simp [centerProjection]

/-- The projection onto the centre commutes with the adjoint action. -/
theorem centerProjection_smul (g : G) (X : AdjointModule I G) :
    centerProjection I G (g • X) = g • centerProjection I G X := by
  obtain ⟨X, rfl⟩ := of.surjective X
  rw [smul_of, centerProjection_of, centerProjection_of, smul_of,
    centerProjection_adjointContinuousLinearMap]

/-- The projection onto the centre of the adjoint module fixes exactly the central elements. -/
@[simp]
theorem centerProjection_apply_eq_self_iff {X : AdjointModule I G} :
    centerProjection I G X = X ↔ of.symm X ∈ center ℝ (GroupLieAlgebra I G) := by
  obtain ⟨X, rfl⟩ := of.surjective X
  rw [centerProjection_of, of.injective.eq_iff, Lie.centerProjection_apply_eq_self_iff,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The projection onto the centre of the adjoint module vanishes exactly on the derived algebra. -/
@[simp]
theorem centerProjection_apply_eq_zero_iff {X : AdjointModule I G} :
    centerProjection I G X = 0 ↔ of.symm X ∈ derivedSeries ℝ (GroupLieAlgebra I G) 1 := by
  obtain ⟨X, rfl⟩ := of.surjective X
  rw [centerProjection_of, of.map_eq_zero_iff, Lie.centerProjection_apply_eq_zero_iff,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The projection onto the centre of the adjoint module is idempotent. -/
@[simp]
theorem centerProjection_centerProjection (X : AdjointModule I G) :
    centerProjection I G (centerProjection I G X) = centerProjection I G X := by
  obtain ⟨X, rfl⟩ := of.surjective X
  rw [centerProjection_of, centerProjection_of, Lie.centerProjection_centerProjection]

end AdjointModule

/-! ### The centre as a normed space -/

variable (I G) in
/-- The **centre `𝔷` of the Lie algebra, as a subspace of the model space** `E` of the group. It
carries the norm of `E`, so it can serve as a space of coefficients for differential forms. -/
def centerSubmodule : Submodule ℝ E :=
  (center ℝ (GroupLieAlgebra I G)).toSubmodule

omit [CompactSpace G] in
variable (I G) in
theorem centerSubmodule_def :
    centerSubmodule I G = (center ℝ (GroupLieAlgebra I G)).toSubmodule :=
  (rfl)

omit [CompactSpace G] in
@[simp]
theorem mem_centerSubmodule {X : E} :
    X ∈ centerSubmodule I G ↔ (X : GroupLieAlgebra I G) ∈ center ℝ (GroupLieAlgebra I G) :=
  Iff.rfl

omit [CompactSpace G] in
/-- The centre of the Lie algebra has the same dimension for two Lie groups with isomorphic Lie
algebras. -/
theorem finrank_centerSubmodule_eq_of_lieEquiv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [Group G'] [TopologicalSpace G'] [ChartedSpace H' G'] [LieGroup I' ∞ G']
    (e : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I' G') :
    finrank ℝ (centerSubmodule I G) = finrank ℝ (centerSubmodule I' G') := by
  rw [centerSubmodule_def, centerSubmodule_def]
  -- The Lie algebras `GroupLieAlgebra I G` and `GroupLieAlgebra I' G'` are by definition the model
  -- spaces `E` and `E'`, of which the two centres are here subspaces.
  exact e.centerCongr.toLinearEquiv.finrank_eq

variable (I G) in
/-- The projection `p_𝔷` onto the centre of the Lie algebra of a compact Lie group, as a continuous
linear map from the model space onto the normed space `𝔷`. -/
def toCenterSubmodule : E →L[ℝ] centerSubmodule I G :=
  (centerProjection I G).codRestrict _ centerProjection_apply_mem_center

@[simp]
theorem coe_toCenterSubmodule (X : E) :
    (toCenterSubmodule I G X : E) = centerProjection I G X :=
  (rfl)

@[simp]
theorem toCenterSubmodule_coe (X : centerSubmodule I G) : toCenterSubmodule I G X = X :=
  Subtype.ext (centerProjection_apply_eq_self_iff.2 X.property)

/-- The **`i`-th coordinate of the central part** in a basis `z` of the centre `𝔷`: the continuous
linear form `X ↦ zᵢ(p_𝔷 X)` on the model space. -/
def centerCoord {ι : Type*} (z : Module.Basis ι ℝ (centerSubmodule I G)) (i : ι) : E →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (z.coord i)).comp (toCenterSubmodule I G)

theorem centerCoord_def {ι : Type*} (z : Module.Basis ι ℝ (centerSubmodule I G)) (i : ι) :
    centerCoord z i =
      (LinearMap.toContinuousLinearMap (z.coord i)).comp (toCenterSubmodule I G) :=
  (rfl)

@[simp]
theorem centerCoord_apply {ι : Type*} (z : Module.Basis ι ℝ (centerSubmodule I G)) (i : ι)
    (X : E) : centerCoord z i X = z.repr (toCenterSubmodule I G X) i :=
  (rfl)

section Invariant

variable (hZ : ∀ (g : G), ∀ X ∈ center ℝ (GroupLieAlgebra I G),
  adjointContinuousLinearMap (I := I) g X = X)
include hZ

/-- When the adjoint action fixes the centre, for instance for a connected group
(`TauCeti.Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center`), the projection onto the
centre is invariant under the adjoint action. -/
theorem toCenterSubmodule_adjointContinuousLinearMap (g : G) (X : E) :
    toCenterSubmodule I G (adjointContinuousLinearMap (I := I) g X) = toCenterSubmodule I G X :=
  Subtype.ext <| (coe_toCenterSubmodule _).trans <|
    ((centerProjection_adjointContinuousLinearMap g X).trans
      (hZ g _ (centerProjection_apply_mem_center X))).trans (coe_toCenterSubmodule X).symm

/-- When the adjoint action fixes the centre, the coordinates of the central part are invariant
under the adjoint action. -/
theorem centerCoord_adjointContinuousLinearMap {ι : Type*}
    (z : Module.Basis ι ℝ (centerSubmodule I G)) (i : ι) (g : G) (X : E) :
    centerCoord z i (adjointContinuousLinearMap (I := I) g X) = centerCoord z i X :=
  congrArg (z.coord i) (toCenterSubmodule_adjointContinuousLinearMap hZ g X)

end Invariant

/-! ### Invariant forms and the projection onto the centre -/

section InvariantForm

variable {b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}
  (hb : ∀ (g : G) (Y Z : GroupLieAlgebra I G),
    b (adjointContinuousLinearMap (I := I) g Y) (adjointContinuousLinearMap (I := I) g Z) = b Y Z)
include hb

/-- **An invariant form pairs a vector with a central vector through its central part**:
`b (p_𝔷 X) z = b X z` for an `Ad`-invariant bilinear form `b` and a central `z`. -/
theorem apply_centerProjection_left_of_mem_center (X : GroupLieAlgebra I G)
    {z : GroupLieAlgebra I G} (hz : z ∈ center ℝ (GroupLieAlgebra I G)) :
    b (centerProjection I G X) z = b X z :=
  LieAlgebra.apply_centerProjection_left_of_mem_center
    (isCompl_center_derivedSeries_one_groupLieAlgebra I G) (lieInvariant_of_adjoint_invariant hb)
    X hz

/-- For a symmetric `Ad`-invariant bilinear form `b`,
`b (Ad(g) (p_𝔷 X)) Y = b X (Ad(g⁻¹) (p_𝔷 Y))`. -/
theorem apply_adjointContinuousLinearMap_centerProjection_left (hbs : ∀ Y Z, b Y Z = b Z Y)
    (g : G) (X Y : GroupLieAlgebra I G) :
    b (adjointContinuousLinearMap (I := I) g (centerProjection I G X)) Y =
      b X (adjointContinuousLinearMap (I := I) g⁻¹ (centerProjection I G Y)) := by
  have hc (Z : GroupLieAlgebra I G) (h : G) :
      adjointContinuousLinearMap (I := I) h (centerProjection I G Z) ∈
        center ℝ (GroupLieAlgebra I G) := by
    rw [← centerProjection_adjointContinuousLinearMap]
    exact centerProjection_apply_mem_center _
  calc b (adjointContinuousLinearMap (I := I) g (centerProjection I G X)) Y
      = b (centerProjection I G Y)
          (adjointContinuousLinearMap (I := I) g (centerProjection I G X)) :=
        (hbs _ _).trans (apply_centerProjection_left_of_mem_center hb Y (hc X g)).symm
    _ = b (adjointContinuousLinearMap (I := I) g (adjointContinuousLinearMap (I := I) g⁻¹
            (centerProjection I G Y)))
          (adjointContinuousLinearMap (I := I) g (centerProjection I G X)) := by
        rw [adjointContinuousLinearMap_adjointContinuousLinearMap_inv]
    _ = b X (adjointContinuousLinearMap (I := I) g⁻¹ (centerProjection I G Y)) :=
        (hb _ _ _).trans
          ((hbs _ _).trans (apply_centerProjection_left_of_mem_center hb X (hc Y g⁻¹)))

/-- **Expansion of a central vector in a central adjoint frame.** Let `b` be a symmetric
nondegenerate `Ad`-invariant bilinear form, `e` a basis of the Lie algebra and `e'` its `b`-dual
basis. For `g ∈ G`, a central vector `z` expands in the frame `Ad(g) (p_𝔷 e_j)` of the centre as
`z = Σ_j b(z, Ad(g) (p_𝔷 e'_j)) Ad(g) (p_𝔷 e_j)`: apply `p_𝔷` to the expansion of `z` in the frame
`Ad(g) e_j` (`TauCeti.Lie.sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq`). -/
theorem sum_apply_adjointContinuousLinearMap_centerProjection_dualBasis_smul_eq
    (hbs : ∀ Y Z, b Y Z = b Z Y) (hN : b.toBilinForm.Nondegenerate) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℝ (GroupLieAlgebra I G)) (g : G) {z : GroupLieAlgebra I G}
    (hz : z ∈ center ℝ (GroupLieAlgebra I G)) :
    ∑ j, b z (adjointContinuousLinearMap (I := I) g
        (centerProjection I G (b.toBilinForm.dualBasis hN e j))) •
      adjointContinuousLinearMap (I := I) g (centerProjection I G (e j)) = z := by
  have h := congrArg (centerProjection I G)
    (sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq hb hbs hN e g z)
  rw [centerProjection_apply_eq_self_iff.2 hz, map_sum] at h
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  rw [map_smul, centerProjection_adjointContinuousLinearMap,
    ← centerProjection_adjointContinuousLinearMap, hbs,
    apply_centerProjection_left_of_mem_center hb _ hz, hbs]

end InvariantForm

/-! ### Invariants of the adjoint action along a homomorphism -/

section Invariants

variable {Γ : Type*} [Group Γ] (ρ : Γ →* G)

/-- **The vectors fixed by `Ad ∘ ρ` split along `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`.** For a homomorphism
`ρ : Γ → G`, every vector of `𝔤` fixed by all `Ad(ρ γ)` is the sum of a fixed central vector and
of a fixed vector of the derived algebra: `p_𝔷` commutes with the adjoint action, so it maps
fixed vectors to fixed vectors. -/
theorem invariants_adjointRepresentation_comp_eq_sup :
    Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) =
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule ⊔
        Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule := by
  refine le_antisymm (fun X hX ↦ ?_) (sup_le inf_le_left inf_le_left)
  have hp : centerProjection I G X ∈
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) := fun γ ↦ by
    have h := hX γ
    rw [MonoidHom.comp_apply, adjointRepresentation_apply] at h ⊢
    rw [← centerProjection_adjointContinuousLinearMap, h]
  refine Submodule.mem_sup.2 ⟨_, ⟨hp, centerProjection_apply_mem_center X⟩,
    X - centerProjection I G X, ⟨sub_mem hX hp, centerProjection_apply_eq_zero_iff.1 ?_⟩,
    add_sub_cancel _ _⟩
  rw [map_sub, centerProjection_centerProjection, sub_self]

/-- **The dimension of the vectors fixed by `Ad ∘ ρ`** is the sum of the dimensions of its fixed
central vectors and of its fixed vectors in the derived algebra: `dim 𝔤^Γ = dim 𝔷^Γ +
dim [𝔤, 𝔤]^Γ`. -/
theorem finrank_invariants_adjointRepresentation_comp :
    finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ)) =
      finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (center ℝ (GroupLieAlgebra I G)).toSubmodule :) +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hdisj := (isCompl_center_derivedSeries_one_groupLieAlgebra I G).disjoint
  rw [← LieSubmodule.disjoint_toSubmodule] at hdisj
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,
    (hdisj.mono inf_le_right inf_le_right).eq_bot, finrank_bot, add_zero,
    ← invariants_adjointRepresentation_comp_eq_sup]

variable [PreconnectedSpace G]

/-- **The dimension of the vectors fixed by `Ad ∘ ρ` for a connected group**:
`dim 𝔤^Γ = dim 𝔷 + dim [𝔤, 𝔤]^Γ`. -/
theorem finrank_invariants_adjointRepresentation_comp_of_preconnectedSpace :
    finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ)) =
      finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule +
        finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
          (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule :) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [finrank_invariants_adjointRepresentation_comp,
    inf_eq_right.2 (center_le_invariants_adjointRepresentation_comp ρ)]

end Invariants

end TauCeti.Lie
