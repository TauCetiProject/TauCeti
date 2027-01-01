/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Lie.Subgroup.OneParameter
import TauCeti.Geometry.Lie.Adjoint.Derivation
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# The adjoint stabilizer

For `Y` in the Lie algebra of a Lie group `G`, the **adjoint stabilizer**
`Z_G(Y) = {g ∈ G | Ad_g Y = Y}` is Mathlib's `Representation.stabilizer` of `Y` for
`TauCeti.Lie.continuousAdjointRepresentation`. This file identifies it with the centralizer of the
one-parameter subgroup `t ↦ exp (t Y)`, so it is a closed subgroup, and shows that a commutative
subgroup lies in the adjoint stabilizer of each element of its Lie algebra. The Lie algebra of
`Z_G(Y)` is the centralizer `{X | ⁅X, Y⁆ = 0}` of `Y`: the one-parameter subgroup of `X` fixes `Y`
exactly when `⁅X, Y⁆ = 0`, the derivative of `t ↦ Ad_(exp (t X)) Y` at `0`. The analogous facts
for the coadjoint representation are in
`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer`.

The same holds on the tangent Lie algebra `𝔤 = GroupLieAlgebra I G`, for the stabilizer of
`μ ∈ 𝔤` under `TauCeti.Lie.adjointRepresentation`. Conjugation by `g` carries `exp (t μ)` to
`exp (t Ad_g μ)`, so `Ad_g μ = μ` exactly when `g` commutes with every `exp (t μ)`; this is
`TauCeti.Lie.stabilizer_continuousAdjointRepresentation_eq_centralizer`, read through evaluation at
the identity. Since the centralizer of `g` is closed, `g` then commutes with the whole closed
one-parameter subgroup `T_μ`, the closure of `{exp (t μ) | t ∈ ℝ}`
(`TauCeti.Lie.closedOneParameterSubgroup`).

## Main results

* `TauCeti.Lie.mem_stabilizer_continuousAdjointRepresentation_iff`: `g ∈ Z_G(Y)` exactly when
  `Ad_g Y = Y`.
* `TauCeti.Lie.stabilizer_continuousAdjointRepresentation_Ad`: the stabilizer of `Ad_g Y` is
  `g Z_G(Y) g⁻¹`.
* `TauCeti.Lie.stabilizer_continuousAdjointRepresentation_eq_centralizer`: `Z_G(Y)` is the
  centralizer of the one-parameter subgroup of `Y`.
* `TauCeti.Lie.isClosed_stabilizer_continuousAdjointRepresentation`: `Z_G(Y)` is closed.
* `TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation`: the Lie algebra
  of `Z_G(Y)` is the centralizer of `Y`.
* `TauCeti.Lie.lieExp_smul_mem_connectedComponentIn_stabilizer_continuousAdjointRepresentation`:
  the one-parameter subgroup of an `X` with `⁅X, Y⁆ = 0` lies in the identity component `Z_G(Y)⁰`.
* `TauCeti.Lie.le_stabilizer_continuousAdjointRepresentation`: a commutative subgroup lies in the
  adjoint stabilizer of each element of its Lie algebra.
* `TauCeti.Lie.stabilizer_continuousAdjointRepresentation_eq_stabilizer_adjointRepresentation`:
  `Z_G(Y)` is the stabilizer of the value of `Y` at the identity in the tangent Lie algebra;
  `TauCeti.Lie.stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation`
  states it from the tangent Lie algebra side.
* `TauCeti.Lie.stabilizer_adjointRepresentation_eq_centralizer`: on the tangent Lie algebra, the
  stabilizer of `μ` is the centralizer of `{exp (t μ) | t ∈ ℝ}`.
* `TauCeti.Lie.stabilizer_adjointRepresentation_eq_centralizer_closedOneParameterSubgroup`: it is
  the centralizer of the closed one-parameter subgroup `T_μ`.
* `TauCeti.Lie.adjointContinuousLinearMap_mem_range_ad`: the stabilizer of `μ` preserves the image
  `⁅μ, 𝔤⁆` of `ad μ`.
* `stabilizer_continuousAdjointRepresentation_eq_centralizer_closedOneParameterSubgroup`, in the
  `TauCeti.Lie` namespace: likewise `Z_G(Y)` is the centralizer of the closed one-parameter
  subgroup of `Y`.
* `TauCeti.Lie.mem_invariants_adjointRepresentation_iff`: the invariants of the adjoint
  representation are the vectors fixed by every `Ad_g`.
* `TauCeti.Lie.forall_mem_adjointContinuousLinearMap_apply_eq_self_iff`: `μ` is fixed by `Ad_g` for
  every `g` in a set `S` exactly when every `exp (t μ)` lies in the centralizer of `S`.
* `TauCeti.Lie.mem_invariants_adjointRepresentation_comp_subtype_iff`: `μ` is fixed by the adjoint
  action of a subgroup `K` exactly when every `exp (t μ)` lies in the centralizer of `K`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter IV, § 1.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- An element lies in the adjoint stabilizer `Z_G(Y)` of `Y` exactly when it fixes `Y`. -/
theorem mem_stabilizer_continuousAdjointRepresentation_iff {Y : LeftInvariantDerivation I G}
    {g : G} :
    g ∈ (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y ↔
      Ad (I := I) g Y = Y := by
  rw [Representation.mem_stabilizer, ContRepresentation.toRepresentation_apply,
    continuousAdjointRepresentation_apply]

/-- **The adjoint stabilizer of a translate is the conjugate stabilizer.** The stabilizer of
`Ad_g Y` is `g Z_G(Y) g⁻¹`. -/
theorem stabilizer_continuousAdjointRepresentation_Ad (g : G) (Y : LeftInvariantDerivation I G) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        (Ad (I := I) g Y) =
      ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y).map
        (MulAut.conj g).toMonoidHom := by
  rw [← continuousAdjointRepresentation_apply, ← ContRepresentation.toRepresentation_apply,
    Representation.stabilizer_conj, MulEquiv.toMonoidHom_eq_coe]

/-- **The adjoint stabilizer of `Y` is the centralizer of its one-parameter subgroup.** -/
theorem stabilizer_continuousAdjointRepresentation_eq_centralizer
    (Y : LeftInvariantDerivation I G) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y =
      Subgroup.centralizer (Set.range fun t : ℝ ↦ lieExp (I := I) (t • Y)) := by
  ext g
  rw [mem_stabilizer_continuousAdjointRepresentation_iff, Subgroup.mem_centralizer_iff,
    Set.forall_mem_range]
  exact ⟨fun h t ↦ (commute_lieExp_of_Ad_apply_eq_self (by rw [map_smul, h])).symm,
    fun h ↦ Ad_apply_eq_self_of_forall_commute fun t ↦ (h t).symm⟩

/-- **The adjoint stabilizer `Z_G(Y)` is a closed subgroup.** -/
theorem isClosed_stabilizer_continuousAdjointRepresentation (Y : LeftInvariantDerivation I G) :
    IsClosed ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y :
      Set G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [stabilizer_continuousAdjointRepresentation_eq_centralizer]
  exact Set.isClosed_centralizer _

/-- A commutative subgroup fixes every element of its Lie algebra, so it lies in the adjoint
stabilizer of each of them. -/
theorem le_stabilizer_continuousAdjointRepresentation {K : Subgroup G} [IsMulCommutative K]
    {Y : LeftInvariantDerivation I G} (hY : Y ∈ lieSubalgebraOfSubgroup (I := I) K) :
    K ≤ (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y :=
  fun _ hg ↦ mem_stabilizer_continuousAdjointRepresentation_iff.mpr
    (Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup hg hY)

/-- **The Lie algebra of the adjoint stabilizer is the centralizer.** A left-invariant derivation
`X` lies in the Lie algebra of `Z_G(Y) = {g | Ad_g Y = Y}` exactly when `⁅X, Y⁆ = 0`. -/
theorem lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation
    (Y : LeftInvariantDerivation I G) :
    lieSubalgebraOfSubgroup (I := I)
        ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y) =
      lieAnnihilator ℝ (LeftInvariantDerivation I G) Y := by
  ext X
  rw [mem_lieSubalgebraOfSubgroup (isClosed_stabilizer_continuousAdjointRepresentation Y),
    mem_lieAnnihilator]
  simp only [mem_stabilizer_continuousAdjointRepresentation_iff]
  exact Ad_lieExp_smul_apply_eq_self_iff

/-- **One-parameter subgroups of the centralizer lie in the identity component of the adjoint
stabilizer.** If `⁅X, Y⁆ = 0`, then every `exp (t X)` lies in the identity component `Z_G(Y)⁰`
of `Z_G(Y) = {g | Ad_g Y = Y}`. -/
theorem lieExp_smul_mem_connectedComponentIn_stabilizer_continuousAdjointRepresentation
    {X Y : LeftInvariantDerivation I G} (h : ⁅X, Y⁆ = 0) (t : ℝ) :
    lieExp (I := I) (t • X) ∈ connectedComponentIn
      ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y :
        Set G) 1 := by
  -- The one-parameter subgroup is connected, passes through `1` and lies in `Z_G(Y)`.
  have hconn : IsPreconnected (Set.range fun s : ℝ ↦ lieExp (I := I) (s • X)) :=
    isPreconnected_range <| (contMDiff_lieExp (I := I) (G := G)).continuous.comp
      (continuous_id.smul continuous_const)
  refine hconn.subset_connectedComponentIn ⟨0, by simp [lieExp_zero]⟩ ?_ ⟨t, rfl⟩
  rintro _ ⟨s, rfl⟩
  exact mem_stabilizer_continuousAdjointRepresentation_iff.mpr
    (Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero h s)

/-! ### The adjoint stabilizer on the tangent Lie algebra -/

/-- Evaluation at the identity identifies the adjoint stabilizer `Z_G(Y)` of a left-invariant
derivation with the stabilizer of its value `Y(1)` in the tangent Lie algebra. -/
theorem stabilizer_continuousAdjointRepresentation_eq_stabilizer_adjointRepresentation
    (Y : LeftInvariantDerivation I G) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y =
      (adjointRepresentation ℝ I G).stabilizer
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G)) Y) := by
  ext g
  rw [mem_stabilizer_continuousAdjointRepresentation_iff, Representation.mem_stabilizer,
    adjointRepresentation_apply, ← tangentAd_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, EmbeddingLike.apply_eq_iff_eq]

/-- The stabilizer of `X` in the tangent Lie algebra is the adjoint stabilizer `Z_G(Y)` of the
left-invariant derivation `Y` with value `Y(1) = X`. This is
`stabilizer_continuousAdjointRepresentation_eq_stabilizer_adjointRepresentation`, read backwards. -/
theorem stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation
    (X : GroupLieAlgebra I G) :
    (adjointRepresentation ℝ I G).stabilizer X =
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
        ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).symm X) := by
  rw [stabilizer_continuousAdjointRepresentation_eq_stabilizer_adjointRepresentation,
    LieEquiv.apply_symm_apply]

/-- **The adjoint stabilizer of `μ` is the centralizer of its one-parameter subgroup.** An element
`g` satisfies `Ad_g μ = μ` exactly when it commutes with every `exp (t μ)`. -/
theorem stabilizer_adjointRepresentation_eq_centralizer (μ : GroupLieAlgebra I G) :
    (adjointRepresentation ℝ I G).stabilizer μ =
      Subgroup.centralizer (Set.range fun t : ℝ ↦ mulInvariantExp (I := I) (t • μ)) := by
  -- Transport `stabilizer_continuousAdjointRepresentation_eq_centralizer` along evaluation at
  -- the identity.
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  have hexp (t : ℝ) : lieExp (I := I) (t • e.symm μ) = mulInvariantExp (I := I) (t • μ) := by
    rw [lieExp_eq_mulInvariantExp, map_smul,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply, e.apply_symm_apply]
  simp_rw [← hexp, ← stabilizer_continuousAdjointRepresentation_eq_centralizer]
  ext g
  rw [Representation.mem_stabilizer, adjointRepresentation_apply,
    mem_stabilizer_continuousAdjointRepresentation_iff, ← EquivLike.apply_eq_iff_eq e,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, e.apply_symm_apply, tangentAd_apply]

omit [T2Space G] in
/-- **The stabilizer of `p` preserves `⁅p, 𝔤⁆`.** If `Ad_g p = p`, then `Ad_g` maps the image
`⁅p, 𝔤⁆` of `ad p` into itself, since `Ad_g ⁅p, W⁆ = ⁅Ad_g p, Ad_g W⁆ = ⁅p, Ad_g W⁆`. -/
theorem adjointContinuousLinearMap_mem_range_ad {p : GroupLieAlgebra I G} {g : G}
    (hg : g ∈ (adjointRepresentation ℝ I G).stabilizer p) {Z : GroupLieAlgebra I G}
    (hZ : Z ∈ LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) :
    adjointContinuousLinearMap (I := I) g Z ∈
      LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p) := by
  obtain ⟨W, rfl⟩ := hZ
  have hp : adjointContinuousLinearMap (I := I) g p = p :=
    (adjointRepresentation_apply (𝕜 := ℝ) g p).symm.trans (Representation.mem_stabilizer.mp hg)
  refine ⟨adjointContinuousLinearMap (I := I) g W, ?_⟩
  rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, adjointContinuousLinearMap_lie, hp]

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- A vector lies in the invariants of the adjoint representation exactly when it is fixed by
every `Ad_g`. -/
theorem mem_invariants_adjointRepresentation_iff {μ : GroupLieAlgebra I G} :
    μ ∈ (adjointRepresentation ℝ I G).invariants ↔
      ∀ g : G, adjointContinuousLinearMap (I := I) g μ = μ := by
  simp only [Representation.mem_invariants, adjointRepresentation_apply]

omit [T2Space G] in
/-- **The vectors fixed by the adjoint action of a set are the one-parameter subgroups of its
centralizer.** An element `μ` of the tangent Lie algebra is fixed by `Ad_g` for every `g` in a set
`S` exactly when its one-parameter subgroup `t ↦ exp (t μ)` lies in the centralizer of `S`. -/
theorem forall_mem_adjointContinuousLinearMap_apply_eq_self_iff {S : Set G}
    {μ : GroupLieAlgebra I G} :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    (∀ g ∈ S, adjointContinuousLinearMap (I := I) g μ = μ) ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • μ) ∈ Subgroup.centralizer S := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- Both sides say that every `g ∈ S` commutes with every `exp (t μ)`.
  have h (g : G) : adjointContinuousLinearMap (I := I) g μ = μ ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • μ) * g = g * mulInvariantExp (I := I) (t • μ) := by
    rw [← adjointRepresentation_apply (𝕜 := ℝ), ← Representation.mem_stabilizer,
      stabilizer_adjointRepresentation_eq_centralizer, Subgroup.mem_centralizer_iff,
      Set.forall_mem_range]
  simp only [Subgroup.mem_centralizer_iff, h]
  exact ⟨fun H t g hg ↦ (H g hg t).symm, fun H g hg t ↦ (H t g hg).symm⟩

/-- **Adjoint invariants are the one-parameter subgroups of the centralizer.** An element `μ` of
the tangent Lie algebra is fixed by `Ad_k` for every `k` in a subgroup `K` exactly when its
one-parameter subgroup `t ↦ exp (t μ)` lies in the centralizer of `K`. -/
theorem mem_invariants_adjointRepresentation_comp_subtype_iff {K : Subgroup G}
    {μ : GroupLieAlgebra I G} :
    μ ∈ Representation.invariants ((adjointRepresentation ℝ I G).comp K.subtype) ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • μ) ∈ Subgroup.centralizer (K : Set G) := by
  rw [← forall_mem_adjointContinuousLinearMap_apply_eq_self_iff]
  simp only [Representation.mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Subtype.forall, SetLike.mem_coe, adjointRepresentation_apply]

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- **The adjoint stabilizer of `μ` is the centralizer of its closed one-parameter subgroup**
`T_μ`, the closure of `{exp (t μ) | t ∈ ℝ}`. -/
theorem stabilizer_adjointRepresentation_eq_centralizer_closedOneParameterSubgroup
    (μ : GroupLieAlgebra I G) :
    (adjointRepresentation ℝ I G).stabilizer μ =
      Subgroup.centralizer (closedOneParameterSubgroup μ : Set G) := by
  rw [stabilizer_adjointRepresentation_eq_centralizer]
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.centralizer_le ?_)
  · -- The centralizer of `g` is a closed subgroup containing every `exp (t μ)`, hence `T_μ`.
    have hle : closedOneParameterSubgroup μ ≤ Subgroup.centralizer {g} :=
      (closedOneParameterSubgroup_le (Set.isClosed_centralizer {g})).2 fun t ↦
        Subgroup.mem_centralizer_singleton_iff.2
          (Subgroup.mem_centralizer_iff.1 hg _ (Set.mem_range_self t))
    exact Subgroup.mem_centralizer_iff.2 fun h hh ↦
      Subgroup.mem_centralizer_singleton_iff.1 (hle hh)
  · rintro _ ⟨t, rfl⟩
    exact mulInvariantExp_smul_mem_closedOneParameterSubgroup μ t

/-- **The adjoint stabilizer `Z_G(Y)` is the centralizer of the closed one-parameter subgroup of
`Y`**, the closure of `{exp (t Y) | t ∈ ℝ}`, with `Y` read in the tangent Lie algebra. -/
theorem stabilizer_continuousAdjointRepresentation_eq_centralizer_closedOneParameterSubgroup
    (Y : LeftInvariantDerivation I G) :
    (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y =
      Subgroup.centralizer (closedOneParameterSubgroup
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint Y) : Set G) := by
  rw [← stabilizer_adjointRepresentation_eq_centralizer_closedOneParameterSubgroup]
  ext g
  rw [mem_stabilizer_continuousAdjointRepresentation_iff, Representation.mem_stabilizer,
    adjointRepresentation_apply,
    ← EquivLike.apply_eq_iff_eq (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint), leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
    tangentAd_apply]

end TopologicalGroup

end TauCeti.Lie
