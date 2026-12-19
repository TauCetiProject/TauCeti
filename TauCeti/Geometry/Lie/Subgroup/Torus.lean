/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Commutative
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Kronecker
import TauCeti.Algebra.Lie.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Differential
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Connected.TypeTags
import TauCeti.Topology.Separation.TypeTags

/-!
# Tori and maximal tori

A **torus** of a topological group `G` is a compact connected commutative subgroup, and a
**maximal torus** is a torus which is maximal under inclusion among the tori of `G`. For a
finite-dimensional real Lie group `G`:

* a torus is the exponential image of its Lie algebra, `T = lieExp '' Lie(T)`, since a closed
  connected commutative subgroup is (`image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected`); so
  a torus is determined by its Lie algebra, and a torus whose Lie algebra is maximal among those
  of the tori containing a given torus is a maximal torus: every torus lies in a maximal torus;
* the exponential restricts to a continuous homomorphism from `Lie(T)` onto the compact group
  `T`, which is open by the open mapping theorem for σ-compact groups; it pulls the dense set of
  topological generators of `T` back to a dense subset of `Lie(T)`, so the `X ∈ Lie(T)` with
  `exp X` a topological generator of `T` are dense, even when `G` is not commutative;
* for a maximal torus `T` of a compact `G`, the centralizer of `T` has the same Lie algebra as `T`,
  and `Lie(T)` is a maximal abelian Lie subalgebra of `𝔤`: a derivation that brackets to zero with
  `Lie(T)` lies in `Lie(T)`.

## Main definitions

* `TauCeti.Lie.IsTorus`: a compact connected commutative subgroup.
* `TauCeti.Lie.IsMaximalTorus`: a torus which is maximal under inclusion among tori,
  `Maximal IsTorus T`.
* `TauCeti.Lie.IsTorus.lieExpAddMonoidHom`: the exponential of a torus `T`, as a homomorphism from
  `Lie(T)` onto `T` written additively.

## Main results

* `TauCeti.Lie.IsTorus.subgroupOf`, `TauCeti.Lie.IsMaximalTorus.subgroupOf`: tori and maximal
  tori remain such in a subgroup containing them.
* `TauCeti.Lie.IsMaximalTorus.map_conj`: conjugation preserves maximal tori in a topological group.
* `TauCeti.Lie.isTorus_topologicalClosure`: in a compact Hausdorff group, the closure of a
  connected commutative subgroup is a torus.
* `TauCeti.Lie.isMaximalTorus_iff_maximal_isConnected_and_isMulCommutative`: the maximal tori of
  a compact Hausdorff group are its maximal connected commutative subgroups.
* `TauCeti.Lie.isMaximalTorus_of_maximal_isMulCommutative`: a connected maximal commutative
  subgroup of a compact Hausdorff group is a maximal torus.
* `TauCeti.Lie.IsTorus.image_lieExp_lieSubalgebraOfSubgroup`: a torus is the exponential image of
  its Lie algebra (the case of `image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected`).
* `TauCeti.Lie.IsTorus.lieExpAddMonoidHom_surjective`,
  `TauCeti.Lie.IsTorus.continuous_lieExpAddMonoidHom` and
  `TauCeti.Lie.IsTorus.isOpenMap_lieExpAddMonoidHom`: the exponential of a torus is a continuous,
  open, surjective homomorphism `Lie(T) → T`.
* `TauCeti.Lie.IsTorus.eq_of_lieSubalgebraOfSubgroup_eq`: a torus is determined by its Lie
  algebra.
* `TauCeti.Lie.IsTorus.isMaximalTorus_of_forall_lie_eq_zero`: a torus is maximal if its Lie
  algebra contains the centralizer of some element of the ambient Lie algebra.
* `TauCeti.Lie.IsTorus.exists_isMaximalTorus_le` and `TauCeti.Lie.exists_isMaximalTorus`: every
  torus is contained in a maximal torus; in particular maximal tori exist.
* `TauCeti.Lie.IsTorus.elim`: a torus is a compact connected commutative Lie group modelled on
  its Lie algebra.
* `TauCeti.Lie.IsTorus.nonempty_continuousMulEquiv_pi_circle`: a torus is a product of circles,
  with one factor for each dimension of its Lie algebra.
* `TauCeti.Lie.IsTorus.exists_sq_eq_one_ne_one`: a nontrivial torus contains an element `g ≠ 1`
  with `g ^ 2 = 1`.
* `TauCeti.Lie.IsTorus.exists_closedZpowers_eq`: a torus has a topological generator.
* `TauCeti.Lie.IsTorus.dense_setOf_closedZpowers_lieExp_eq`: the `X ∈ Lie(T)` with `exp X` a
  topological generator of `T` are dense in `Lie(T)`.
* `TauCeti.Lie.IsMaximalTorus.lieSubalgebraOfSubgroup_centralizer`: the centralizer of a maximal
  torus of a compact Lie group has the Lie algebra of the torus.
* `TauCeti.Lie.IsMaximalTorus.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero`: a derivation
  that brackets to zero with `Lie(T)` lies in `Lie(T)`.
* `TauCeti.Lie.IsMaximalTorus.eq_lieSubalgebraOfSubgroup_of_isLieAbelian`: `Lie(T)` is a maximal
  abelian Lie subalgebra of `𝔤`.
* `TauCeti.Lie.IsMaximalTorus.iInf_ker_ad_eq`: the centralizer of `Lie(T)` in `𝔤` is `Lie(T)`.
* `TauCeti.Lie.IsMaximalTorus.center_le_lieSubalgebraOfSubgroup`: the centre of `𝔤` lies in
  `Lie(T)`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter I, § 3 (The Exponential Map), Theorem (3.6), Chapter I, § 4, Theorem (4.13)
  (Kronecker's theorem), and Chapter IV, § 1 (Maximal Tori), Definition (1.1) with the remark
  following it, and Theorem (1.5).
* D. Bump, *Lie Groups*, 2nd ed., Springer GTM 225 (2013), Chapter 15 (Tori), Propositions 15.2
  and 15.8 and Theorem 15.2.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold

section Definitions

variable {G : Type*} [TopologicalSpace G] [Group G]

/-- **A torus** of a topological group: a compact, connected, commutative subgroup. -/
structure IsTorus (T : Subgroup G) : Prop where
  isCompact : IsCompact (T : Set G)
  isConnected : IsConnected (T : Set G)
  isMulCommutative : IsMulCommutative T

/-- **A maximal torus**: a torus which is maximal under inclusion among the tori of `G`. -/
def IsMaximalTorus (T : Subgroup G) : Prop :=
  Maximal IsTorus T

@[simp]
theorem isMaximalTorus_iff {T : Subgroup G} : IsMaximalTorus T ↔ Maximal IsTorus T :=
  Iff.rfl

theorem IsMaximalTorus.isTorus {T : Subgroup G} (hT : IsMaximalTorus T) : IsTorus T :=
  Maximal.prop hT

/-- A torus containing a maximal torus is that maximal torus. -/
theorem IsMaximalTorus.eq_of_le {T T' : Subgroup G} (hT : IsMaximalTorus T) (hT' : IsTorus T')
    (h : T ≤ T') : T = T' :=
  Maximal.eq_of_le hT hT' h

theorem IsTorus.isClosed [T2Space G] {T : Subgroup G} (hT : IsTorus T) : IsClosed (T : Set G) :=
  hT.isCompact.isClosed

/-- The image of a torus under a continuous homomorphism is a torus. -/
theorem IsTorus.map {G' : Type*} [TopologicalSpace G'] [Group G']
    {T : Subgroup G} (hT : IsTorus T) (f : G →* G') (hf : Continuous f) :
    IsTorus (T.map f) where
  isCompact := by
    rw [Subgroup.coe_map]
    exact hT.isCompact.image hf
  isConnected := by
    rw [Subgroup.coe_map]
    exact hT.isConnected.image f hf.continuousOn
  isMulCommutative := by
    have := hT.isMulCommutative
    infer_instance

/-- A group isomorphism continuous in both directions preserves maximal tori. -/
theorem IsMaximalTorus.map_mulEquiv {G' : Type*} [TopologicalSpace G'] [Group G']
    {T : Subgroup G} (hT : IsMaximalTorus T) (f : G ≃* G')
    (hf : Continuous f) (hf' : Continuous f.symm) :
    IsMaximalTorus (T.map f.toMonoidHom) := by
  refine ⟨hT.isTorus.map f.toMonoidHom hf, fun S hS hle => ?_⟩
  have hle' : T ≤ S.map f.symm.toMonoidHom := by
    simpa [Subgroup.map_map] using Subgroup.map_mono (f := f.symm.toMonoidHom) hle
  have heq := hT.eq_of_le (hS.map f.symm.toMonoidHom hf') hle'
  simpa [Subgroup.map_map] using Subgroup.map_mono (f := f.toMonoidHom) heq.ge

/-- Conjugation preserves maximal tori in a topological group. -/
theorem IsMaximalTorus.map_conj [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsMaximalTorus T) (g : G) : IsMaximalTorus (T.map (MulAut.conj g).toMonoidHom) :=
  hT.map_mulEquiv (MulAut.conj g) (IsTopologicalGroup.continuous_conj g)
    ((by fun_prop : Continuous fun x ↦ g⁻¹ * x * g).congr fun x ↦
      (MulAut.conj_symm_apply g x).symm)

/-- The trivial subgroup is a torus. -/
theorem isTorus_bot : IsTorus (⊥ : Subgroup G) where
  isCompact := by
    rw [Subgroup.coe_bot]
    exact isCompact_singleton
  isConnected := by
    rw [Subgroup.coe_bot]
    exact isConnected_singleton
  isMulCommutative := inferInstance

/-- A compact connected commutative group is a torus of itself. -/
theorem isTorus_top [CompactSpace G] [ConnectedSpace G] [IsMulCommutative G] :
    IsTorus (⊤ : Subgroup G) where
  isCompact := by
    rw [Subgroup.coe_top]
    exact isCompact_univ
  isConnected := by
    rw [Subgroup.coe_top]
    exact isConnected_univ
  isMulCommutative := inferInstance

/-- A compact connected commutative group is its own maximal torus. -/
theorem isMaximalTorus_top [CompactSpace G] [ConnectedSpace G] [IsMulCommutative G] :
    IsMaximalTorus (⊤ : Subgroup G) :=
  ⟨isTorus_top, fun _ _ _ => le_top⟩

/-- A torus remains a torus when viewed inside a subgroup containing it. -/
theorem IsTorus.subgroupOf {T K : Subgroup G} (hT : IsTorus T) (hTK : T ≤ K) :
    IsTorus (T.subgroupOf K) := by
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  let _ : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  let _ : IsMulCommutative T := hT.isMulCommutative
  have h := (isTorus_top (G := T)).map (Subgroup.inclusion hTK)
    (continuous_subtypeVal.subtype_mk fun t ↦ hTK t.property)
  simpa only [← MonoidHom.range_eq_map, Subgroup.inclusion_range] using h

/-- A maximal torus remains maximal in any subgroup containing it. -/
theorem IsMaximalTorus.subgroupOf {T K : Subgroup G} (hT : IsMaximalTorus T) (hTK : T ≤ K) :
    IsMaximalTorus (T.subgroupOf K) := by
  refine ⟨hT.isTorus.subgroupOf hTK, fun S hS hle ↦ ?_⟩
  have hle' : T ≤ S.map K.subtype := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hTK]
    exact Subgroup.map_mono hle
  have heq := hT.eq_of_le (hS.map K.subtype continuous_subtypeVal) hle'
  intro s hs
  exact Subgroup.mem_subgroupOf.mpr (heq.ge ⟨s, hs, rfl⟩)

section Compact

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- In a compact Hausdorff group, the closure of a connected commutative subgroup is a torus. -/
theorem isTorus_topologicalClosure {K : Subgroup G} (hK : IsPreconnected (K : Set G))
    [IsMulCommutative K] : IsTorus K.topologicalClosure where
  isCompact := K.isClosed_topologicalClosure.isCompact
  isConnected := by
    rw [Subgroup.topologicalClosure_coe]
    exact IsConnected.closure ⟨⟨1, K.one_mem⟩, hK⟩
  isMulCommutative := inferInstance

/-- **The maximal tori of a compact Hausdorff group are its maximal connected commutative
subgroups.** A subgroup is a maximal torus if and only if it is maximal among the connected
commutative subgroups. -/
theorem isMaximalTorus_iff_maximal_isConnected_and_isMulCommutative {T : Subgroup G} :
    IsMaximalTorus T ↔
      Maximal (fun K : Subgroup G ↦ IsConnected (K : Set G) ∧ IsMulCommutative K) T := by
  refine ⟨fun hT ↦ ⟨⟨hT.isTorus.isConnected, hT.isTorus.isMulCommutative⟩, ?_⟩, ?_⟩
  · rintro K ⟨hK, hKc⟩ hle
    exact K.le_topologicalClosure.trans
      (hT.eq_of_le (isTorus_topologicalClosure hK.isPreconnected)
        (hle.trans K.le_topologicalClosure)).ge
  · rintro ⟨⟨hT, hTc⟩, hmax⟩
    have hcl : T.topologicalClosure ≤ T :=
      hmax ⟨(isTorus_topologicalClosure hT.isPreconnected).isConnected, inferInstance⟩
        T.le_topologicalClosure
    have hEq : T.topologicalClosure = T := le_antisymm hcl T.le_topologicalClosure
    have hclosed : IsClosed (T : Set G) := hEq ▸ T.isClosed_topologicalClosure
    have hTT : IsTorus T := ⟨hclosed.isCompact, hT, hTc⟩
    exact ⟨hTT, fun S hS hle ↦ hmax ⟨hS.isConnected, hS.isMulCommutative⟩ hle⟩

/-- **A preconnected maximal commutative subgroup of a compact Hausdorff group is a maximal torus.**
Connectedness cannot be dropped: a maximal commutative subgroup may be finite and nontrivial, even
in a compact connected simply connected group, as for the elementary abelian subgroup of order `16`
of `Spin(7)` (`TauCeti.eq_realSpinSevenElementaryAbelian_of_le`). -/
theorem isMaximalTorus_of_maximal_isMulCommutative {M : Subgroup G}
    (hM : Maximal (fun K : Subgroup G ↦ IsMulCommutative K) M)
    (hMc : IsPreconnected (M : Set G)) : IsMaximalTorus M :=
  isMaximalTorus_iff_maximal_isConnected_and_isMulCommutative.2
    ⟨⟨⟨⟨1, M.one_mem⟩, hMc⟩, hM.prop⟩, fun _ hK hle ↦ hM.2 hK.2 hle⟩

end Compact

end Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **A torus is the exponential image of its Lie algebra.** -/
@[simp]
theorem IsTorus.image_lieExp_lieSubalgebraOfSubgroup {T : Subgroup G} (hT : IsTorus T) :
    lieExp (I := I) '' (lieSubalgebraOfSubgroup (I := I) T : Set (LeftInvariantDerivation I G)) =
      T :=
  have := hT.isMulCommutative
  image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected hT.isClosed hT.isConnected.isPreconnected

variable (I) in
/-- The exponential of a torus `T ≤ G`, as a homomorphism from the additive group of its Lie
algebra `𝔱` to `T` written additively. The ambient group `G` need not be commutative. -/
def IsTorus.lieExpAddMonoidHom {T : Subgroup G} (hT : IsTorus T) :
    (lieSubalgebraOfSubgroup (I := I) T).toSubmodule →+ Additive T where
  toFun X := Additive.ofMul
    ⟨lieExp (I := I) (X : LeftInvariantDerivation I G),
      lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT.isClosed X.property⟩
  map_zero' := by simp [lieExp_zero]
  map_add' X Y := by
    have := hT.isMulCommutative
    rw [← ofMul_mul]
    congr 1
    exact Subtype.ext (lieExp_add_of_commute fun t ↦ Subtype.ext_iff.1
      (IsMulCommutative.is_comm.comm
        (⟨_, lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT.isClosed (t • X).property⟩ : T)
        ⟨_, lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT.isClosed (t • Y).property⟩))

variable (I) in
/-- The exponential homomorphism of a torus sends `X ∈ 𝔱` to `exp X ∈ T`. -/
@[simp]
theorem IsTorus.lieExpAddMonoidHom_apply {T : Subgroup G} (hT : IsTorus T)
    (X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    hT.lieExpAddMonoidHom I X = Additive.ofMul
      ⟨lieExp (I := I) (X : LeftInvariantDerivation I G),
        lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT.isClosed X.property⟩ := by
  rw [IsTorus.lieExpAddMonoidHom]
  rfl

variable (I) in
/-- The exponential homomorphism of a torus is surjective: every element of `T` is the
exponential of an element of `𝔱`. -/
theorem IsTorus.lieExpAddMonoidHom_surjective {T : Subgroup G} (hT : IsTorus T) :
    Function.Surjective (hT.lieExpAddMonoidHom I) := by
  intro g
  have hg : ((Additive.toMul g : T) : G) ∈ (T : Set G) := (Additive.toMul g).property
  rw [← hT.image_lieExp_lieSubalgebraOfSubgroup (I := I)] at hg
  obtain ⟨X, hX, hXg⟩ := hg
  refine ⟨⟨X, hX⟩, ?_⟩
  rw [IsTorus.lieExpAddMonoidHom_apply, ← ofMul_toMul g]
  exact congrArg Additive.ofMul (Subtype.ext hXg)

variable (I) in
/-- The exponential homomorphism of a torus is continuous. -/
@[fun_prop]
theorem IsTorus.continuous_lieExpAddMonoidHom {T : Subgroup G} (hT : IsTorus T) :
    Continuous (hT.lieExpAddMonoidHom I) :=
  continuous_ofMul.comp
    (((contMDiff_lieExp (I := I) (G := G)).continuous.comp continuous_subtypeVal).subtype_mk _)

variable (I) in
/-- The exponential homomorphism of a torus is open, by the open mapping theorem for σ-compact
groups: `𝔱` is σ-compact and `T` is compact. -/
theorem IsTorus.isOpenMap_lieExpAddMonoidHom [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsTorus T) :
    IsOpenMap (hT.lieExpAddMonoidHom I) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  exact (hT.lieExpAddMonoidHom I).isOpenMap_of_sigmaCompact
    (hT.lieExpAddMonoidHom_surjective I) (hT.continuous_lieExpAddMonoidHom I)

/-- **A torus is determined by its Lie algebra.** -/
theorem IsTorus.eq_of_lieSubalgebraOfSubgroup_eq {T T' : Subgroup G} (hT : IsTorus T)
    (hT' : IsTorus T')
    (h : lieSubalgebraOfSubgroup (I := I) T = lieSubalgebraOfSubgroup (I := I) T') : T = T' :=
  le_antisymm
    (le_of_lieSubalgebraOfSubgroup_le hT.isClosed hT.isConnected.isPreconnected hT'.isClosed h.le)
    (le_of_lieSubalgebraOfSubgroup_le hT'.isClosed hT'.isConnected.isPreconnected hT.isClosed h.ge)

/-- **A torus whose Lie algebra contains the centralizer of an element is maximal.**
If every derivation commuting with `X` belongs to the Lie algebra of `T`, then `T` is maximal,
even when the ambient Lie group is noncompact or disconnected. -/
theorem IsTorus.isMaximalTorus_of_forall_lie_eq_zero {T : Subgroup G} (hT : IsTorus T)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    IsMaximalTorus T := by
  refine isMaximalTorus_iff.mpr ⟨hT, ?_⟩
  intro S hS hle
  have := hS.isMulCommutative
  refine le_of_lieSubalgebraOfSubgroup_le (I := I) hS.isClosed hS.isConnected.isPreconnected
    hT.isClosed fun Y hY ↦ hX Y ?_
  exact lie_eq_zero_of_mem_lieSubalgebraOfSubgroup
    (lieSubalgebraOfSubgroup_mono hle (hX X (lie_self X))) hY

section Existence

variable (I)
include I

/-- The Lie algebra is finite-dimensional, so its lattice of Lie subalgebras is well-founded; a
local instance for the existence argument below. -/
private noncomputable local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))

omit [T2Space G] in
/-- **Every torus is contained in a maximal torus.** No compactness of `G` is needed. -/
theorem IsTorus.exists_isMaximalTorus_le {T : Subgroup G} (hT : IsTorus T) :
    ∃ T', IsMaximalTorus T' ∧ T ≤ T' := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  -- The lattice of Lie subalgebras of `𝔤` is well-founded, so some torus containing `T` has a
  -- maximal Lie algebra; a torus containing it has the same Lie algebra, hence is equal to it.
  obtain ⟨T', ⟨hT', hle⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun T' : Subgroup G => IsTorus T' ∧ T ≤ T') (lieSubalgebraOfSubgroup (I := I)) ⟨T, hT, le_rfl⟩
  refine ⟨T', ⟨hT', fun T'' hT'' hle' => ?_⟩, hle⟩
  rw [hT'.eq_of_lieSubalgebraOfSubgroup_eq hT'' (le_antisymm (lieSubalgebraOfSubgroup_mono hle')
    (hmax ⟨hT'', hle.trans hle'⟩ (lieSubalgebraOfSubgroup_mono hle')))]

omit [T2Space G] in
/-- **Maximal tori exist.** -/
theorem exists_isMaximalTorus : ∃ T : Subgroup G, IsMaximalTorus T :=
  ((isTorus_bot (G := G)).exists_isMaximalTorus_le I).imp fun _ h => h.1

end Existence

/-- **A torus is a compact connected commutative Lie group** modelled on its Lie algebra: to
prove a statement about a torus `T`, one may assume these structures on `T`. -/
theorem IsTorus.elim {T : Subgroup G} (hT : IsTorus T) {P : Prop}
    (h : ∀ d : EmbeddedLieSubgroupData I T (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      let _ : ChartedSpace (lieSubalgebraOfSubgroup (I := I) T).toSubmodule T := d.chartedSpace
      let _ : LieGroup 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) ∞ T := d.lieGroup
      ∀ [FiniteDimensional ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule]
        [IsTopologicalGroup G] [CompactSpace T] [ConnectedSpace T] [IsMulCommutative T], P) :
    P := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  obtain ⟨d⟩ :=
    nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hT.isClosed
  have _ : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  have _ : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isConnected
  have _ : IsMulCommutative T := hT.isMulCommutative
  exact h d

/-- A torus is isomorphic as a topological group to a product of circles, with one factor for
each dimension of its Lie algebra. The ambient Lie group need not be compact. -/
theorem IsTorus.nonempty_continuousMulEquiv_pi_circle {T : Subgroup G} (hT : IsTorus T) :
    Nonempty (T ≃ₜ* (Fin (Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)) → Circle)) :=
  hT.elim (I := I) fun d => by
    intros
    exact TauCeti.nonempty_continuousMulEquiv_pi_circle
      (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule))

section Involution

variable (I)
include I

/-- **A nontrivial torus contains an involution**: an element `g ≠ 1` with `g ^ 2 = 1`, namely
the element `-1` of a circle factor. -/
theorem IsTorus.exists_sq_eq_one_ne_one {T : Subgroup G} (hT : IsTorus T) (hT1 : T ≠ ⊥) :
    ∃ g ∈ T, g ^ 2 = 1 ∧ g ≠ 1 := by
  obtain ⟨φ⟩ := hT.nonempty_continuousMulEquiv_pi_circle (I := I)
  set d := Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) T)
  -- `T` is nontrivial, so it has at least one circle factor.
  have hd : 0 < d := by
    refine Nat.pos_of_ne_zero fun hd ↦ hT1 ?_
    have : IsEmpty (Fin d) := by
      rw [hd]
      infer_instance
    have : Subsingleton T := φ.toEquiv.subsingleton
    exact T.eq_bot_of_subsingleton
  -- The element `-1` of the first circle factor is an involution of `T`.
  let c : Fin d → Circle := Pi.mulSingle ⟨0, hd⟩ (-1)
  have hc2 : c ^ 2 = 1 := by
    rw [← Pi.mulSingle_pow, neg_one_sq, Pi.mulSingle_one]
  have hc1 : c ≠ 1 := fun h ↦ Circle.neg_ne_self 1 (by
    simpa [c] using congrFun h ⟨0, hd⟩)
  refine ⟨φ.symm c, (φ.symm c).property, ?_, fun h ↦ hc1 ?_⟩
  · rw [← Subgroup.coe_pow, ← map_pow, hc2, map_one, Subgroup.coe_one]
  · rw [← φ.apply_symm_apply c, show φ.symm c = 1 from Subtype.ext h, map_one]

end Involution

section Generator

variable (I)
include I

/-- **A torus has a topological generator**: an element whose closed cyclic subgroup is the
torus. -/
theorem IsTorus.exists_closedZpowers_eq [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsTorus T) : ∃ t ∈ T, closedZpowers t = T :=
  hT.elim (I := I) fun d => by
    intros
    obtain ⟨t, ht⟩ :=
      exists_closedZpowers_eq_top 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (G := T)
    exact ⟨t, t.property, closedZpowers_coe_eq_of_closedZpowers_eq_top hT.isClosed ht⟩

/-- **Kronecker's theorem in the Lie algebra of a torus.** For a torus `T ≤ G` with Lie algebra
`𝔱`, the `X ∈ 𝔱` whose exponential `exp X` is a topological generator of `T` are dense in `𝔱`.
The ambient group `G` need not be commutative or compact. -/
theorem IsTorus.dense_setOf_closedZpowers_lieExp_eq [IsTopologicalGroup G] {T : Subgroup G}
    (hT : IsTorus T) :
    Dense {X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule |
      closedZpowers (lieExp (I := I) (X : LeftInvariantDerivation I G)) = T} := by
  -- The exponential is a continuous homomorphism from `𝔱` onto `T`, open by the open mapping
  -- theorem, so it pulls the dense set of topological generators of `T` back to a dense subset
  -- of `𝔱`.
  have hopen : IsOpenMap fun X ↦ Additive.toMul (hT.lieExpAddMonoidHom I X) :=
    isOpenMap_toMul.comp (hT.isOpenMap_lieExpAddMonoidHom I)
  have hgen : Dense {t : T | closedZpowers t = ⊤} := hT.elim (I := I) fun d ↦ by
    intros
    exact dense_setOfPred_closedZpowers_eq_top
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
  refine (hgen.preimage hopen).mono fun X hX ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, IsTorus.lieExpAddMonoidHom_apply,
    toMul_ofMul] at hX
  exact closedZpowers_coe_eq_of_closedZpowers_eq_top hT.isClosed hX

end Generator

variable [CompactSpace G]

/-- **The centralizer of a maximal torus has the Lie algebra of the torus.** -/
theorem IsMaximalTorus.lieSubalgebraOfSubgroup_centralizer {T : Subgroup G}
    (hT : IsMaximalTorus T) :
    lieSubalgebraOfSubgroup (I := I) (Subgroup.centralizer (T : Set G)) =
      lieSubalgebraOfSubgroup (I := I) T := by
  have := hT.isTorus.isMulCommutative
  refine le_antisymm (fun X hX => ?_)
    (lieSubalgebraOfSubgroup_mono (Subgroup.le_centralizer T))
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [mem_lieSubalgebraOfSubgroup (Set.isClosed_centralizer (T : Set G))] at hX
  rw [mem_lieSubalgebraOfSubgroup hT.isTorus.isClosed]
  -- The one-parameter subgroup of `X` centralizes `T`, so together with `T` it generates a
  -- commutative subgroup whose closure is a torus containing `T`, hence equal to `T`.
  have hcomm : ∀ (t : T) (s : Multiplicative ℝ),
      Commute (T.subtype t) (oneParameterSubgroup (I := I) X s) := by
    intro t s
    obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective s
    rw [oneParameterSubgroup_apply]
    exact Subgroup.mem_centralizer_iff.mp (hX s) t t.property
  let φ : T × Multiplicative ℝ →* G :=
    T.subtype.noncommCoprod (oneParameterSubgroup (I := I) X).toMonoidHom hcomm
  have hφ : Continuous φ := by
    have hcont : Continuous fun p : T × Multiplicative ℝ =>
        (p.1 : G) * oneParameterSubgroup (I := I) X p.2 :=
      (continuous_subtypeVal.comp continuous_fst).mul
        ((oneParameterSubgroup (I := I) X).continuous.comp continuous_snd)
    exact hcont.congr fun p => by
      rw [MonoidHom.noncommCoprod_apply, Subgroup.coe_subtype, ContinuousMonoidHom.coe_toMonoidHom,
        MonoidHom.coe_ofClass]
  have _ : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isTorus.isConnected
  have _ : IsMulCommutative φ.range := by
    rw [MonoidHom.range_eq_map]
    infer_instance
  have hS : IsTorus φ.range.topologicalClosure :=
    isTorus_topologicalClosure <| by
      rw [MonoidHom.coe_range]
      exact (isConnected_range hφ).isPreconnected
  have hTS : T ≤ φ.range.topologicalClosure := fun t ht =>
    Subgroup.le_topologicalClosure _ ⟨(⟨t, ht⟩, 1), by simp [φ]⟩
  intro s
  have hs : lieExp (I := I) (s • X) ∈ φ.range.topologicalClosure :=
    Subgroup.le_topologicalClosure _
      ⟨(1, Multiplicative.ofAdd s), by simp [φ, oneParameterSubgroup_apply]⟩
  rwa [← hT.eq_of_le hS hTS] at hs

/-- **A derivation that brackets to zero with the Lie algebra of a maximal torus lies in it.** -/
theorem IsMaximalTorus.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero {T : Subgroup G}
    (hT : IsMaximalTorus T) {X : LeftInvariantDerivation I G}
    (h : ∀ Y ∈ lieSubalgebraOfSubgroup (I := I) T, ⁅X, Y⁆ = 0) :
    X ∈ lieSubalgebraOfSubgroup (I := I) T := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The one-parameter subgroup of `X` commutes with the exponential image of `Lie(T)`, which is
  -- `T`; so `X` lies in the Lie algebra of the centralizer of `T`, which is `Lie(T)`.
  rw [← hT.lieSubalgebraOfSubgroup_centralizer,
    mem_lieSubalgebraOfSubgroup (Set.isClosed_centralizer (T : Set G))]
  intro s
  rw [Subgroup.mem_centralizer_iff]
  intro t ht
  rw [← hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := I)] at ht
  obtain ⟨Y, hY, rfl⟩ := ht
  exact (commute_lieExp_of_lie_eq_zero (by rw [smul_lie, h Y hY, smul_zero])).symm

/-- **The Lie algebra of a maximal torus is a maximal abelian Lie subalgebra.** -/
theorem IsMaximalTorus.eq_lieSubalgebraOfSubgroup_of_isLieAbelian {T : Subgroup G}
    (hT : IsMaximalTorus T) {𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)} [IsLieAbelian 𝔞]
    (h𝔞 : lieSubalgebraOfSubgroup (I := I) T ≤ 𝔞) : 𝔞 = lieSubalgebraOfSubgroup (I := I) T :=
  le_antisymm
    (fun _ hX => hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero fun _ hY =>
      LieSubalgebra.lie_eq_zero_of_mem hX (h𝔞 hY))
    h𝔞

/-- **The centralizer of the Lie algebra of a maximal torus is that Lie algebra**: a left-invariant
derivation commutes with every element of `𝔱` exactly when it lies in `𝔱`. -/
theorem IsMaximalTorus.iInf_ker_ad_eq {T : Subgroup G} (hT : IsMaximalTorus T) :
    ⨅ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
        LinearMap.ker (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X) =
      (lieSubalgebraOfSubgroup (I := I) T).toSubmodule := by
  have := hT.isTorus.isMulCommutative
  ext Y
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LieAlgebra.ad_apply,
    LieSubalgebra.mem_toSubmodule, Subtype.forall]
  exact ⟨fun h ↦ hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero fun X hX ↦ by
      rw [← lie_skew, h X hX, neg_zero],
    fun hY X hX ↦ lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX hY⟩

/-- **The centre of `𝔤` lies in the Lie algebra of every maximal torus.** A central left-invariant
derivation commutes with `𝔱`, so it lies in `𝔱`. -/
theorem IsMaximalTorus.center_le_lieSubalgebraOfSubgroup {T : Subgroup G} (hT : IsMaximalTorus T) :
    (LieAlgebra.center ℝ (LeftInvariantDerivation I G)).toSubmodule ≤
      (lieSubalgebraOfSubgroup (I := I) T).toSubmodule := fun X hX ↦
  hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero fun Y _ ↦ by
    rw [LieSubmodule.mem_toSubmodule, ← LieAlgebra.self_module_ker_eq_center,
      LieModule.mem_ker] at hX
    exact hX Y

end TauCeti.Lie
