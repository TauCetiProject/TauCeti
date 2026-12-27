/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Lie.Subgroup.Comap
public import Mathlib.GroupTheory.Index
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra.GroupLieAlgebra

/-!
# Period lattices of commutative subgroups and their index under isogenies

Let `K` be a commutative subgroup of a finite-dimensional real Lie group `G`, such as a maximal
torus, with Lie algebra `𝔨 ⊆ 𝔤` (`TauCeti.Lie.lieSubalgebraOfSubgroup`). Elements of `𝔨` bracket to
zero, so the exponential of `G` is additive on `𝔨`
(`TauCeti.Lie.lieExpAddMonoidHomOfSubgroup`), and the **period lattice** of `K`,

`Λ_ℤ(K) = {X ∈ 𝔨 | exp(2π X) = 1} = (2π)⁻¹ (ker(exp) ∩ 𝔨)`

(`TauCeti.Lie.periodLatticeOfSubgroup`), is an additive subgroup of `𝔨`. This is the lattice of
integral cocharacters with which coroots and weights of a torus of a nonabelian group are
compared, read inside the Lie algebra of the ambient group. When `G` itself is commutative it is
the part of the period lattice `TauCeti.periodLattice` of `G` lying in `𝔨`
(`TauCeti.Lie.map_subtype_periodLatticeOfSubgroup`).

Now let `f : G → G'` be a smooth homomorphism whose Lie map `df` is bijective, for instance the
quotient map of a compact connected group by a finite central subgroup, such as `SU(2) → SO(3)`
or `U(n) → U(n) / μ_k`. Let `T' ≤ G'` be a closed subgroup and `T = f⁻¹(T')` its preimage, both
commutative. The Lie map restricts to a linear isomorphism `e : 𝔱 ≃ 𝔱'`
(`TauCeti.Lie.lieSubalgebraOfSubgroupComapEquiv`), with `exp(e X) = f(exp X)`, so `e` carries
`Λ_ℤ(T)` into `Λ_ℤ(T')`
(`TauCeti.Lie.map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_le`).
When `T` is connected the image has index the order of the kernel of `f`:

`[Λ_ℤ(T') : e(Λ_ℤ(T))] = |ker f|`

(`TauCeti.Lie.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup`). Indeed
`Y ↦ exp(2π e⁻¹ Y)` is a homomorphism `Λ_ℤ(T') → ker f`, since `f(exp(2π e⁻¹ Y)) = exp(2π Y) = 1`;
its kernel is `e(Λ_ℤ(T))` by definition; and it is onto, because `ker f ⊆ T` and every element of
the closed connected commutative group `T` is `exp X` for some `X ∈ 𝔱`
(`TauCeti.Lie.image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected`), so that `exp X ∈ ker f`
is the image of `(2π)⁻¹ e X ∈ Λ_ℤ(T')`. In particular `e` maps `Λ_ℤ(T)` onto `Λ_ℤ(T')` exactly
when `f` is injective
(`TauCeti.Lie.map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_eq_iff`).

For `SU(2) → SO(3)`, the diagonal torus `T` of `SU(2)`, with Lie algebra spanned by
`H = diag(i, -i)`, and its image `T'` in `SO(3)`, the lattice `Λ_ℤ(T)` is `ℤ H`, while
`exp(2π · H / 2) = -1` maps to `1`, so `Λ_ℤ(T') = ℤ e(H / 2)`, of index `2 = |{±1}|`.
Connectedness of `T` cannot be dropped: for the projection `ℝ × ℤ/2 → ℝ` and `T' = ℝ`, both period
lattices are zero while the kernel has order two. This is the comparison of the integral
cocharacter lattices of a torus and of its image under a central isogeny, the commutative-group
form of which is `ContinuousMonoidHom.relIndex_map_lieMap_periodLattice`.

## Main definitions

* `TauCeti.Lie.lieExpAddMonoidHomOfSubgroup K`: the exponential on the Lie algebra of a
  commutative subgroup `K`, as a homomorphism to `G` written additively.
* `TauCeti.Lie.periodLatticeOfSubgroup K`: the period lattice `(2π)⁻¹ (ker(exp) ∩ 𝔨)` of `K`.

## Main results

* `TauCeti.Lie.mem_periodLatticeOfSubgroup`: `X ∈ Λ_ℤ(K) ↔ exp(2π X) = 1`.
* `TauCeti.Lie.map_subtype_periodLatticeOfSubgroup`: for commutative `G`, `Λ_ℤ(K) = Λ_ℤ(G) ∩ 𝔨`.
* `TauCeti.Lie.span_periodLatticeOfSubgroup_eq_top`: for compact `K`, `Λ_ℤ(K)` spans `𝔨`.
* `TauCeti.Lie.span_setOf_lieExp_eq_one`: for compact `K`, the elements of `𝔨` with `exp X = 1`
  span `𝔨`.
* `TauCeti.Lie.span_setOf_mulInvariantExp_two_pi_smul_eq_one`: for compact `K`, the period vectors
  span `𝔨`, read in the tangent space `T_1 G`; so a nonzero functional on `𝔨` is nonzero on one of
  them (`TauCeti.Lie.exists_mulInvariantExp_two_pi_smul_eq_one_and_apply_ne_zero`).
* `TauCeti.Lie.relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup`: for a
  homomorphism with bijective Lie map and a connected preimage `T = f⁻¹(T')`,
  `[Λ_ℤ(T') : e(Λ_ℤ(T))] = |ker f|`.
* `TauCeti.Lie.map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_eq_iff`:
  `e(Λ_ℤ(T)) = Λ_ℤ(T')` exactly when `f` is injective.

## References

* B. Conrad and C. Landesman, *Compact Lie Groups*, Appendix Q (central isogenies) and
  Appendix R, §§ R.1–R.2 (integral lattices of tori, roots and coroots).
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter I, § 3, and Chapter V, § 7.
-/

public section

noncomputable section

open Real
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The period lattice of a commutative subgroup -/

section Lattice

variable (K : Subgroup G) [IsMulCommutative K]

/-- The exponential of `G` on the Lie algebra `𝔨` of a commutative subgroup `K`, as a homomorphism
from the additive group of `𝔨` to `G` written additively: elements of `𝔨` bracket to zero, so
`exp(X + Y) = exp X * exp Y`. -/
def lieExpAddMonoidHomOfSubgroup :
    (lieSubalgebraOfSubgroup (I := I) K).toSubmodule →+ Additive G where
  toFun X := Additive.ofMul (lieExp (I := I) (X : LeftInvariantDerivation I G))
  map_zero' := by rw [Submodule.coe_zero, lieExp_zero, ofMul_one]
  map_add' X Y := by
    rw [Submodule.coe_add, lieExp_add_of_lie_eq_zero
      (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup X.property Y.property), ofMul_mul]

@[simp]
theorem lieExpAddMonoidHomOfSubgroup_apply (X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) :
    lieExpAddMonoidHomOfSubgroup K X =
      Additive.ofMul (lieExp (I := I) (X : LeftInvariantDerivation I G)) :=
  (rfl)

/-- The **period lattice** `Λ_ℤ(K) = (2π)⁻¹ (ker(exp) ∩ 𝔨)` of a commutative subgroup `K`: the
elements `X` of its Lie algebra `𝔨` with `exp(2π X) = 1`. -/
def periodLatticeOfSubgroup : AddSubgroup (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  (lieExpAddMonoidHomOfSubgroup K).ker.comap
    (DistribSMul.toAddMonoidHom (lieSubalgebraOfSubgroup (I := I) K).toSubmodule (2 * π))

variable {K} in
/-- Membership in the period lattice of a commutative subgroup: `X ∈ Λ_ℤ(K)` exactly when
`exp(2π X) = 1`. -/
@[simp]
theorem mem_periodLatticeOfSubgroup {X : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule} :
    X ∈ periodLatticeOfSubgroup K ↔
      lieExp (I := I) ((2 * π) • (X : LeftInvariantDerivation I G)) = 1 := by
  rw [periodLatticeOfSubgroup, AddSubgroup.mem_comap, AddMonoidHom.mem_ker,
    DistribSMul.toAddMonoidHom_apply, lieExpAddMonoidHomOfSubgroup_apply, Submodule.coe_smul,
    ofMul_eq_zero]

end Lattice

/-- **The period lattice of a subgroup of a commutative Lie group** is the part of the period
lattice of the group lying in the Lie algebra of the subgroup: `Λ_ℤ(K) = Λ_ℤ(G) ∩ 𝔨`. -/
theorem map_subtype_periodLatticeOfSubgroup [IsMulCommutative G] (K : Subgroup G) :
    (periodLatticeOfSubgroup (I := I) K).map
        (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.subtype.toAddMonoidHom =
      periodLattice I G ⊓ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.toAddSubgroup := by
  ext X
  simp only [AddSubgroup.mem_map, mem_periodLatticeOfSubgroup, LinearMap.toAddMonoidHom_coe,
    Submodule.subtype_apply, AddSubgroup.mem_inf, mem_periodLattice, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨hX, X.property⟩
  · rintro ⟨hX, hXK⟩
    exact ⟨⟨X, hXK⟩, hX, rfl⟩

/-! ### The period vectors of a compact commutative subgroup span its Lie algebra -/

section Compact

variable {K : Subgroup G} [IsMulCommutative K] (hK : IsCompact (K : Set G))
include hK

/-- **The period lattice of a compact commutative subgroup spans its Lie algebra**: for compact
`K`, `Λ_ℤ(K)` spans `𝔨` over `ℝ`. This is the spanning of the period lattice
(`TauCeti.span_periodLattice_eq_top`) of `K`, made a compact commutative Lie group by the
closed-subgroup theorem, pushed into the Lie algebra of `G`. The subgroup `K` need not be
connected. -/
theorem span_periodLatticeOfSubgroup_eq_top :
    Submodule.span ℝ (periodLatticeOfSubgroup (I := I) K :
      Set (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) = ⊤ := by
  -- Through the closed-subgroup theorem, `K` is a compact commutative Lie group modelled on
  -- `Lie(K)`, and the differential of its inclusion identifies its Lie algebra with `Lie(K)`.
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hK.isClosed
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F := (lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  refine Submodule.map_injective_of_injective
    (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.injective_subtype ?_
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨X, -, rfl⟩
    exact X.property
  have hrange := d.range_lieMapSubtypeVal_eq
  dsimp only at hrange
  conv_lhs => rw [← hrange]
  rw [LieHom.range_toSubmodule, ← Submodule.map_top,
    ← span_periodLattice_eq_top (I := 𝓘(ℝ, F)) (G := K), Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨Y, hY, rfl⟩
  refine ⟨⟨_, d.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup Y⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, mem_periodLattice] at hY
  rw [SetLike.mem_coe, mem_periodLatticeOfSubgroup, Submodule.coe_mk, ← map_smul,
    d.lieExp_lieMapSubtypeVal, hY]
  rfl

/-- The period vectors `X ∈ Lie(K)`, with `lieExp (2π X) = 1`, span `Lie(K)`: the image of
`TauCeti.Lie.span_periodLatticeOfSubgroup_eq_top` in the Lie algebra of `G`. -/
private theorem span_setOf_lieExp_two_pi_smul_eq_one :
    Submodule.span ℝ
        {X | X ∈ lieSubalgebraOfSubgroup (I := I) K ∧ lieExp (I := I) ((2 * π) • X) = 1} =
      (lieSubalgebraOfSubgroup (I := I) K).toSubmodule := by
  conv_rhs => rw [← Submodule.range_subtype (lieSubalgebraOfSubgroup (I := I) K).toSubmodule,
    ← Submodule.map_top, ← span_periodLatticeOfSubgroup_eq_top hK, Submodule.map_span]
  congr 1
  ext X
  constructor
  · rintro ⟨hX, hexp⟩
    exact ⟨⟨X, hX⟩, mem_periodLatticeOfSubgroup.2 hexp, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X.property, mem_periodLatticeOfSubgroup.1 hX⟩

/-- **The integral lattice of a compact commutative subgroup spans its Lie algebra**: the elements
`X ∈ Lie(K)` with `lieExp X = 1` span `Lie(K)`. The subgroup `K` need not be connected, so this
applies to a torus and also to the intersection of a torus with a closed subgroup. -/
theorem span_setOf_lieExp_eq_one :
    Submodule.span ℝ {X | X ∈ lieSubalgebraOfSubgroup (I := I) K ∧ lieExp (I := I) X = 1} =
      (lieSubalgebraOfSubgroup (I := I) K).toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr fun X hX => hX.1) ?_
  refine (span_setOf_lieExp_two_pi_smul_eq_one hK).ge.trans ?_
  rw [← Submodule.span_smul_eq_of_isUnit _ (2 * π) (Ne.isUnit two_pi_pos.ne')]
  refine Submodule.span_mono ?_
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨(lieSubalgebraOfSubgroup (I := I) K).smul_mem _ hX.1, hX.2⟩

/-- **The period vectors of a compact commutative subgroup span its Lie algebra**, read in the
tangent space `𝔤 = T_1 G`: the image `𝔨 ⊆ 𝔤` of the Lie algebra of `K` is spanned by the `ζ ∈ 𝔨`
with `exp(2π ζ) = 1`. This is the spanning of the period lattice
(`TauCeti.span_periodLattice_eq_top`) of `K`, made a compact commutative Lie group by the
closed-subgroup theorem, pushed into `𝔤`. -/
theorem span_setOf_mulInvariantExp_two_pi_smul_eq_one {k : Submodule ℝ (GroupLieAlgebra I G)}
    (hk : k = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) :
    Submodule.span ℝ
      {ζ | ζ ∈ k ∧ mulInvariantExp (I := I) (G := G) ((2 * π) • ζ) = 1} = k := by
  subst hk
  refine le_antisymm (Submodule.span_le.mpr fun ζ hζ ↦ hζ.1) ?_
  conv_lhs => rw [← span_setOf_lieExp_two_pi_smul_eq_one hK, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨X, hX, rfl⟩
  refine ⟨Submodule.mem_map_of_mem hX.1, ?_⟩
  rw [← map_smul]
  simpa only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply, ← lieExp_eq_mulInvariantExp] using hX.2

/-- **A nonzero functional on the Lie algebra of a compact commutative subgroup does not vanish on
every period vector**: for `a ≠ 0` on the image `𝔨 ⊆ 𝔤` of the Lie algebra of `K`, there is
`ξ ∈ 𝔨` with `exp(2π ξ) = 1` and `a ξ ≠ 0`. -/
theorem exists_mulInvariantExp_two_pi_smul_eq_one_and_apply_ne_zero
    {k : Submodule ℝ (GroupLieAlgebra I G)}
    (hk : k = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {a : Module.Dual ℝ k} (ha : a ≠ 0) : ∃ ξ : k,
      mulInvariantExp (I := I) (G := G) ((2 * π) • (ξ : GroupLieAlgebra I G)) = 1 ∧ a ξ ≠ 0 := by
  by_contra! hcon
  refine ha (LinearMap.ext fun q ↦ ?_)
  have hle : k ≤ (LinearMap.ker a).map k.subtype := by
    conv_lhs => rw [← span_setOf_mulInvariantExp_two_pi_smul_eq_one hK hk]
    exact Submodule.span_le.2 fun ζ hζ ↦ ⟨⟨ζ, hζ.1⟩, hcon ⟨ζ, hζ.1⟩ hζ.2, rfl⟩
  obtain ⟨q', hq', hqq'⟩ := hle q.property
  exact Subtype.ext hqq' ▸ hq'

end Compact

/-! ### The index of the period lattice under a homomorphism with bijective Lie map -/

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G']
  (f : ContMDiffMonoidMorphism I I' ∞ G G') (hf : Function.Bijective (lieMap f))
  {T' : Subgroup G'} (hT' : IsClosed (T' : Set G'))
  [IsMulCommutative T'] [IsMulCommutative (T'.comap f.toMonoidHom)]

omit [IsMulCommutative (T'.comap f.toMonoidHom)] in
/-- The restriction `e : 𝔱 ≃ 𝔱'` of the Lie map of `f` sends `X` into the period lattice of `T'`
exactly when `f(exp(2π X)) = 1`. -/
theorem lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff
    (X : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule) :
    lieSubalgebraOfSubgroupComapEquiv f hf hT' X ∈ periodLatticeOfSubgroup T' ↔
      f (lieExp (I := I) ((2 * π) • (X : LeftInvariantDerivation I G))) = 1 := by
  rw [mem_periodLatticeOfSubgroup, ← Submodule.coe_smul, ← map_smul,
    lieExp_lieSubalgebraOfSubgroupComapEquiv, Submodule.coe_smul]

/-- The restriction `e : 𝔱 ≃ 𝔱'` of the Lie map of `f` carries the period lattice of
`T = f⁻¹(T')` into that of `T'`. -/
theorem map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_le :
    (periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom ≤
      periodLatticeOfSubgroup T' := by
  rintro _ ⟨X, hX, rfl⟩
  rw [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
    lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff,
    mem_periodLatticeOfSubgroup.1 hX, map_one]

/-- The homomorphism `Y ↦ exp(2π e⁻¹ Y)` from the Lie algebra of `T'` to `G`, written additively,
whose kernel is the image of the period lattice of `T = f⁻¹(T')` and which maps the period lattice
of `T'` onto the kernel of `f`. -/
private def periodKernelMap :
    (lieSubalgebraOfSubgroup (I := I') T').toSubmodule →+ Additive G :=
  (lieExpAddMonoidHomOfSubgroup (T'.comap f.toMonoidHom)).comp
    ((lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap.comp
      ((2 * π) • LinearMap.id)).toAddMonoidHom

omit [IsMulCommutative T'] in
private theorem periodKernelMap_apply (Y : (lieSubalgebraOfSubgroup (I := I') T').toSubmodule) :
    periodKernelMap f hf hT' Y = Additive.ofMul (lieExp (I := I)
      ((2 * π) • ((lieSubalgebraOfSubgroupComapEquiv f hf hT').symm Y :
        LeftInvariantDerivation I G))) := by
  simp [periodKernelMap]

omit [IsMulCommutative T'] in
/-- The kernel of `Y ↦ exp(2π e⁻¹ Y)` is the image `e(Λ_ℤ(T))` of the period lattice of `T`. -/
private theorem ker_periodKernelMap :
    (periodKernelMap f hf hT').ker =
      (periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom := by
  ext Y
  rw [AddMonoidHom.mem_ker, periodKernelMap_apply, ofMul_eq_zero,
    ← (lieSubalgebraOfSubgroupComapEquiv f hf hT').apply_symm_apply Y]
  simp only [LinearEquiv.symm_apply_apply, AddSubgroup.mem_map, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
    mem_periodLatticeOfSubgroup]

/-- If `T = f⁻¹(T')` is connected, `Y ↦ exp(2π e⁻¹ Y)` maps the period lattice of `T'` onto the
kernel of `f`. -/
private theorem map_periodKernelMap_periodLatticeOfSubgroup
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) :
    (periodLatticeOfSubgroup T').map (periodKernelMap f hf hT') =
      f.toMonoidHom.ker.toAddSubgroup := by
  ext g
  rw [AddSubgroup.mem_map, Additive.mem_toAddSubgroup, MonoidHom.mem_ker,
    ContMDiffMonoidMorphism.coe_toMonoidHom]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [← (lieSubalgebraOfSubgroupComapEquiv f hf hT').apply_symm_apply Y,
      lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff] at hY
    rwa [periodKernelMap_apply, toMul_ofMul]
  · intro hg
    -- The kernel of `f` lies in the closed connected commutative group `T`, whose elements are
    -- exponentials of its Lie algebra.
    have hT : g.toMul ∈ (T'.comap f.toMonoidHom : Set G) := by
      rw [SetLike.mem_coe, Subgroup.mem_comap, ContMDiffMonoidMorphism.coe_toMonoidHom, hg]
      exact T'.one_mem
    rw [← image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected (I := I)
      (hT'.preimage f.contMDiff_toFun.continuous) hconn] at hT
    obtain ⟨X, hX, hXg⟩ := hT
    refine ⟨(2 * π)⁻¹ • lieSubalgebraOfSubgroupComapEquiv f hf hT' ⟨X, hX⟩, ?_, ?_⟩
    · rw [← map_smul, lieSubalgebraOfSubgroupComapEquiv_mem_periodLatticeOfSubgroup_iff,
        Submodule.coe_smul, smul_inv_smul₀ two_pi_pos.ne', hXg, hg]
    · rw [periodKernelMap_apply, map_smul, LinearEquiv.symm_apply_apply, Submodule.coe_smul,
        smul_inv_smul₀ two_pi_pos.ne', hXg, ofMul_toMul]

/-- **The index of the period lattice under an isogeny.** Let `f : G → G'` be a smooth
homomorphism with bijective Lie map, `T' ≤ G'` a closed subgroup, and `T = f⁻¹(T')`, with `T` and
`T'` commutative and `T` connected. Then the restriction `e : 𝔱 ≃ 𝔱'` of the Lie map carries the
period lattice of `T` onto a subgroup of index `|ker f|` of the period lattice of `T'`. In
particular the index is finite exactly when the kernel of `f` is finite. -/
theorem relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) :
    ((periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom).relIndex
        (periodLatticeOfSubgroup T') =
      Nat.card f.toMonoidHom.ker := by
  rw [← ker_periodKernelMap, AddSubgroup.relIndex_ker,
    map_periodKernelMap_periodLatticeOfSubgroup f hf hT' hconn]
  exact Nat.card_congr (Additive.toMul.subtypeEquiv fun g ↦ Additive.mem_toAddSubgroup _ g)

/-- The restriction `e : 𝔱 ≃ 𝔱'` of the Lie map of `f` maps the period lattice of the connected
group `T = f⁻¹(T')` onto the period lattice of `T'` exactly when `f` is injective. -/
theorem map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_eq_iff
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) :
    (periodLatticeOfSubgroup (I := I) (T'.comap f.toMonoidHom)).map
        (lieSubalgebraOfSubgroupComapEquiv f hf hT').toLinearMap.toAddMonoidHom =
      periodLatticeOfSubgroup T' ↔ Function.Injective f := by
  rw [← f.coe_toMonoidHom, ← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one,
    ← relIndex_map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup f hf hT' hconn,
    AddSubgroup.relIndex_eq_one]
  exact ⟨fun h ↦ h.ge, fun h ↦
    (map_lieSubalgebraOfSubgroupComapEquiv_periodLatticeOfSubgroup_le f hf hT').antisymm h⟩

end Comap

end TauCeti.Lie
