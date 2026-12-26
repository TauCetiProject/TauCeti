/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Ideal
public import TauCeti.Geometry.Lie.Subgroup.Immersed.Normal
import TauCeti.Algebra.Lie.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# Centralizers of connected immersed subgroups, and closed ideal subgroups

Let `G` be a second-countable finite-dimensional real Lie group with Lie algebra `𝔤`, and let
`K_S` be the connected immersed subgroup with Lie algebra `S ≤ 𝔤`
(`LieSubalgebra.integralLeafSubgroup`). An element of `G` centralizes `K_S` exactly when its adjoint
action fixes `S` pointwise, and the Lie algebra of the centralizer of `K_S` is the centralizer of
`S` in `𝔤`. So `K_S` and `K_T` commute exactly when `⁅S, T⁆ = 0`.

The identity component of a closed subgroup `Q` is the connected immersed subgroup with the same Lie
algebra (`TauCeti.Lie.ambientConnectedComponentOfOne_eq_integralLeafSubgroup`). Applied to the
centralizer of `K_𝔟`, for an ideal `𝔟`, this shows that the connected immersed subgroup of the
centralizer of `𝔟` in `𝔤` is closed. If `𝔤 = 𝔞 ⊕ 𝔟` for two ideals and `𝔟` has trivial centre, then
`𝔞` is the centralizer of `𝔟`, so `K_𝔞` is closed. This holds for every ideal `𝔞` of a semisimple
Lie algebra, and for the centre `𝔞 = 𝔷` of a reductive one `𝔤 = 𝔷 ⊕ ⁅𝔤, 𝔤⁆`. In general the
subgroup of an ideal need not be closed: a line of irrational slope in the torus `ℝ² / ℤ²` is dense.

## Main results

* `LieSubalgebra.mem_centralizer_integralLeafSubgroup_iff`: the centralizer of `K_S` consists of the
  elements whose adjoint action fixes `S` pointwise.
* `LieSubalgebra.integralLeafSubgroup_le_centralizer_iff`: `K_S` and `K_T` commute exactly when `S`
  and `T` bracket to zero.
* `LieIdeal.lieSubalgebraOfSubgroup_centralizer_integralLeafSubgroup`: the Lie algebra of the
  centralizer of `K_𝔞` is the centralizer of `𝔞`.
* `LieIdeal.isClosed_integralLeafSubgroup_of_isCompl` and `LieIdeal.isClosed_integralLeafSubgroup`:
  the closed cases described above.

## References

* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer (2012), for the Lie
  algebra of a subgroup.
* A. Kirillov Jr., *An Introduction to Lie Groups and Lie Algebras*, Cambridge Studies in
  Advanced Mathematics 113 (2008), Theorem 3.19(2), for normal subgroups and ideals.
-/

public section

open LieAlgebra TauCeti TauCeti.Lie
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

universe w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]

namespace LieSubalgebra

/-- An element centralizes the integral leaf subgroup of `S` exactly when its adjoint action fixes
`S` pointwise. -/
theorem mem_centralizer_integralLeafSubgroup_iff
    {S : LieSubalgebra ℝ (LeftInvariantDerivation I G)} {g : G} :
    g ∈ Subgroup.centralizer (S.integralLeafSubgroup (I := I) : Set G) ↔
      ∀ X ∈ S, Ad (I := I) g X = X := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine ⟨fun hg X hX ↦ Ad_apply_eq_self_of_mem_centralizer hg
    (S.lieSubalgebraOfSubgroup_integralLeafSubgroup.symm ▸ hX), fun h ↦ ?_⟩
  -- It is enough to commute with the exponentials of `S`, which generate the subgroup.
  rw [integralLeafSubgroup_eq_closure_lieExp_image, Subgroup.centralizer_closure,
    Subgroup.mem_centralizer_iff]
  rintro _ ⟨X, hX, rfl⟩
  have hconj := conj_lieExp (I := I) g X
  rw [h X hX] at hconj
  exact (mul_inv_eq_iff_eq_mul.mp hconj).symm

/-- A derivation lies in the Lie algebra of the centralizer of the integral leaf subgroup of `S`
exactly when it brackets to zero with `S`. -/
theorem mem_lieSubalgebraOfSubgroup_centralizer_integralLeafSubgroup_iff [T2Space G]
    {S : LieSubalgebra ℝ (LeftInvariantDerivation I G)} {X : LeftInvariantDerivation I G} :
    X ∈ lieSubalgebraOfSubgroup (I := I)
        (Subgroup.centralizer (S.integralLeafSubgroup (I := I) : Set G)) ↔
      ∀ Y ∈ S, ⁅X, Y⁆ = 0 := by
  refine ⟨fun hX Y hY ↦ lie_eq_zero_of_mem_lieSubalgebraOfSubgroup_centralizer hX
    (S.lieSubalgebraOfSubgroup_integralLeafSubgroup.symm ▸ hY), fun h ↦ ?_⟩
  exact mem_lieSubalgebraOfSubgroup_of_forall fun t ↦
    mem_centralizer_integralLeafSubgroup_iff.mpr fun Y hY ↦
      Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (h Y hY) t

/-- **Commuting connected immersed subgroups.** The integral leaf subgroups of `S` and `T` commute
exactly when `S` and `T` bracket to zero. -/
theorem integralLeafSubgroup_le_centralizer_iff
    {S T : LieSubalgebra ℝ (LeftInvariantDerivation I G)} :
    S.integralLeafSubgroup (I := I) ≤
        Subgroup.centralizer (T.integralLeafSubgroup (I := I) : Set G) ↔
      ∀ X ∈ S, ∀ Y ∈ T, ⁅X, Y⁆ = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [gc_integralLeafSubgroup_lieSubalgebraOfSubgroup.le_iff_le]
  exact forall₂_congr fun X _ ↦ mem_lieSubalgebraOfSubgroup_centralizer_integralLeafSubgroup_iff

end LieSubalgebra

namespace LieIdeal

variable {𝔞 𝔟 : LieIdeal ℝ (LeftInvariantDerivation I G)}

/-- The Lie algebra of the centralizer of the integral leaf subgroup of an ideal `𝔞` is the
centralizer of `𝔞`. -/
theorem lieSubalgebraOfSubgroup_centralizer_integralLeafSubgroup [T2Space G]
    (𝔞 : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    lieSubalgebraOfSubgroup (I := I) (Subgroup.centralizer
        ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup
          (I := I) : Set G)) =
      (LieModule.ker ℝ (LeftInvariantDerivation I G) 𝔞 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)) := by
  ext X
  rw [LieSubalgebra.mem_lieSubalgebraOfSubgroup_centralizer_integralLeafSubgroup_iff,
    mem_toLieSubalgebra, mem_module_ker_iff]
  simp only [mem_toLieSubalgebra]

/-- The identity component of the centralizer of the integral leaf subgroup of an ideal `𝔞` is the
integral leaf subgroup of the centralizer of `𝔞`. -/
theorem ambientConnectedComponentOfOne_centralizer_integralLeafSubgroup [IsTopologicalGroup G]
    (𝔞 : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    (Subgroup.centralizer ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup
        (I := I) : Set G)).ambientConnectedComponentOfOne =
      (LieModule.ker ℝ (LeftInvariantDerivation I G) 𝔞 :
        LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup (I := I) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rw [ambientConnectedComponentOfOne_eq_integralLeafSubgroup (I := I) (Set.isClosed_centralizer _),
    lieSubalgebraOfSubgroup_centralizer_integralLeafSubgroup]

/-- The integral leaf subgroup of the centralizer of an ideal is closed. -/
theorem isClosed_integralLeafSubgroup_module_ker (𝔞 : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    IsClosed ((LieModule.ker ℝ (LeftInvariantDerivation I G) 𝔞 :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup (I := I) : Set G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [← ambientConnectedComponentOfOne_centralizer_integralLeafSubgroup]
  exact Subgroup.isClosed_ambientConnectedComponentOfOne (Set.isClosed_centralizer _)

/-- **Direct summands integrate to closed subgroups.** If a Lie algebra is the direct sum of two
ideals `𝔞` and `𝔟`, and `𝔟` has trivial centre, then the integral leaf subgroup of `𝔞` is closed. -/
theorem isClosed_integralLeafSubgroup_of_isCompl (h : IsCompl 𝔞 𝔟) (h𝔟 : center ℝ 𝔟 = ⊥) :
    IsClosed ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup
      (I := I) : Set G) :=
  module_ker_eq_of_isCompl h h𝔟 ▸ isClosed_integralLeafSubgroup_module_ker 𝔟

/-- **Ideals of a semisimple Lie algebra integrate to closed subgroups.** -/
theorem isClosed_integralLeafSubgroup [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    (𝔞 : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    IsClosed ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup
      (I := I) : Set G) :=
  isClosed_integralLeafSubgroup_of_isCompl isCompl_compl
    (center_eq_bot_of_isCompl isCompl_compl (center_eq_bot ℝ _))

end LieIdeal

namespace TauCeti.Lie

/-- **Normal connected subgroups of a semisimple Lie group are closed.** In a second-countable Lie
group with semisimple Lie algebra, every normal connected immersed Lie subgroup is closed. The group
itself need not be connected; if it is, second countability is automatic
(`LieGroup.secondCountableTopology_of_preconnectedSpace`). -/
theorem IsImmersedLieSubgroup.isClosed_of_normal [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    {K : Subgroup G} (hK : IsImmersedLieSubgroup (I := I) K) [K.Normal] :
    IsClosed (K : Set G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨𝔞, h𝔞⟩ := exists_lieIdeal_eq_lieSubalgebraOfSubgroup_of_normal (I := I) K
  rw [← hK.integralLeafSubgroup_lieSubalgebraOfSubgroup, ← h𝔞]
  exact 𝔞.isClosed_integralLeafSubgroup

end TauCeti.Lie
