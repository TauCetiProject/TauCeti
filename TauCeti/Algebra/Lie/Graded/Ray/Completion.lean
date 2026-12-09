/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.Graded.Ray.Abelian

/-!
# Completed BCH subgroups on supported rays

A completed label is on a supported ray if its logarithm at each cutoff is supported on the
actual allowed degrees of that ray. Every finite label on the ray is the projection of a
completed label on the same ray. Distinct supported rays have trivial intersection, and the
completed subgroup of an abelian ray is commutative.

The groups give the labels for indexed wall presentations in the sense of Bridgeland,
*Scattering diagrams, Hall algebras and stability conditions*, §§2–3
([arXiv:1603.00416](https://arxiv.org/abs/1603.00416)). The construction adapts
`Mei/Algebra/Lie/BCH/Ray/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex.
-/

public section

namespace TauCeti.PositiveDegrees

open CategoryTheory Opposite

variable {N L : Type*} [AddCommGroup N] [DecidableEq N] [LieRing L] [LieAlgebra ℚ L]
  (d : PositiveDegrees N) (ℒ : N → Submodule ℚ L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

/-- The subgroup of completed BCH labels with logarithm supported on the ray at each cutoff. -/
noncomputable def completedRaySubgroup (w : SupportedRay d) : Subgroup (d.completedBCHGroup ℒ) :=
  ⨅ k : ℕ, (rayLieSubalgebra (d.truncatedGrading ℒ k) w).bchSubgroup.comap
    (CompletedGroup.projection k)

/-- Membership in a completed ray subgroup is checked on the logarithm at every cutoff. -/
@[simp]
theorem mem_completedRaySubgroup_iff {w : SupportedRay d} {g : d.completedBCHGroup ℒ} :
    g ∈ d.completedRaySubgroup ℒ w ↔
      ∀ k, BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g) ∈
        rayLieSubalgebra (d.truncatedGrading ℒ k) w := by
  rw [completedRaySubgroup, Subgroup.mem_iInf]
  exact forall_congr' fun k => Subgroup.mem_comap.trans LieSubalgebra.mem_bchSubgroup

/-- The cutoff logarithm of a completed ray label has a representative in the original ray
Lie algebra. -/
theorem exists_mkQ_eq_log_projection_of_mem_completedRaySubgroup {w : SupportedRay d}
    {g : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRaySubgroup ℒ w) (k : ℕ) :
    ∃ x ∈ rayLieSubalgebra ℒ w, (d.degreeIdeal ℒ k).mkQ x =
      BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g) := by
  have hk := (d.mem_completedRaySubgroup_iff ℒ).mp hg k
  rw [rayLieSubalgebra_def, ← d.map_mkQ_supportedLieSubalgebra ℒ] at hk
  simpa only [LieSubalgebra.mem_map, ← rayLieSubalgebra_def] using hk

/-- The exponential of an element of the ray Lie algebra gives a completed label on that ray. -/
noncomputable def expToCompletedRaySubgroup {w : SupportedRay d} (x : rayLieSubalgebra ℒ w) :
    d.completedRaySubgroup ℒ w := by
  let xProj (k : ℕ) := BCHGroup.exp ((d.degreeIdeal ℒ k).mkQ x)
  refine ⟨⟨xProj, (mem_completedGroup_iff _ _).mpr ?_⟩, ?_⟩
  · intro k l h
    rw [bchTower_map]
    exact (BCHGroup.truncationMap_exp d ℒ h _).trans
      (congrArg BCHGroup.exp (d.truncationMap_mk ℒ h x))
  · refine (d.mem_completedRaySubgroup_iff ℒ).mpr fun k => ?_
    rw [CompletedGroup.projection_apply, BCHGroup.log_exp, rayLieSubalgebra_def,
      ← d.map_mkQ_supportedLieSubalgebra ℒ]
    exact (LieSubalgebra.mem_map _ _ _).mpr ⟨x, (rayLieSubalgebra_def ℒ w) ▸ x.property, rfl⟩

/-- At order `k` a ray exponential projects to the exponential of its quotient class. -/
@[simp]
theorem projection_expToCompletedRaySubgroup {w : SupportedRay d} (x : rayLieSubalgebra ℒ w)
    (k : ℕ) :
    CompletedGroup.projection k (d.expToCompletedRaySubgroup ℒ x : d.completedBCHGroup ℒ) =
      BCHGroup.exp ((d.degreeIdeal ℒ k).mkQ x) := by
  rw [CompletedGroup.projection_apply]
  rfl

/-- Projection maps the completed ray subgroup onto the finite ray subgroup at the cutoff. -/
@[simp]
theorem map_projection_completedRaySubgroup (w : SupportedRay d) (k : ℕ) :
    (d.completedRaySubgroup ℒ w).map
      (CompletedGroup.projection (F := d.bchTower ℒ) k) =
        (rayLieSubalgebra (d.truncatedGrading ℒ k) w).bchSubgroup := by
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact LieSubalgebra.mem_bchSubgroup.mpr ((d.mem_completedRaySubgroup_iff ℒ).mp hg k)
  · intro ha
    have ha' : BCHGroup.log (L := d.truncatedLie ℒ k) a ∈
        rayLieSubalgebra (d.truncatedGrading ℒ k) w := LieSubalgebra.mem_bchSubgroup.mp ha
    rw [rayLieSubalgebra_def, ← d.map_mkQ_supportedLieSubalgebra ℒ] at ha'
    obtain ⟨x, hx, hxa⟩ := (LieSubalgebra.mem_map _ _ _).mp ha'
    let g := d.expToCompletedRaySubgroup ℒ ⟨x, (rayLieSubalgebra_def ℒ w).symm ▸ hx⟩
    refine ⟨g, g.property, ?_⟩
    rw [projection_expToCompletedRaySubgroup, hxa]
    exact BCHGroup.exp_log (L := d.truncatedLie ℒ k) a

/-- Completed labels on distinct supported rays have trivial intersection. -/
theorem disjoint_completedRaySubgroup [HasUniqueDiv N] {w v : SupportedRay d} (hwv : w ≠ v) :
    Disjoint (d.completedRaySubgroup ℒ w) (d.completedRaySubgroup ℒ v) := by
  rw [disjoint_iff_inf_le]
  intro g hg
  rw [Subgroup.mem_bot]
  refine CompletedGroup.ext fun k => ?_
  have h := (disjoint_rayLieSubalgebra (d.truncatedGrading ℒ k) hwv).le_bot
    ⟨(d.mem_completedRaySubgroup_iff ℒ).mp hg.1 k,
      (d.mem_completedRaySubgroup_iff ℒ).mp hg.2 k⟩
  apply (BCHGroup.log (L := d.truncatedLie ℒ k)).injective
  rw [map_one]
  simp only [← SetLike.mem_coe, LieSubalgebra.bot_coe, Set.mem_singleton_iff] at h
  exact h.trans (BCHGroup.log_one (L := d.truncatedLie ℒ k)).symm

/-- Two labels on an abelian ray commute in the completed BCH group. -/
theorem commute_of_mem_completedRaySubgroup {w : SupportedRay d}
    [IsLieAbelian (rayLieSubalgebra ℒ w)]
    {g h : d.completedBCHGroup ℒ} (hg : g ∈ d.completedRaySubgroup ℒ w)
    (hh : h ∈ d.completedRaySubgroup ℒ w) : Commute g h := by
  refine CompletedGroup.ext fun k => ?_
  rw [map_mul, map_mul]
  let a : BCHGroup (d.truncatedLie ℒ k) := CompletedGroup.projection k g
  let b : BCHGroup (d.truncatedLie ℒ k) := CompletedGroup.projection k h
  suffices Commute a b from this.eq
  let K := rayLieSubalgebra (d.truncatedGrading ℒ k) w
  let x : K := ⟨BCHGroup.log a, (d.mem_completedRaySubgroup_iff ℒ).mp hg k⟩
  let y : K := ⟨BCHGroup.log b, (d.mem_completedRaySubgroup_iff ℒ).mp hh k⟩
  have hlie : ⁅BCHGroup.log a, BCHGroup.log b⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero K K x y)
  simpa only [BCHGroup.exp_log] using BCHGroup.commute_exp_of_lie_eq_zero hlie

/-- The completed subgroup of an abelian ray is commutative. -/
instance completedRaySubgroup_isMulCommutative (w : SupportedRay d)
    [IsLieAbelian (rayLieSubalgebra ℒ w)] : IsMulCommutative (d.completedRaySubgroup ℒ w) :=
  IsMulCommutative.of_setLike_mul_comm fun _ hg _ hh =>
    (d.commute_of_mem_completedRaySubgroup ℒ hg hh).eq

/-- On an abelian ray, the exponential of original ray elements is a group homomorphism
from their additive group to the completed ray subgroup. -/
noncomputable def expToCompletedRaySubgroupHom (w : SupportedRay d)
    [IsLieAbelian (rayLieSubalgebra ℒ w)] :
    Multiplicative (rayLieSubalgebra ℒ w) →* d.completedRaySubgroup ℒ w where
  toFun x := d.expToCompletedRaySubgroup ℒ x.toAdd
  map_one' := by
    refine Subtype.ext (CompletedGroup.ext fun k => ?_)
    simp only [Subgroup.coe_one, map_one, projection_expToCompletedRaySubgroup,
      toAdd_one, ZeroMemClass.coe_zero, map_zero]
    exact BCHGroup.exp_zero
  map_mul' x y := by
    refine Subtype.ext (CompletedGroup.ext fun k => ?_)
    simp only [Subgroup.coe_mul, map_mul, projection_expToCompletedRaySubgroup,
      toAdd_mul, AddMemClass.coe_add]
    have h : ⁅(x.toAdd : L), (y.toAdd : L)⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero _ _ x.toAdd y.toAdd)
    have hq : ⁅(d.degreeIdeal ℒ k).mkQ x.toAdd, (d.degreeIdeal ℒ k).mkQ y.toAdd⁆ = 0 := by
      rw [← LieHom.map_lie, h, map_zero]
    exact (congrArg BCHGroup.exp (map_add (d.degreeIdeal ℒ k).mkQ (x.toAdd : L)
      (y.toAdd : L))).trans (BCHGroup.exp_add_of_lie_eq_zero hq)

/-- Evaluation of the abelian ray exponential homomorphism. -/
@[simp]
theorem expToCompletedRaySubgroupHom_apply {w : SupportedRay d}
    [IsLieAbelian (rayLieSubalgebra ℒ w)] (x : rayLieSubalgebra ℒ w) :
    d.expToCompletedRaySubgroupHom ℒ w (Multiplicative.ofAdd x) =
      d.expToCompletedRaySubgroup ℒ x := (rfl)

end TauCeti.PositiveDegrees
