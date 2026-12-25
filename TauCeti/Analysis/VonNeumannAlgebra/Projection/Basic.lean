/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Nonneg.Basic
public import Mathlib.Order.CompleteSublattice
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.VonNeumannAlgebra.Factor
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice
import Mathlib.Algebra.Order.Star.Projection
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Topology.Algebra.Module.ClosedSubmodule
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# The projection lattice in von Neumann algebras

An orthogonal projection `U.starProjection` onto a closed subspace `U ≤ H` belongs to a concrete von
Neumann algebra `M` if and only if `U` is invariant under `M.commutant`
(`VonNeumannAlgebra.IsStarProjection.mem_iff`). Since `M.commutant` is closed under adjoints, its
invariant subspaces are closed under orthogonal complements, arbitrary intersections, and closed
linear spans (`VonNeumannAlgebra.starProjection_iInf_mem`,
`VonNeumannAlgebra.starProjection_topologicalClosure_iSup_mem`). Consequently, the closed subspaces
whose orthogonal projections lie in `M` form a complete sublattice
`VonNeumannAlgebra.Projection.closedProjectionSublattice M` of `ClosedSubmodule ℂ H`, and the
bundled star projections `M.Projection` inherit a complete ortholattice structure ordered by the
Loewner order — equivalently by inclusion of ranges:

* the meet `p ⊓ q` (and `⨅ i, p i`) is the orthogonal projection onto the intersection of ranges;
* the join `p ⊔ q` (and `⨆ i, p i`) is the orthogonal projection onto the closed linear span of
  ranges;
* the join of two projections with orthogonal ranges is their sum
  (`VonNeumannAlgebra.Projection.coe_sup_of_mul_eq_zero`), and so is the join of finitely many
  pairwise orthogonal ones (`VonNeumannAlgebra.Projection.coe_finset_sup_of_pairwise`); if every
  member of one family has
  range orthogonal to every member of another, their joins have orthogonal ranges
  (`VonNeumannAlgebra.Projection.iSup_mul_iSup_eq_zero`);
* the orthocomplement `pᶜ` is `1 - p`, projecting onto `(range p)ᗮ`, satisfying De Morgan's laws via
  the order isomorphism `VonNeumannAlgebra.Projection.complOrderIso`;
* inclusions `M ≤ N` induce order embeddings `VonNeumannAlgebra.Projection.inclusion hMN` and
  complete lattice homomorphisms `VonNeumannAlgebra.Projection.inclusionHom hMN` preserving
  complements and all lattice operations;
* unitaries `u ∈ M` act as order automorphisms `VonNeumannAlgebra.Projection.unitaryConjOrderIso`
  preserving complements.

A central projection lies in the center `M ⊓ M.commutant`; equivalently, it is a star projection
in `M` that commutes with every member of `M`.

## Main declarations

* `VonNeumannAlgebra.IsCentralProjection`,
  `VonNeumannAlgebra.isCentralProjection_iff_forall_commute`: star projections in the center,
  characterized by commutation with every member of `M`.
* `VonNeumannAlgebra.IsFactor.isCentralProjection_iff`: the central projections of a factor are
  `0` and `1`.
* `VonNeumannAlgebra.isCentralProjection_iff_exists_projection`: the correspondence with bundled
  projections of `M ⊓ M.commutant`.
* `VonNeumannAlgebra.starProjection_iInf_mem`,
  `VonNeumannAlgebra.starProjection_topologicalClosure_iSup_mem`: lattice closure of orthogonal
  projections in `M`.
* `VonNeumannAlgebra.Projection`, `VonNeumannAlgebra.Projection.closedProjectionSublattice`,
  `VonNeumannAlgebra.Projection.closedRangeOrderIso`,
  `VonNeumannAlgebra.Projection.closedRangeHom`: bundled star projections in `M` and the
  complete-sublattice isomorphism with invariant closed subspaces.
* `VonNeumannAlgebra.Projection.complOrderIso`: orthocomplementation as an order isomorphism
  `M.Projection ≃o M.Projectionᵒᵈ`, yielding binary, indexed, and set-indexed De Morgan laws.
* `VonNeumannAlgebra.Projection.inclusion`, `VonNeumannAlgebra.Projection.inclusionHom`: order
  embedding and complete lattice homomorphism `M.Projection → N.Projection` for `M ≤ N`.
* `VonNeumannAlgebra.Projection.unitaryConjOrderIso`: unitary conjugation order automorphism on
  `M.Projection`.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  §2.5 and §5.5.
* M. Takesaki, *Theory of Operator Algebras I*, Proposition II.3.6.
-/

public section

open scoped InnerProduct

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A central projection of `M` is a star projection `z` in both `M` and `M.commutant`. -/
def IsCentralProjection (M : VonNeumannAlgebra H) (z : H →L[ℂ] H) : Prop :=
  IsStarProjection z ∧ z ∈ M ∧ z ∈ M.commutant

/-- Central projections of `M` are exactly the star projections in its center. -/
theorem isCentralProjection_iff_mem_inf_commutant (M : VonNeumannAlgebra H) (z : H →L[ℂ] H) :
    M.IsCentralProjection z ↔ IsStarProjection z ∧ z ∈ M ⊓ M.commutant :=
  and_congr Iff.rfl mem_inf.symm

namespace IsCentralProjection

variable {M : VonNeumannAlgebra H} {z w : H →L[ℂ] H}

/-- A central projection is a star projection. -/
theorem isStarProjection (hz : M.IsCentralProjection z) : IsStarProjection z :=
  hz.1

/-- A central projection of `M` belongs to `M`. -/
theorem mem (hz : M.IsCentralProjection z) : z ∈ M :=
  hz.2.1

/-- A central projection of `M` belongs to the commutant of `M`. -/
theorem mem_commutant (hz : M.IsCentralProjection z) : z ∈ M.commutant :=
  hz.2.2

/-- A central projection of `M` commutes with every operator in `M`. -/
theorem commute (hz : M.IsCentralProjection z) {x : H →L[ℂ] H} (hx : x ∈ M) : Commute z x :=
  ((commute_iff_eq x z).2 (mem_commutant_iff.1 hz.mem_commutant x hx)).symm

/-- The orthocomplement `1 - z` of a central projection is central. -/
theorem one_sub (hz : M.IsCentralProjection z) : M.IsCentralProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, sub_mem (one_mem M) hz.mem,
    sub_mem (one_mem M.commutant) hz.mem_commutant⟩

/-- The product of two central projections of `M` is central. -/
protected theorem mul (hz : M.IsCentralProjection z) (hw : M.IsCentralProjection w) :
    M.IsCentralProjection (z * w) :=
  ⟨hz.isStarProjection.mul hw.isStarProjection (hz.commute hw.mem), mul_mem hz.mem hw.mem,
    mul_mem hz.mem_commutant hw.mem_commutant⟩

/-- Multiplying by a central projection `z` of `M` is monotone on `M`: if `x ≤ y` in `M`, then
`z * x ≤ z * y`, as `z * (y - x)` is a product of commuting positive operators. -/
theorem mul_le_mul_right (hz : M.IsCentralProjection z) {x y : H →L[ℂ] H} (hx : x ∈ M)
    (hy : y ∈ M) (h : x ≤ y) : z * x ≤ z * y := by
  rw [← sub_nonneg, ← mul_sub]
  exact Commute.mul_nonneg hz.isStarProjection.nonneg (sub_nonneg.2 h) (hz.commute (sub_mem hy hx))

end IsCentralProjection

/-- The zero operator is a central projection. -/
@[simp]
theorem isCentralProjection_zero (M : VonNeumannAlgebra H) : M.IsCentralProjection 0 :=
  ⟨IsStarProjection.zero _, zero_mem M, zero_mem M.commutant⟩

/-- The identity operator is a central projection. -/
@[simp]
theorem isCentralProjection_one (M : VonNeumannAlgebra H) : M.IsCentralProjection 1 :=
  ⟨IsStarProjection.one _, one_mem M, one_mem M.commutant⟩

/-- An operator `z` is a central projection of `M` exactly when it is a star projection in `M`
that commutes with every member of `M`. -/
theorem isCentralProjection_iff_forall_commute (M : VonNeumannAlgebra H) (z : H →L[ℂ] H) :
    M.IsCentralProjection z ↔ IsStarProjection z ∧ z ∈ M ∧ ∀ x ∈ M, Commute z x :=
  ⟨fun hz ↦ ⟨hz.isStarProjection, hz.mem, fun _ hx ↦ hz.commute hx⟩,
    fun ⟨hz, hzM, h⟩ ↦ ⟨hz, hzM, mem_commutant_iff.2 fun x hx ↦ (h x hx).symm.eq⟩⟩

/-- The only central projections of a factor are `0` and `1`. -/
theorem IsFactor.isCentralProjection_iff {M : VonNeumannAlgebra H} (hM : M.IsFactor)
    {z : H →L[ℂ] H} : M.IsCentralProjection z ↔ z = 0 ∨ z = 1 := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hM.exists_eq_smul_one hz.mem hz.mem_commutant
    have h := hz.isStarProjection.isIdempotentElem.eq
    rw [smul_mul_smul_comm, mul_one] at h
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (smul_left_injective ℂ hM.one_ne_zero h) with
      rfl | rfl
    · exact Or.inl (zero_smul ℂ _)
    · exact Or.inr (one_smul ℂ _)
  · rintro (rfl | rfl)
    exacts [M.isCentralProjection_zero, M.isCentralProjection_one]

/-! ### Invariant closed subspaces and orthogonal projections in `M` -/

section SubspaceProjections

/-- If a subspace `U` is invariant under `M.commutant`, then so is its orthogonal complement `Uᗮ`.
-/
theorem orthogonal_mem_invtSubmodule_commutant {M : VonNeumannAlgebra H} {U : Submodule ℂ H}
    (hU : ∀ y ∈ M.commutant, U ∈ Module.End.invtSubmodule y) :
    ∀ y ∈ M.commutant, Uᗮ ∈ Module.End.invtSubmodule y := by
  intro y hy
  have hstar : U ∈ Module.End.invtSubmodule (y†).toLinearMap := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hU (star y) (star_mem hy)
  exact y.orthogonal_mem_invtSubmodule hstar

/-- If `U.starProjection ∈ M`, then `Uᗮ.starProjection ∈ M`. -/
theorem starProjection_orthogonal_mem {M : VonNeumannAlgebra H} {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] (hU : U.starProjection ∈ M) :
    Uᗮ.starProjection ∈ M := by
  rw [U.starProjection_orthogonal']
  exact sub_mem (one_mem M) hU

/-- `Uᗮ.starProjection ∈ M` if and only if `U.starProjection ∈ M`. -/
@[simp]
theorem starProjection_orthogonal_mem_iff {M : VonNeumannAlgebra H} {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] :
    Uᗮ.starProjection ∈ M ↔ U.starProjection ∈ M :=
  ⟨fun h => by simpa only [Submodule.orthogonal_orthogonal] using starProjection_orthogonal_mem h,
    starProjection_orthogonal_mem⟩

/-- The orthogonal projection onto an intersection of closed subspaces whose projections lie in `M`
again lies in `M`. -/
theorem starProjection_iInf_mem {ι : Sort*} {M : VonNeumannAlgebra H} (U : ι → ClosedSubmodule ℂ H)
    (hU : ∀ i, (U i).toSubmodule.starProjection ∈ M) :
    (⨅ i, U i : ClosedSubmodule ℂ H).toSubmodule.starProjection ∈ M := by
  rw [IsStarProjection.mem_iff isStarProjection_starProjection M, Submodule.range_starProjection,
    ClosedSubmodule.toSubmodule_iInf]
  intro y hy
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro ξ hξ
  rw [Submodule.mem_iInf] at hξ ⊢
  intro i
  have hi := (IsStarProjection.mem_iff isStarProjection_starProjection M).1 (hU i) y hy
  rw [Submodule.range_starProjection] at hi
  exact hi (hξ i)

/-- The orthogonal projection onto the closed span of a family of closed subspaces whose projections
lie in `M` again lies in `M`. -/
theorem starProjection_topologicalClosure_iSup_mem {ι : Sort*} {M : VonNeumannAlgebra H}
    (U : ι → ClosedSubmodule ℂ H) (hU : ∀ i, (U i).toSubmodule.starProjection ∈ M) :
    (⨆ i, U i : ClosedSubmodule ℂ H).toSubmodule.starProjection ∈ M := by
  rw [IsStarProjection.mem_iff isStarProjection_starProjection M, Submodule.range_starProjection,
    ClosedSubmodule.toSubmodule_iSup, Submodule.toSubmodule_closure]
  refine fun y hy => Submodule.topologicalClosure_mem_invtSubmodule ?_
  rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_iSup]
  refine iSup_le fun i => ?_
  have hi := (IsStarProjection.mem_iff isStarProjection_starProjection M).1 (hU i) y hy
  rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule_iff_map_le] at hi
  exact hi.trans (le_iSup (fun j => (U j).toSubmodule) i)

end SubspaceProjections

/-! ### The complete ortholattice `VonNeumannAlgebra.Projection M` -/

/-- Bundled star projections belonging to a concrete von Neumann algebra `M`. -/
@[ext]
structure Projection (M : VonNeumannAlgebra H) where
  /-- The underlying bounded operator on `H`. -/
  val : H →L[ℂ] H
  /-- The operator is a star projection (`p * p = p` and `star p = p`). -/
  isStarProjection' : IsStarProjection val
  /-- The operator belongs to `M`. -/
  mem' : val ∈ M

attribute [coe] Projection.val

namespace Projection

variable {M : VonNeumannAlgebra H}

instance : CoeOut M.Projection (H →L[ℂ] H) := ⟨Projection.val⟩

@[simp]
theorem coe_mk (p : H →L[ℂ] H) (hp : IsStarProjection p) (hm : p ∈ M) :
    ((⟨p, hp, hm⟩ : M.Projection) : H →L[ℂ] H) = p :=
  (rfl)

@[simp, norm_cast]
theorem coe_inj {p q : M.Projection} : (p : H →L[ℂ] H) = q ↔ p = q :=
  ⟨Projection.ext, congrArg _⟩

theorem coe_injective : Function.Injective ((↑) : M.Projection → H →L[ℂ] H) :=
  fun _ _ => Projection.ext

@[simp]
theorem isStarProjection (p : M.Projection) : IsStarProjection (p : H →L[ℂ] H) :=
  p.isStarProjection'

@[simp]
theorem coe_mem (p : M.Projection) : (p : H →L[ℂ] H) ∈ M :=
  p.mem'

@[simp]
theorem mul_self (p : M.Projection) : (p : H →L[ℂ] H) * p = p :=
  p.isStarProjection.isIdempotentElem.eq

@[simp]
theorem star_coe (p : M.Projection) : star (p : H →L[ℂ] H) = p :=
  p.isStarProjection.isSelfAdjoint.star_eq

instance hasOrthogonalProjection_range (p : M.Projection) :
    (p : H →L[ℂ] H).range.HasOrthogonalProjection :=
  ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range
    p.isStarProjection.isIdempotentElem

/-- Every bundled projection in `M` is the orthogonal projection onto its range. -/
@[simp]
theorem starProjection_range (p : M.Projection) :
    (p : H →L[ℂ] H).range.starProjection = (p : H →L[ℂ] H) :=
  (isStarProjection_iff_eq_starProjection_range.1 p.isStarProjection).2.symm

/-- The range of `p : M.Projection` bundled as a `ClosedSubmodule ℂ H`. -/
def closedRange (p : M.Projection) : ClosedSubmodule ℂ H where
  toSubmodule := (p : H →L[ℂ] H).range
  isClosed' :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range p.isStarProjection.isIdempotentElem

@[simp]
theorem toSubmodule_closedRange (p : M.Projection) :
    p.closedRange.toSubmodule = (p : H →L[ℂ] H).range :=
  (rfl)

theorem starProjection_closedRange_mem (p : M.Projection) :
    p.closedRange.toSubmodule.starProjection ∈ M := by
  simp only [toSubmodule_closedRange, starProjection_range, p.coe_mem]

theorem closedRange_injective :
    Function.Injective (closedRange : M.Projection → ClosedSubmodule ℂ H) :=
  fun p q h => Projection.ext <| by
    rw [← p.starProjection_range, ← q.starProjection_range]
    exact Submodule.starProjection_inj.2 (congrArg ClosedSubmodule.toSubmodule h)

/-- Build a bundled projection in `M` from a closed subspace whose orthogonal projection lies in
`M`. -/
noncomputable def ofClosedSubmodule (U : ClosedSubmodule ℂ H)
    (hU : U.toSubmodule.starProjection ∈ M) : M.Projection where
  val := U.toSubmodule.starProjection
  isStarProjection' := isStarProjection_starProjection
  mem' := hU

@[simp]
theorem coe_ofClosedSubmodule (U : ClosedSubmodule ℂ H)
    (hU : U.toSubmodule.starProjection ∈ M) :
    (ofClosedSubmodule U hU : H →L[ℂ] H) = U.toSubmodule.starProjection :=
  (rfl)

@[simp]
theorem closedRange_ofClosedSubmodule (U : ClosedSubmodule ℂ H)
    (hU : U.toSubmodule.starProjection ∈ M) :
    (ofClosedSubmodule U hU).closedRange = U :=
  ClosedSubmodule.toSubmodule_injective (Submodule.range_starProjection U.toSubmodule)

@[simp]
theorem ofClosedSubmodule_closedRange (p : M.Projection) :
    ofClosedSubmodule p.closedRange p.starProjection_closedRange_mem = p :=
  Projection.ext <| by
    simp only [coe_ofClosedSubmodule, toSubmodule_closedRange, starProjection_range]

/-- The complete sublattice of closed subspaces of `H` whose orthogonal projections belong to
`M`. -/
noncomputable def closedProjectionSublattice (M : VonNeumannAlgebra H) :
    CompleteSublattice (ClosedSubmodule ℂ H) :=
  CompleteSublattice.mk' {U : ClosedSubmodule ℂ H | U.toSubmodule.starProjection ∈ M}
    (fun S hS => by
      rw [Set.mem_ofPred_eq, sSup_eq_iSup']
      exact starProjection_topologicalClosure_iSup_mem _ fun U => hS U.property)
    (fun S hS => by
      rw [Set.mem_ofPred_eq, sInf_eq_iInf']
      exact starProjection_iInf_mem _ fun U => hS U.property)

@[simp]
theorem mem_closedProjectionSublattice {U : ClosedSubmodule ℂ H} :
    U ∈ closedProjectionSublattice M ↔ U.toSubmodule.starProjection ∈ M :=
  Iff.rfl

/-- Equivalence between `M.Projection` and `closedProjectionSublattice M`, shared by the
`CompleteLattice` instance and `closedRangeOrderIso`. -/
private noncomputable def closedRangeEquiv (M : VonNeumannAlgebra H) :
    M.Projection ≃ closedProjectionSublattice M where
  toFun p := ⟨p.closedRange, mem_closedProjectionSublattice.2 p.starProjection_closedRange_mem⟩
  invFun U := ofClosedSubmodule U.val (mem_closedProjectionSublattice.1 U.property)
  left_inv p := ofClosedSubmodule_closedRange p
  right_inv U := Subtype.ext <|
    closedRange_ofClosedSubmodule U.val (mem_closedProjectionSublattice.1 U.property)

@[no_expose] noncomputable instance : CompleteLattice M.Projection :=
  Equiv.completeLattice (closedRangeEquiv M)

/-- Order isomorphism between `M.Projection` and `closedProjectionSublattice M`. -/
noncomputable def closedRangeOrderIso (M : VonNeumannAlgebra H) :
    M.Projection ≃o closedProjectionSublattice M where
  toEquiv := closedRangeEquiv M
  -- Defining property of the `CompleteLattice` order transferred along `closedRangeEquiv M`.
  map_rel_iff' := Iff.rfl

@[simp]
theorem closedRangeOrderIso_apply (p : M.Projection) :
    (closedRangeOrderIso M p : ClosedSubmodule ℂ H) = p.closedRange :=
  (rfl)

@[simp]
theorem closedRangeOrderIso_symm_apply (U : closedProjectionSublattice M) :
    (closedRangeOrderIso M).symm U =
      ofClosedSubmodule U.val (mem_closedProjectionSublattice.1 U.property) :=
  (rfl)

/-- `closedRange` as a complete lattice homomorphism into `ClosedSubmodule ℂ H`. -/
noncomputable def closedRangeHom (M : VonNeumannAlgebra H) :
    CompleteLatticeHom M.Projection (ClosedSubmodule ℂ H) :=
  (closedProjectionSublattice M).subtype.comp
    (OrderIso.toCompleteLatticeHom (closedRangeOrderIso M))

@[simp]
theorem closedRangeHom_apply (M : VonNeumannAlgebra H) (p : M.Projection) :
    closedRangeHom M p = p.closedRange := by
  simp [closedRangeHom]

theorem le_iff_closedRange_le {p q : M.Projection} :
    p ≤ q ↔ p.closedRange ≤ q.closedRange :=
  -- Defining property of the order transferred from `closedProjectionSublattice M`.
  Iff.rfl

theorem le_iff_range_le {p q : M.Projection} :
    p ≤ q ↔ (p : H →L[ℂ] H).range ≤ (q : H →L[ℂ] H).range := by
  rw [le_iff_closedRange_le, ← ClosedSubmodule.toSubmodule_le_toSubmodule,
    toSubmodule_closedRange, toSubmodule_closedRange]

@[simp, norm_cast]
theorem coe_le_coe {p q : M.Projection} : (p : H →L[ℂ] H) ≤ q ↔ p ≤ q := by
  rw [le_iff_range_le, ← Submodule.starProjection_le_starProjection_iff, p.starProjection_range,
    q.starProjection_range]

theorem le_iff_mul_eq_right {p q : M.Projection} :
    p ≤ q ↔ (q : H →L[ℂ] H) * p = p := by
  rw [← coe_le_coe]
  exact p.isStarProjection.le_iff_mul_eq_right q.isStarProjection

/-- A bundled projection fixes an operator `a` on the left if and only if its closed range contains
the closure of `a.range`. -/
theorem mul_eq_right_iff_closure_range_le (p : M.Projection) (a : H →L[ℂ] H) :
    (p : H →L[ℂ] H) * a = a ↔ a.range.closure ≤ p.closedRange := by
  rw [ContinuousLinearMap.IsIdempotentElem.mul_eq_right_iff
    p.isStarProjection.isIdempotentElem a,
    ← toSubmodule_closedRange, ← Submodule.closure_le]

theorem le_iff_mul_eq_left {p q : M.Projection} :
    p ≤ q ↔ (p : H →L[ℂ] H) * q = p := by
  rw [← coe_le_coe]
  exact p.isStarProjection.le_iff_mul_eq_left q.isStarProjection

@[simp]
theorem closedRange_bot : (⊥ : M.Projection).closedRange = ⊥ := by
  simpa only [closedRangeHom_apply] using map_bot (closedRangeHom M)

@[simp]
theorem closedRange_top : (⊤ : M.Projection).closedRange = ⊤ := by
  simpa only [closedRangeHom_apply] using map_top (closedRangeHom M)

@[simp]
theorem closedRange_sup (p q : M.Projection) :
    (p ⊔ q).closedRange = p.closedRange ⊔ q.closedRange := by
  rw [← closedRangeHom_apply M (p ⊔ q), ← closedRangeHom_apply M p, ← closedRangeHom_apply M q]
  exact map_sup (closedRangeHom M) p q

@[simp]
theorem closedRange_inf (p q : M.Projection) :
    (p ⊓ q).closedRange = p.closedRange ⊓ q.closedRange := by
  rw [← closedRangeHom_apply M (p ⊓ q), ← closedRangeHom_apply M p, ← closedRangeHom_apply M q]
  exact map_inf (closedRangeHom M) p q

@[simp]
theorem closedRange_iSup {ι : Sort*} (p : ι → M.Projection) :
    (⨆ i, p i).closedRange = ⨆ i, (p i).closedRange := by
  simpa only [closedRangeHom_apply] using map_iSup (closedRangeHom M) p

@[simp]
theorem closedRange_iInf {ι : Sort*} (p : ι → M.Projection) :
    (⨅ i, p i).closedRange = ⨅ i, (p i).closedRange := by
  simpa only [closedRangeHom_apply] using map_iInf (closedRangeHom M) p

@[simp]
theorem closedRange_sSup (S : Set M.Projection) :
    (sSup S).closedRange = sSup (closedRange '' S) := by
  rw [← closedRangeHom_apply M (sSup S)]
  refine (map_sSup (closedRangeHom M) S).trans (congrArg sSup ?_)
  ext U
  simp [closedRangeHom_apply]

@[simp]
theorem closedRange_sInf (S : Set M.Projection) :
    (sInf S).closedRange = sInf (closedRange '' S) := by
  rw [← closedRangeHom_apply M (sInf S)]
  refine (map_sInf (closedRangeHom M) S).trans (congrArg sInf ?_)
  ext U
  simp [closedRangeHom_apply]

/-- Internal helper rewriting `(p : H →L[ℂ] H)` to the orthogonal projection onto
`p.closedRange`, used to derive the lattice coercion lemmas from `closedRange_*`. -/
private theorem coe_eq_starProjection_closedRange (p : M.Projection) :
    (p : H →L[ℂ] H) = p.closedRange.toSubmodule.starProjection := by
  simp only [toSubmodule_closedRange, starProjection_range]

@[simp, norm_cast]
theorem coe_bot : ((⊥ : M.Projection) : H →L[ℂ] H) = 0 := by
  rw [coe_eq_starProjection_closedRange]
  simp only [closedRange_bot, ClosedSubmodule.toSubmodule_bot, Submodule.starProjection_bot]

@[simp, norm_cast]
theorem coe_top : ((⊤ : M.Projection) : H →L[ℂ] H) = 1 := by
  rw [coe_eq_starProjection_closedRange]
  simp only [closedRange_top, ClosedSubmodule.toSubmodule_top, Submodule.starProjection_top']

/-- A projection of `M` as a positive element of `M`, the form in which a normal trace
`VonNeumannAlgebra.NormalTrace` evaluates it. -/
def toNonneg (p : M.Projection) : Nonneg M.toStarSubalgebra :=
  ⟨⟨p, p.coe_mem⟩, p.isStarProjection.nonneg⟩

@[simp]
theorem coe_toNonneg_val (p : M.Projection) :
    (p.toNonneg : M.toStarSubalgebra) = ⟨p, p.coe_mem⟩ :=
  (rfl)

theorem coe_toNonneg (p : M.Projection) :
    (((p.toNonneg : M.toStarSubalgebra)) : H →L[ℂ] H) = p :=
  (rfl)

@[simp]
theorem toNonneg_le_toNonneg_iff {p q : M.Projection} : p.toNonneg ≤ q.toNonneg ↔ p ≤ q :=
  coe_le_coe

theorem toNonneg_mono : Monotone (toNonneg : M.Projection → Nonneg M.toStarSubalgebra) :=
  fun _ _ ↦ toNonneg_le_toNonneg_iff.2

@[simp]
theorem toNonneg_bot : (⊥ : M.Projection).toNonneg = 0 :=
  Nonneg.ext (Subtype.ext coe_bot)

@[simp]
theorem toNonneg_top : (⊤ : M.Projection).toNonneg = 1 :=
  Nonneg.ext (Subtype.ext coe_top)

@[simp]
theorem toNonneg_inj {p q : M.Projection} : p.toNonneg = q.toNonneg ↔ p = q :=
  ⟨fun h ↦ le_antisymm (toNonneg_le_toNonneg_iff.1 h.le) (toNonneg_le_toNonneg_iff.1 h.ge),
    congrArg _⟩

@[simp]
theorem toNonneg_eq_zero {p : M.Projection} : p.toNonneg = 0 ↔ p = ⊥ := by
  rw [← toNonneg_bot, toNonneg_inj]

@[simp]
theorem toNonneg_eq_one {p : M.Projection} : p.toNonneg = 1 ↔ p = ⊤ := by
  rw [← toNonneg_top, toNonneg_inj]

/-- The meet of two projections in `M` is the orthogonal projection onto the intersection of their
closed ranges. -/
theorem coe_inf (p q : M.Projection) :
    ((p ⊓ q : M.Projection) : H →L[ℂ] H) =
      (p.closedRange ⊓ q.closedRange).toSubmodule.starProjection := by
  rw [coe_eq_starProjection_closedRange, closedRange_inf]

/-- The orthogonal projection onto `(ker ((1 - p) * q))ᗮ` equals `q - (p ⊓ q)`. -/
theorem starProjection_orthogonal_ker_one_sub_mul (p q : M.Projection) :
    ((1 - (p : H →L[ℂ] H)) * q).kerᗮ.starProjection =
      (q : H →L[ℂ] H) - (p ⊓ q : M.Projection) := by
  rw [coe_eq_starProjection_closedRange p, coe_eq_starProjection_closedRange q,
    Submodule.starProjection_orthogonal_ker_one_sub_mul]
  simp only [coe_inf, ClosedSubmodule.toSubmodule_inf]

/-- The join of two projections in `M` is the orthogonal projection onto the closed span of their
ranges. -/
theorem coe_sup (p q : M.Projection) :
    ((p ⊔ q : M.Projection) : H →L[ℂ] H) =
      ((p : H →L[ℂ] H).range ⊔ (q : H →L[ℂ] H).range).topologicalClosure.starProjection := by
  rw [coe_eq_starProjection_closedRange]
  simp only [closedRange_sup, ClosedSubmodule.toSubmodule_sup, Submodule.toSubmodule_closure,
    toSubmodule_closedRange]

/-- The meet of an indexed family of projections in `M` is the orthogonal projection onto the
intersection of their closed ranges. -/
theorem coe_iInf {ι : Sort*} (p : ι → M.Projection) :
    ((⨅ i, p i : M.Projection) : H →L[ℂ] H) =
      (⨅ i, (p i).closedRange).toSubmodule.starProjection := by
  rw [coe_eq_starProjection_closedRange, closedRange_iInf]

/-- The join of an indexed family of projections in `M` is the orthogonal projection onto the closed
span of their ranges. -/
theorem coe_iSup {ι : Sort*} (p : ι → M.Projection) :
    ((⨆ i, p i : M.Projection) : H →L[ℂ] H) =
      (⨆ i, (p i : H →L[ℂ] H).range).topologicalClosure.starProjection := by
  rw [coe_eq_starProjection_closedRange]
  simp only [closedRange_iSup, ClosedSubmodule.toSubmodule_iSup, Submodule.toSubmodule_closure,
    toSubmodule_closedRange]

/-- The meet of a set of projections in `M` is the orthogonal projection onto the intersection of
their closed ranges. -/
theorem coe_sInf (S : Set M.Projection) :
    ((sInf S : M.Projection) : H →L[ℂ] H) =
      (⨅ p ∈ S, p.closedRange).toSubmodule.starProjection := by
  rw [coe_eq_starProjection_closedRange, closedRange_sInf, sInf_image]

/-- The join of a set of projections in `M` is the orthogonal projection onto the closed span of
their ranges. -/
theorem coe_sSup (S : Set M.Projection) :
    ((sSup S : M.Projection) : H →L[ℂ] H) =
      (⨆ p ∈ S, (p : H →L[ℂ] H).range).topologicalClosure.starProjection := by
  rw [coe_eq_starProjection_closedRange]
  simp only [closedRange_sSup, ClosedSubmodule.toSubmodule_sSup, Submodule.toSubmodule_closure,
    iSup_image, toSubmodule_closedRange]

/-! #### Orthocomplement and De Morgan's laws -/

instance : Compl M.Projection where
  compl p := ⟨1 - p, p.isStarProjection.one_sub, sub_mem (one_mem M) p.coe_mem⟩

@[simp, norm_cast]
theorem coe_compl (p : M.Projection) : ((pᶜ : M.Projection) : H →L[ℂ] H) = 1 - p :=
  (rfl)

@[simp]
theorem compl_compl (p : M.Projection) : pᶜᶜ = p :=
  Projection.ext (sub_sub_cancel 1 _)

theorem compl_injective : Function.Injective (Compl.compl : M.Projection → M.Projection) :=
  fun p q h => by rw [← compl_compl p, ← compl_compl q, h]

@[simp]
theorem closedRange_compl (p : M.Projection) : pᶜ.closedRange = p.closedRangeᗮ := by
  apply ClosedSubmodule.toSubmodule_injective
  have h : ((pᶜ : M.Projection) : H →L[ℂ] H) = (p : H →L[ℂ] H).rangeᗮ.starProjection := by
    rw [coe_compl, Submodule.starProjection_orthogonal', starProjection_range]
  rw [toSubmodule_closedRange, h, Submodule.range_starProjection,
    ClosedSubmodule.toSubmodule_orthogonal_eq, toSubmodule_closedRange]

@[simp]
theorem compl_le_compl_iff {p q : M.Projection} : pᶜ ≤ qᶜ ↔ q ≤ p := by
  simp only [le_iff_closedRange_le, closedRange_compl,
    ← ClosedSubmodule.toSubmodule_le_toSubmodule, ClosedSubmodule.toSubmodule_orthogonal_eq]
  exact Submodule.orthogonal_le_orthogonal_iff

/-- Orthocomplementation as an order isomorphism `M.Projection ≃o M.Projectionᵒᵈ`. -/
noncomputable def complOrderIso (M : VonNeumannAlgebra H) :
    M.Projection ≃o M.Projectionᵒᵈ where
  toFun p := OrderDual.toDual pᶜ
  invFun p := (OrderDual.ofDual p)ᶜ
  left_inv := compl_compl
  right_inv p := by simp
  map_rel_iff' := compl_le_compl_iff

@[simp]
theorem complOrderIso_apply (M : VonNeumannAlgebra H) (p : M.Projection) :
    complOrderIso M p = OrderDual.toDual pᶜ :=
  (rfl)

/-- A projection `p` lies below `qᶜ` if and only if `p` and `q` have orthogonal ranges
(`p * q = 0`). -/
theorem le_compl_iff_mul_eq_zero {p q : M.Projection} :
    p ≤ qᶜ ↔ (p : H →L[ℂ] H) * q = 0 := by
  rw [le_iff_mul_eq_left, coe_compl, mul_sub, mul_one, sub_eq_self]

/-- Subprojections of projections with orthogonal ranges have orthogonal ranges. -/
theorem mul_eq_zero_of_le_of_le {p q e f : M.Projection} (hpe : p ≤ e) (hqf : q ≤ f)
    (hef : (e : H →L[ℂ] H) * f = 0) : (p : H →L[ℂ] H) * q = 0 :=
  le_compl_iff_mul_eq_zero.1 <|
    hpe.trans <| (le_compl_iff_mul_eq_zero.2 hef).trans (compl_le_compl_iff.2 hqf)

/-- Two projections have orthogonal ranges in either order: `p * q = 0` iff `q * p = 0`. -/
theorem mul_eq_zero_comm {p q : M.Projection} :
    (p : H →L[ℂ] H) * q = 0 ↔ (q : H →L[ℂ] H) * p = 0 := by
  have key {p q : M.Projection} (h : (p : H →L[ℂ] H) * q = 0) : (q : H →L[ℂ] H) * p = 0 :=
    ((p.isStarProjection.isSelfAdjoint.commute_of_mul_eq_zero
      q.isStarProjection.isSelfAdjoint h).eq).symm.trans h
  exact ⟨key, key⟩

/-- A family of pairwise orthogonal projections is injective on the indices of its nonzero
members, since a projection orthogonal to itself is zero. -/
theorem injOn_of_pairwise_mul_eq_zero {ι : Type*} {p : ι → M.Projection}
    (hp : Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) : Set.InjOn p {i | p i ≠ ⊥} :=
  fun i hi j _ hij ↦ by
    by_contra hne
    have h : (p i : H →L[ℂ] H) * p j = 0 := hp hne
    rw [← hij, mul_self] at h
    exact hi (coe_injective (h.trans coe_bot.symm))

/-- The join of two projections with orthogonal ranges (`p * q = 0`) is their sum. -/
theorem coe_sup_of_mul_eq_zero {p q : M.Projection} (h : (p : H →L[ℂ] H) * q = 0) :
    ((p ⊔ q : M.Projection) : H →L[ℂ] H) = p + q := by
  have hqp : (q : H →L[ℂ] H) * p = 0 := mul_eq_zero_comm.1 h
  let s : M.Projection :=
    ⟨p + q, p.isStarProjection.add q.isStarProjection h, add_mem p.coe_mem q.coe_mem⟩
  suffices p ⊔ q = s from congrArg Projection.val this
  refine le_antisymm (sup_le (le_iff_mul_eq_right.2 ?_) (le_iff_mul_eq_right.2 ?_))
    (le_iff_mul_eq_right.2 ?_)
  · simp only [s, add_mul, mul_self, hqp, add_zero]
  · simp only [s, add_mul, mul_self, h, zero_add]
  · simp only [s, mul_add, le_iff_mul_eq_right.1 le_sup_left,
      le_iff_mul_eq_right.1 le_sup_right]

/-- The join of two projections with orthogonal ranges (`p * q = 0`) is their sum as positive
elements of `M`. -/
theorem toNonneg_sup_of_mul_eq_zero {p q : M.Projection} (h : (p : H →L[ℂ] H) * q = 0) :
    (p ⊔ q).toNonneg = p.toNonneg + q.toNonneg :=
  Nonneg.ext (Subtype.ext (coe_sup_of_mul_eq_zero h))

/-- The join of finitely many pairwise orthogonal projections is their sum. -/
theorem coe_finset_sup_of_pairwise {ι : Type*} {p : ι → M.Projection} {t : Finset ι}
    (hp : (t : Set ι).Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) :
    ((t.sup p : M.Projection) : H →L[ℂ] H) = ∑ i ∈ t, (p i : H →L[ℂ] H) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hle : t.sup p ≤ (p a)ᶜ := Finset.sup_le fun i hi ↦ le_compl_iff_mul_eq_zero.2 <|
      hp (by simp [hi]) (by simp) (ne_of_mem_of_not_mem hi ha)
    rw [Finset.sup_insert, Finset.sum_insert ha,
      coe_sup_of_mul_eq_zero (mul_eq_zero_comm.1 (le_compl_iff_mul_eq_zero.1 hle)),
      ih (hp.mono (by simp))]

/-- The join of finitely many pairwise orthogonal projections is their sum, as elements of `M`. So
every linear functional is additive on finite orthogonal families of projections. -/
theorem mk_finset_sup_of_pairwise {ι : Type*} {p : ι → M.Projection} {t : Finset ι}
    (hp : (t : Set ι).Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) :
    (⟨(t.sup p : M.Projection), (t.sup p).coe_mem⟩ : M.toStarSubalgebra) =
      ∑ i ∈ t, ⟨p i, (p i).coe_mem⟩ :=
  Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact coe_finset_sup_of_pairwise hp

@[simp]
theorem compl_bot : (⊥ : M.Projection)ᶜ = ⊤ :=
  congrArg OrderDual.ofDual (complOrderIso M).map_bot

@[simp]
theorem compl_top : (⊤ : M.Projection)ᶜ = ⊥ :=
  congrArg OrderDual.ofDual (complOrderIso M).map_top

@[simp]
theorem compl_sup (p q : M.Projection) : (p ⊔ q)ᶜ = pᶜ ⊓ qᶜ :=
  congrArg OrderDual.ofDual ((complOrderIso M).map_sup p q)

@[simp]
theorem compl_inf (p q : M.Projection) : (p ⊓ q)ᶜ = pᶜ ⊔ qᶜ :=
  congrArg OrderDual.ofDual ((complOrderIso M).map_inf p q)

@[simp]
theorem compl_sSup (S : Set M.Projection) : (sSup S)ᶜ = sInf (Compl.compl '' S) := by
  simpa only [complOrderIso_apply, ofDual_iSup, OrderDual.ofDual_toDual, sInf_image] using
    congrArg OrderDual.ofDual ((complOrderIso M).map_sSup S)

@[simp]
theorem compl_sInf (S : Set M.Projection) : (sInf S)ᶜ = sSup (Compl.compl '' S) := by
  simpa only [complOrderIso_apply, ofDual_iInf, OrderDual.ofDual_toDual, sSup_image] using
    congrArg OrderDual.ofDual ((complOrderIso M).map_sInf S)

@[simp]
theorem compl_iSup {ι : Sort*} (p : ι → M.Projection) : (⨆ i, p i)ᶜ = ⨅ i, (p i)ᶜ := by
  simpa only [complOrderIso_apply, ofDual_iSup, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((complOrderIso M).map_iSup p)

@[simp]
theorem compl_iInf {ι : Sort*} (p : ι → M.Projection) : (⨅ i, p i)ᶜ = ⨆ i, (p i)ᶜ := by
  simpa only [complOrderIso_apply, ofDual_iInf, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((complOrderIso M).map_iInf p)

/-- If every `p i` has range orthogonal to every `q j`, then `⨆ i, p i` and `⨆ j, q j` have
orthogonal ranges. -/
theorem iSup_mul_iSup_eq_zero {ι κ : Sort*} {p : ι → M.Projection} {q : κ → M.Projection}
    (h : ∀ i j, (p i : H →L[ℂ] H) * q j = 0) :
    ((⨆ i, p i : M.Projection) : H →L[ℂ] H) * (⨆ j, q j : M.Projection) = 0 := by
  rw [← le_compl_iff_mul_eq_zero, compl_iSup]
  exact iSup_le fun i ↦ le_iInf fun j ↦ le_compl_iff_mul_eq_zero.2 (h i j)

@[simp]
theorem inf_compl_eq_bot (p : M.Projection) : p ⊓ pᶜ = ⊥ :=
  closedRange_injective <| ClosedSubmodule.toSubmodule_injective <| by
    simp only [closedRange_inf, closedRange_compl, closedRange_bot, ClosedSubmodule.toSubmodule_inf,
      ClosedSubmodule.toSubmodule_bot]
    exact Submodule.inf_orthogonal_eq_bot _

@[simp]
theorem sup_compl_eq_top (p : M.Projection) : p ⊔ pᶜ = ⊤ := by
  apply compl_injective
  rw [compl_sup, compl_compl, compl_top, inf_comm, inf_compl_eq_bot]

/-- Every projection and its orthocomplement are lattice complements in `M.Projection`. -/
theorem isCompl_compl (p : M.Projection) : IsCompl p pᶜ :=
  ⟨disjoint_iff.2 p.inf_compl_eq_bot, codisjoint_iff.2 p.sup_compl_eq_top⟩

instance : ComplementedLattice M.Projection where
  exists_isCompl p := ⟨pᶜ, p.isCompl_compl⟩

/-! #### Inclusion along `M ≤ N` and unitary conjugation -/

/-- Transport of projections along an inclusion `M ≤ N` of von Neumann algebras, as an order
embedding. -/
def inclusion {M N : VonNeumannAlgebra H} (hMN : M ≤ N) : M.Projection ↪o N.Projection :=
  let toFun : M.Projection → N.Projection := fun p => ⟨p, p.isStarProjection, hMN p.coe_mem⟩
  have hinj : Function.Injective toFun :=
    fun _ _ h => Projection.ext (congrArg (fun q : N.Projection => (q : H →L[ℂ] H)) h)
  { toFun := toFun
    inj' := hinj
    map_rel_iff' {p q} := by
      rw [Function.Embedding.coeFn_mk]
      simp only [← coe_le_coe, toFun] }

@[simp, norm_cast]
theorem coe_inclusion {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (p : M.Projection) :
    (inclusion hMN p : H →L[ℂ] H) = p :=
  (rfl)

@[simp]
theorem closedRange_inclusion {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (p : M.Projection) :
    (inclusion hMN p).closedRange = p.closedRange :=
  (rfl)

@[simp]
theorem inclusion_rfl {M : VonNeumannAlgebra H} (p : M.Projection) :
    inclusion (le_rfl : M ≤ M) p = p :=
  (rfl)

@[simp]
theorem inclusion_inclusion {M N P : VonNeumannAlgebra H} (hMN : M ≤ N) (hNP : N ≤ P)
    (p : M.Projection) :
    inclusion hNP (inclusion hMN p) = inclusion (hMN.trans hNP) p :=
  (rfl)

@[simp]
theorem inclusion_compl {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (p : M.Projection) :
    inclusion hMN pᶜ = (inclusion hMN p)ᶜ :=
  (rfl)

/-- Transport of projections along an inclusion `M ≤ N` as a complete lattice homomorphism. -/
noncomputable def inclusionHom {M N : VonNeumannAlgebra H} (hMN : M ≤ N) :
    CompleteLatticeHom M.Projection N.Projection where
  toFun := inclusion hMN
  map_sSup' S := closedRange_injective <| by
    simp only [closedRange_inclusion, closedRange_sSup, Set.image_image]
  map_sInf' S := closedRange_injective <| by
    simp only [closedRange_inclusion, closedRange_sInf, Set.image_image]

@[simp]
theorem inclusionHom_apply {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (p : M.Projection) :
    inclusionHom hMN p = inclusion hMN p :=
  (rfl)

@[simp]
theorem inclusion_bot {M N : VonNeumannAlgebra H} (hMN : M ≤ N) :
    inclusion hMN ⊥ = ⊥ :=
  map_bot (inclusionHom hMN)

@[simp]
theorem inclusion_top {M N : VonNeumannAlgebra H} (hMN : M ≤ N) :
    inclusion hMN ⊤ = ⊤ :=
  map_top (inclusionHom hMN)

@[simp]
theorem inclusion_sup {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (p q : M.Projection) :
    inclusion hMN (p ⊔ q) = inclusion hMN p ⊔ inclusion hMN q :=
  map_sup (inclusionHom hMN) p q

@[simp]
theorem inclusion_inf {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (p q : M.Projection) :
    inclusion hMN (p ⊓ q) = inclusion hMN p ⊓ inclusion hMN q :=
  map_inf (inclusionHom hMN) p q

@[simp]
theorem inclusion_iSup {M N : VonNeumannAlgebra H} (hMN : M ≤ N) {ι : Sort*}
    (p : ι → M.Projection) :
    inclusion hMN (⨆ i, p i) = ⨆ i, inclusion hMN (p i) :=
  map_iSup (inclusionHom hMN) p

@[simp]
theorem inclusion_iInf {M N : VonNeumannAlgebra H} (hMN : M ≤ N) {ι : Sort*}
    (p : ι → M.Projection) :
    inclusion hMN (⨅ i, p i) = ⨅ i, inclusion hMN (p i) :=
  map_iInf (inclusionHom hMN) p

@[simp]
theorem inclusion_sSup {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (S : Set M.Projection) :
    inclusion hMN (sSup S) = sSup (inclusion hMN '' S) :=
  map_sSup (inclusionHom hMN) S

@[simp]
theorem inclusion_sInf {M N : VonNeumannAlgebra H} (hMN : M ≤ N) (S : Set M.Projection) :
    inclusion hMN (sInf S) = sInf (inclusion hMN '' S) :=
  map_sInf (inclusionHom hMN) S

/-- Conjugation by a unitary operator `u ∈ M` as an order automorphism of `M.Projection`. -/
noncomputable def unitaryConjOrderIso {u : H →L[ℂ] H} (huM : u ∈ M)
    (hu : u ∈ unitary (H →L[ℂ] H)) : M.Projection ≃o M.Projection :=
  let Φ := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) ⟨u, hu⟩
  { toFun p :=
      ⟨Φ p, p.isStarProjection.map Φ, by
        simpa only [Φ, Unitary.conjStarAlgAut_apply] using
          mul_mem (mul_mem huM p.coe_mem) (star_mem huM)⟩
    invFun p :=
      ⟨Φ.symm p, p.isStarProjection.map Φ.symm, by
        simpa only [Φ, Unitary.conjStarAlgAut_symm_apply] using
          mul_mem (mul_mem (star_mem huM) p.coe_mem) huM⟩
    left_inv p := Projection.ext (Φ.symm_apply_apply _)
    right_inv p := Projection.ext (Φ.apply_symm_apply _)
    map_rel_iff' {p q} := by
      rw [le_iff_mul_eq_left, le_iff_mul_eq_left]
      dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      rw [← map_mul Φ]
      exact Φ.injective.eq_iff }

@[simp]
theorem coe_unitaryConjOrderIso {u : H →L[ℂ] H} (huM : u ∈ M)
    (hu : u ∈ unitary (H →L[ℂ] H)) (p : M.Projection) :
    (unitaryConjOrderIso huM hu p : H →L[ℂ] H) = u * p * star u :=
  Unitary.conjStarAlgAut_apply (S := ℂ) ⟨u, hu⟩ p

@[simp]
theorem coe_unitaryConjOrderIso_symm {u : H →L[ℂ] H} (huM : u ∈ M)
    (hu : u ∈ unitary (H →L[ℂ] H)) (p : M.Projection) :
    ((unitaryConjOrderIso huM hu).symm p : H →L[ℂ] H) = star u * p * u :=
  Unitary.conjStarAlgAut_symm_apply (S := ℂ) ⟨u, hu⟩ p

@[simp]
theorem unitaryConjOrderIso_compl {u : H →L[ℂ] H} (huM : u ∈ M)
    (hu : u ∈ unitary (H →L[ℂ] H)) (p : M.Projection) :
    unitaryConjOrderIso huM hu pᶜ = (unitaryConjOrderIso huM hu p)ᶜ :=
  Projection.ext <| by
    simp only [coe_unitaryConjOrderIso, coe_compl, mul_sub, sub_mul, mul_one, hu.2]

end Projection

/-- A bundled projection in the center coerces to a central projection of `M`. -/
@[simp]
theorem Projection.isCentralProjection {M : VonNeumannAlgebra H}
    (p : (M ⊓ M.commutant).Projection) : M.IsCentralProjection (p : H →L[ℂ] H) :=
  (isCentralProjection_iff_mem_inf_commutant M _).2 ⟨p.isStarProjection, p.coe_mem⟩

/-- An operator is a central projection exactly when it underlies a bundled projection in the
center. -/
theorem isCentralProjection_iff_exists_projection {M : VonNeumannAlgebra H} {z : H →L[ℂ] H} :
    M.IsCentralProjection z ↔ ∃ p : (M ⊓ M.commutant).Projection, (p : H →L[ℂ] H) = z := by
  constructor
  · intro hz
    obtain ⟨hp, hm⟩ := (isCentralProjection_iff_mem_inf_commutant M z).1 hz
    exact ⟨⟨z, hp, hm⟩, Projection.coe_mk z hp hm⟩
  · rintro ⟨p, rfl⟩
    exact p.isCentralProjection

end VonNeumannAlgebra
