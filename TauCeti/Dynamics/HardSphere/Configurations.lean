/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Logic.Equiv.Pairwise
import Mathlib.Data.Fintype.EquivFin

/-!
# Hard-core configuration spaces

The closed hard-core set allows contact and the open hard-core set requires strict
separation. Both constrain only the particle positions. The definitions thus work
in a pseudometric position space with an arbitrary velocity type.

The closed set is the phase space of Deng, Hani and Ma, *Long time derivation of the
Boltzmann equation from hard sphere dynamics*, (1.1). The strict version is used in
Gallagher, Saint-Raymond and Texier, *From Newton to Boltzmann*, Chapter 4.

Membership in the two sets depends only on the positions (`HardSphere.mem_hardCoreSet_congr`,
`HardSphere.mem_openHardCoreSet_congr`). So the velocity negation `(X, V) ↦ (X, −V)`
(`TauCeti.HardSphere.negVelocities`), an involution, and a common boost of the velocities
(`TauCeti.HardSphere.boostVelocities`) keep both sets. In a normed group, so does a common
translation of the positions (`TauCeti.HardSphere.translatePositions`).
-/

public section

open Function Set

namespace HardSphere

variable {X V : Type*} [PseudoMetricSpace X] {ε : ℝ} {N M : ℕ}

/-- The configurations with distances at least `ε` between distinct particle positions. -/
def hardCoreSet (ε : ℝ) (N : ℕ) : Set (Fin N → X × V) :=
  {Z | Pairwise fun i j ↦ ε ≤ dist (Z i).1 (Z j).1}

/-- The configurations with distances strictly greater than `ε` between distinct positions. -/
def openHardCoreSet (ε : ℝ) (N : ℕ) : Set (Fin N → X × V) :=
  {Z | Pairwise fun i j ↦ ε < dist (Z i).1 (Z j).1}

/-- Membership in the closed hard-core set is weak pairwise separation. -/
@[simp]
theorem mem_hardCoreSet_iff {Z : Fin N → X × V} :
    Z ∈ hardCoreSet ε N ↔ Pairwise fun i j ↦ ε ≤ dist (Z i).1 (Z j).1 := by
  rw [hardCoreSet, mem_ofPred_eq]

/-- Membership in the closed hard-core set depends only on the positions. -/
theorem mem_hardCoreSet_congr {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    Z ∈ hardCoreSet ε N ↔ Z' ∈ hardCoreSet ε N := by
  simp only [mem_hardCoreSet_iff, h]

/-- Membership in the open hard-core set is strict pairwise separation. -/
@[simp]
theorem mem_openHardCoreSet_iff {Z : Fin N → X × V} :
    Z ∈ openHardCoreSet ε N ↔ Pairwise fun i j ↦ ε < dist (Z i).1 (Z j).1 := by
  rw [openHardCoreSet, mem_ofPred_eq]

/-- Membership in the open hard-core set depends only on the positions. -/
theorem mem_openHardCoreSet_congr {Z Z' : Fin N → X × V} (h : ∀ i, (Z i).1 = (Z' i).1) :
    Z ∈ openHardCoreSet ε N ↔ Z' ∈ openHardCoreSet ε N := by
  simp only [mem_openHardCoreSet_iff, h]

/-- Strictly separated configurations are weakly separated. -/
theorem openHardCoreSet_subset_hardCoreSet :
    (openHardCoreSet ε N : Set (Fin N → X × V)) ⊆ hardCoreSet ε N :=
  fun _ h ↦ mem_hardCoreSet_iff.2 <| (mem_openHardCoreSet_iff.1 h).mono fun _ _ h ↦ h.le

/-- A weakly separated configuration that is not strictly separated has a contacting pair. -/
theorem hardCoreSet_sdiff_openHardCoreSet_subset_anyContact :
    (hardCoreSet ε N : Set (Fin N → X × V)) \ openHardCoreSet ε N ⊆
      {Z | ∃ i j : Fin N, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε} := by
  intro Z hZ
  by_contra h
  apply hZ.2
  refine mem_openHardCoreSet_iff.2 fun i j hij ↦ ?_
  exact lt_of_le_of_ne (mem_hardCoreSet_iff.1 hZ.1 hij) (fun heq ↦ h ⟨i, j, hij, heq.symm⟩)

section Topology

variable [TopologicalSpace V]

/-- The set allowing contact is closed. -/
theorem isClosed_hardCoreSet (ε : ℝ) (N : ℕ) :
    IsClosed (hardCoreSet ε N : Set (Fin N → X × V)) := by
  have h : (hardCoreSet ε N : Set (Fin N → X × V)) =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {Z | ε ≤ dist (Z i).1 (Z j).1} := by
    ext Z
    simp only [mem_hardCoreSet_iff, mem_iInter, mem_ofPred_eq, Pairwise]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const ((continuous_apply i).fst.dist (continuous_apply j).fst)

/-- The strictly separated configurations form an open set. -/
theorem isOpen_openHardCoreSet (ε : ℝ) (N : ℕ) :
    IsOpen (openHardCoreSet ε N : Set (Fin N → X × V)) := by
  have h : (openHardCoreSet ε N : Set (Fin N → X × V)) =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {Z | ε < dist (Z i).1 (Z j).1} := by
    ext Z
    simp only [mem_openHardCoreSet_iff, mem_iInter, mem_ofPred_eq, Pairwise]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const ((continuous_apply i).fst.dist (continuous_apply j).fst)

end Topology

/-- Restricting a configuration to any injectively indexed subconfiguration preserves separation. -/
theorem comp_mem_hardCoreSet {Z : Fin N → X × V} (hZ : Z ∈ hardCoreSet ε N)
    (e : Fin M ↪ Fin N) : Z ∘ e ∈ hardCoreSet ε M :=
  mem_hardCoreSet_iff.2 <| EmbeddingLike.pairwise_comp e (mem_hardCoreSet_iff.1 hZ)

/-- An injectively indexed subconfiguration of a strictly separated configuration is strict. -/
theorem comp_mem_openHardCoreSet {Z : Fin N → X × V} (hZ : Z ∈ openHardCoreSet ε N)
    (e : Fin M ↪ Fin N) : Z ∘ e ∈ openHardCoreSet ε M :=
  mem_openHardCoreSet_iff.2 <| EmbeddingLike.pairwise_comp e (mem_openHardCoreSet_iff.1 hZ)

/-- Relabelling particles preserves and reflects membership in the closed hard-core set. -/
theorem comp_mem_hardCoreSet_iff (e : Equiv.Perm (Fin N)) (Z : Fin N → X × V) :
    Z ∘ e ∈ hardCoreSet ε N ↔ Z ∈ hardCoreSet ε N := by
  rw [mem_hardCoreSet_iff, mem_hardCoreSet_iff]
  exact EquivLike.pairwise_comp_iff e (fun i j ↦ ε ≤ dist (Z i).1 (Z j).1)

/-- Relabelling preserves and reflects strict separation. -/
theorem comp_mem_openHardCoreSet_iff (e : Equiv.Perm (Fin N)) (Z : Fin N → X × V) :
    Z ∘ e ∈ openHardCoreSet ε N ↔ Z ∈ openHardCoreSet ε N := by
  rw [mem_openHardCoreSet_iff, mem_openHardCoreSet_iff]
  exact EquivLike.pairwise_comp_iff e (fun i j ↦ ε < dist (Z i).1 (Z j).1)

/-- A configuration with at most one particle has no separation constraint. -/
theorem hardCoreSet_eq_univ_of_le_one (hN : N ≤ 1) :
    (hardCoreSet ε N : Set (Fin N → X × V)) = univ := by
  have : Subsingleton (Fin N) := Fintype.card_le_one_iff_subsingleton.1 (by simpa using hN)
  exact eq_univ_of_forall fun _ ↦ mem_hardCoreSet_iff.2 fun _ _ hij ↦
    (hij (Subsingleton.elim _ _)).elim

/-- Spheres of diameter `ε ≤ 0` do not exclude each other. -/
theorem hardCoreSet_eq_univ_of_nonpos (hε : ε ≤ 0) (N : ℕ) :
    (hardCoreSet ε N : Set (Fin N → X × V)) = univ :=
  eq_univ_of_forall fun _ ↦ mem_hardCoreSet_iff.2 fun _ _ _ ↦ hε.trans dist_nonneg

/-- Two spheres of positive diameter do not fit on one point. -/
theorem hardCoreSet_eq_empty_of_subsingleton [Subsingleton X] (hε : 0 < ε) (hN : 2 ≤ N) :
    (hardCoreSet ε N : Set (Fin N → X × V)) = ∅ := by
  refine eq_empty_of_forall_notMem fun Z hZ ↦ ?_
  have h := mem_hardCoreSet_iff.1 hZ
    (show (⟨0, by lia⟩ : Fin N) ≠ ⟨1, by lia⟩ from fun h ↦ zero_ne_one (Fin.val_eq_of_eq h))
  exact (h.trans_eq ((congrArg (dist _) (Subsingleton.elim _ _)).trans (dist_self _))).not_gt hε

/-- A configuration with at most one particle is also strictly separated. -/
theorem openHardCoreSet_eq_univ_of_le_one (hN : N ≤ 1) :
    (openHardCoreSet ε N : Set (Fin N → X × V)) = univ := by
  have : Subsingleton (Fin N) := Fintype.card_le_one_iff_subsingleton.1 (by simpa using hN)
  exact eq_univ_of_forall fun _ ↦ mem_openHardCoreSet_iff.2 fun _ _ hij ↦
    (hij (Subsingleton.elim _ _)).elim

/-- Splitting a configuration into positions and velocities gives a product with all velocities. -/
theorem preimage_hardCoreSet_prod :
    (fun p : (Fin N → X) × (Fin N → V) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' hardCoreSet ε N =
      {x | Pairwise fun i j ↦ ε ≤ dist (x i) (x j)} ×ˢ univ := by
  ext p
  simp only [mem_preimage, mem_hardCoreSet_iff, mem_prod, mem_ofPred_eq, mem_univ, and_true]

/-- The open hard-core condition also gives a product with unrestricted velocities. -/
theorem preimage_openHardCoreSet_prod :
    (fun p : (Fin N → X) × (Fin N → V) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' openHardCoreSet ε N =
      {x | Pairwise fun i j ↦ ε < dist (x i) (x j)} ×ˢ univ := by
  ext p
  simp only [mem_preimage, mem_openHardCoreSet_iff, mem_prod, mem_ofPred_eq, mem_univ, and_true]

section Normed

variable {Y : Type*} [SeminormedAddCommGroup Y]

/-- In a normed group weak separation is a lower bound on the norm of each displacement. -/
theorem mem_hardCoreSet_iff_norm {Z : Fin N → Y × V} :
    Z ∈ hardCoreSet ε N ↔ Pairwise fun i j ↦ ε ≤ ‖(Z i).1 - (Z j).1‖ := by
  simp only [mem_hardCoreSet_iff, dist_eq_norm]

/-- In a normed group strict separation is a strict lower bound on displacement norms. -/
theorem mem_openHardCoreSet_iff_norm {Z : Fin N → Y × V} :
    Z ∈ openHardCoreSet ε N ↔ Pairwise fun i j ↦ ε < ‖(Z i).1 - (Z j).1‖ := by
  simp only [mem_openHardCoreSet_iff, dist_eq_norm]

end Normed
end HardSphere

namespace TauCeti.HardSphere

open _root_.HardSphere

variable {N : ℕ} {Y V : Type*}

/-- Two spheres are weakly separated if and only if their displacement has norm at least `ε`. -/
theorem mem_hardCoreSet_two_iff [SeminormedAddCommGroup Y] {ε : ℝ}
    {Z : Fin 2 → Y × V} :
    Z ∈ hardCoreSet ε 2 ↔ ε ≤ ‖(Z 0).1 - (Z 1).1‖ := by
  rw [← dist_eq_norm]
  simp [Pairwise, Fin.forall_fin_two, dist_comm (Z 1).1]

/-- Two spheres are strictly separated if and only if their displacement has norm more than `ε`. -/
theorem mem_openHardCoreSet_two_iff [SeminormedAddCommGroup Y] {ε : ℝ}
    {Z : Fin 2 → Y × V} :
    Z ∈ openHardCoreSet ε 2 ↔ ε < ‖(Z 0).1 - (Z 1).1‖ := by
  rw [← dist_eq_norm]
  simp [Pairwise, Fin.forall_fin_two, dist_comm (Z 1).1]

/-- The velocity negation `(X, V) ↦ (X, −V)` of a phase point. -/
def negVelocities [Neg V] (Z : Fin N → Y × V) : Fin N → Y × V :=
  fun i ↦ ((Z i).1, -(Z i).2)

@[simp]
theorem negVelocities_apply [Neg V] (Z : Fin N → Y × V) (i : Fin N) :
    negVelocities Z i = ((Z i).1, -(Z i).2) :=
  (rfl)

@[simp]
theorem negVelocities_negVelocities [InvolutiveNeg V] (Z : Fin N → Y × V) :
    negVelocities (negVelocities Z) = Z := by
  funext i
  simp

/-- Negating velocities twice gives back the phase point. -/
theorem negVelocities_involutive [InvolutiveNeg V] :
    Function.Involutive (negVelocities (N := N) (Y := Y) (V := V)) :=
  negVelocities_negVelocities

/-- Changing the sign of the velocities is continuous. -/
@[fun_prop]
theorem continuous_negVelocities [TopologicalSpace Y] [TopologicalSpace V] [Neg V]
    [ContinuousNeg V] : Continuous (negVelocities : (Fin N → Y × V) → Fin N → Y × V) :=
  continuous_pi fun i ↦ (continuous_apply i).fst.prodMk (continuous_apply i).snd.neg

/-- Negating the velocities preserves and reflects weak separation. -/
theorem negVelocities_mem_hardCoreSet_iff [PseudoMetricSpace Y] [Neg V] {ε : ℝ}
    (Z : Fin N → Y × V) : negVelocities Z ∈ hardCoreSet ε N ↔ Z ∈ hardCoreSet ε N :=
  mem_hardCoreSet_congr fun i ↦ by rw [negVelocities_apply]

/-- Negating the velocities preserves and reflects strict separation. -/
theorem negVelocities_mem_openHardCoreSet_iff [PseudoMetricSpace Y] [Neg V] {ε : ℝ}
    (Z : Fin N → Y × V) : negVelocities Z ∈ openHardCoreSet ε N ↔ Z ∈ openHardCoreSet ε N :=
  mem_openHardCoreSet_congr fun i ↦ by rw [negVelocities_apply]

/-- Negating velocities keeps the closed hard-core set, which depends on positions only. -/
theorem preimage_negVelocities_hardCoreSet [PseudoMetricSpace Y] [Neg V] (ε : ℝ) :
    negVelocities ⁻¹' hardCoreSet ε N = (hardCoreSet ε N : Set (Fin N → Y × V)) :=
  Set.ext negVelocities_mem_hardCoreSet_iff

/-- Negating velocities keeps the open hard-core set, which depends on positions only. -/
theorem preimage_negVelocities_openHardCoreSet [PseudoMetricSpace Y] [Neg V] (ε : ℝ) :
    negVelocities ⁻¹' openHardCoreSet ε N = (openHardCoreSet ε N : Set (Fin N → Y × V)) :=
  Set.ext negVelocities_mem_openHardCoreSet_iff

/-- Translate the positions of all particles by the same displacement. -/
def translatePositions [Add Y] (a : Y) (Z : Fin N → Y × V) : Fin N → Y × V :=
  fun i ↦ ((Z i).1 + a, (Z i).2)

/-- Common translation adds the same displacement at each label. -/
@[simp]
theorem translatePositions_apply [Add Y] (a : Y) (Z : Fin N → Y × V) (i : Fin N) :
    translatePositions a Z i = ((Z i).1 + a, (Z i).2) :=
  (rfl)

/-- A common translation of the positions is continuous. -/
@[fun_prop]
theorem continuous_translatePositions [TopologicalSpace Y] [TopologicalSpace V] [Add Y]
    [ContinuousAdd Y] (a : Y) :
    Continuous (translatePositions a : (Fin N → Y × V) → Fin N → Y × V) :=
  continuous_pi fun i ↦ ((continuous_apply i).fst.add continuous_const).prodMk
    (continuous_apply i).snd

/-- Add the same boost to every velocity, keeping positions fixed. -/
def boostVelocities [Add V] (c : V) (Z : Fin N → Y × V) : Fin N → Y × V :=
  fun i ↦ ((Z i).1, (Z i).2 + c)

/-- A common boost adds the same velocity at each label. -/
@[simp]
theorem boostVelocities_apply [Add V] (c : V) (Z : Fin N → Y × V) (i : Fin N) :
    boostVelocities c Z i = ((Z i).1, (Z i).2 + c) :=
  (rfl)

/-- A common boost of the velocities is continuous. -/
@[fun_prop]
theorem continuous_boostVelocities [TopologicalSpace Y] [TopologicalSpace V] [Add V]
    [ContinuousAdd V] (c : V) :
    Continuous (boostVelocities c : (Fin N → Y × V) → Fin N → Y × V) :=
  continuous_pi fun i ↦ (continuous_apply i).fst.prodMk
    ((continuous_apply i).snd.add continuous_const)

/-- A common boost of the velocities preserves and reflects weak separation. -/
theorem boostVelocities_mem_hardCoreSet_iff [PseudoMetricSpace Y] [Add V] {ε : ℝ} (c : V)
    (Z : Fin N → Y × V) : boostVelocities c Z ∈ hardCoreSet ε N ↔ Z ∈ hardCoreSet ε N :=
  mem_hardCoreSet_congr fun i ↦ by rw [boostVelocities_apply]

/-- A common boost of the velocities preserves and reflects strict separation. -/
theorem boostVelocities_mem_openHardCoreSet_iff [PseudoMetricSpace Y] [Add V] {ε : ℝ} (c : V)
    (Z : Fin N → Y × V) : boostVelocities c Z ∈ openHardCoreSet ε N ↔ Z ∈ openHardCoreSet ε N :=
  mem_openHardCoreSet_congr fun i ↦ by rw [boostVelocities_apply]

/-- A common translation of the positions preserves and reflects weak separation. -/
theorem translatePositions_mem_hardCoreSet_iff [SeminormedAddCommGroup Y] {ε : ℝ} (a : Y)
    (Z : Fin N → Y × V) : translatePositions a Z ∈ hardCoreSet ε N ↔ Z ∈ hardCoreSet ε N := by
  simp only [mem_hardCoreSet_iff, translatePositions_apply, dist_eq_norm,
    add_sub_add_right_eq_sub]

/-- A common translation of the positions preserves and reflects strict separation. -/
theorem translatePositions_mem_openHardCoreSet_iff [SeminormedAddCommGroup Y] {ε : ℝ} (a : Y)
    (Z : Fin N → Y × V) :
    translatePositions a Z ∈ openHardCoreSet ε N ↔ Z ∈ openHardCoreSet ε N := by
  simp only [mem_openHardCoreSet_iff, translatePositions_apply, dist_eq_norm,
    add_sub_add_right_eq_sub]

end TauCeti.HardSphere
