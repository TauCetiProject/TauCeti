/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Det
public import TauCeti.Geometry.Lie.Subgroup.LinearChart
public import TauCeti.Topology.Algebra.Group.SplitCoordinates.Contracting

/-!
# Contracting vectors and contraction groups

A vector tends to zero under iteration exactly when all its nonzero
coordinates have scale less than one. The conjugation action on the
matrix algebra gives the same coordinates for group displacements.
-/

@[expose] public section

namespace Module.End

/-- Positive real diagonal coordinates for iteration of a linear map.
The same basis gives the contracting and expanding coordinates for the inverse. -/
structure PositiveEigenbasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Module.End ℝ V) (ι : Type*) where
  /-- The coordinate basis. -/
  b : Module.Basis ι ℝ V
  /-- The scale of each coordinate. -/
  eigenvalue : ι → ℝ
  /-- The scale is positive. -/
  eigenvalue_pos : ∀ i, 0 < eigenvalue i
  /-- The action scales each basis vector. -/
  apply_basis : ∀ i, F (b i) = eigenvalue i • b i

end Module.End

open Module.End (PositiveEigenbasis)
open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)

open Set Filter TauCeti TauCeti.ContinuousAut MulAction Subgroup
open scoped Topology

namespace Module.End.PositiveEigenbasis

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Module.End ℝ V} {D : Submodule ℝ V}
  (C : PositiveEigenbasis F ι)

section

variable [Finite ι]

/-- A finite linear coordinate system gives a topological embedding. -/
theorem isEmbedding_e : Topology.IsEmbedding C.b.equivFun := by
  have := Module.Finite.of_basis C.b
  exact C.b.equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding

theorem iterate (x : V) (i : ι) (n : ℕ) :
    C.b.equivFun (F^[n] x) i = C.eigenvalue i ^ n * C.b.equivFun x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Module.Basis.equivFun_apply] at ih ⊢
    rw [Function.iterate_succ_apply', C.b.repr_apply_eq_mul_of_apply_eq_smul C.b C.apply_basis,
      ih, pow_succ', mul_assoc]

/-- The contracting vectors lie in the sum of the weight spaces of scales below one. -/
theorem tendsto_iff (x : V) :
    Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬C.eigenvalue i < 1 → C.b.equivFun x i = 0 := by
  rw [C.isEmbedding_e.tendsto_nhds_iff]
  change Tendsto (fun n ↦ C.b.equivFun (F^[n] x)) atTop (𝓝 (C.b.equivFun 0)) ↔ _
  rw [map_zero, tendsto_pi_nhds]
  constructor
  · intro h i hi
    have ht : Tendsto (fun n ↦ ‖C.b.equivFun (F^[n] x) i‖) atTop (𝓝 0) := by simpa using (h i).norm
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n ↦ by
      rw [C.iterate, norm_mul, Real.norm_of_nonneg (pow_nonneg (C.eigenvalue_pos i).le _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_of_not_gt hi))
  · intro h i
    simp only [Pi.zero_apply, C.iterate]
    by_cases hi : C.eigenvalue i < 1
    · simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (C.eigenvalue_pos i).le hi).mul_const
          (C.b.equivFun x i)
    · simp [h i hi]

/-- The inverse action has reciprocal scales. -/
noncomputable def reversed {F' : Module.End ℝ V} (hi : F * F' = 1) :
    PositiveEigenbasis F' ι where
  b := C.b
  eigenvalue i := (C.eigenvalue i)⁻¹
  eigenvalue_pos i := inv_pos.mpr (C.eigenvalue_pos i)
  apply_basis i := by
    have := Module.Finite.of_basis C.b
    have he := DFunLike.congr_fun
      ((LinearMap.comp_eq_id_comm (f := F) (g := F')).mp hi) (C.b i)
    change F' (F (C.b i)) = C.b i at he
    rw [C.apply_basis, map_smul] at he
    exact (eq_inv_smul_iff₀ (C.eigenvalue_pos i).ne').mpr he

theorem reversed_e {F' : Module.End ℝ V} (hi : F * F' = 1) :
    (C.reversed hi).b.equivFun = C.b.equivFun := by
  rfl

theorem reversed_scale {F' : Module.End ℝ V} (hi : F * F' = 1) (i : ι) :
    (C.reversed hi).eigenvalue i = (C.eigenvalue i)⁻¹ := (rfl)

theorem tendsto_inv_iff {F' : Module.End ℝ V} (hi : F * F' = 1) (x : V) :
    Tendsto (fun n ↦ F'^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬1 < C.eigenvalue i → C.b.equivFun x i = 0 := by
  simpa only [reversed_e, reversed_scale, inv_lt_one₀ (C.eigenvalue_pos _)] using
    (C.reversed hi).tendsto_iff x

end

variable {E G : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* Eˣ} {s : G}
  (A : PositiveEigenbasis (Units.conjLinear ℝ (ρ s)) ι)

section

variable [Fintype ι]

open Classical in
/-- A diagonal adjoint action supplies the split coordinates of the entropy theorem. -/
noncomputable def splitCoordinates (hρ : Topology.IsClosedEmbedding ρ) :
    SplitCoordinates (conj s) E ι where
  ρ := (Units.coeHom E).comp ρ
  isEmbedding := by
    have := FiniteDimensional.completeSpace ℝ E
    exact Units.isOpenEmbedding_val.isEmbedding.comp hρ.isEmbedding
  e := A.b.equivFun.toContinuousLinearEquiv
  scale i := if ∀ g, A.b.equivFun ((ρ g : E) - 1) i = 0 then 1 else A.eigenvalue i
  scale_ne_zero i := by
    split
    · exact one_ne_zero
    · exact (A.eigenvalue_pos i).ne'
  scale_eq_one i h := ite_eq_left h
  diagonal g i := by
    split
    · next hz =>
      rw [one_mul]
      exact (hz _).trans (hz g).symm
    · change A.b.equivFun ((ρ (conj s g) : E) - 1) i =
        A.eigenvalue i * A.b.equivFun ((ρ g : E) - 1) i
      simp only [Module.Basis.equivFun_apply]
      rw [← A.b.repr_apply_eq_mul_of_apply_eq_smul A.b A.apply_basis,
        map_sub (Units.conjLinear ℝ (ρ s))]
      simp [conj_apply, Units.conjLinear_apply, mul_assoc]

theorem splitCoordinates_coord (hρ : Topology.IsClosedEmbedding ρ) (g : G) :
    (A.splitCoordinates hρ).coord g = A.b.equivFun ((ρ g : E) - 1) := by
  rw [SplitCoordinates.coord_apply]
  rfl

open Classical in
theorem splitCoordinates_scale (hρ : Topology.IsClosedEmbedding ρ) (i : ι) :
    (A.splitCoordinates hρ).scale i =
      if ∀ g, A.b.equivFun ((ρ g : E) - 1) i = 0 then 1 else A.eigenvalue i :=
  (rfl)

theorem splitCoordinates_scale_pos (hρ : Topology.IsClosedEmbedding ρ) (i : ι) :
    0 < (A.splitCoordinates hρ).scale i := by
  rw [splitCoordinates_scale]
  split
  · exact zero_lt_one
  · exact A.eigenvalue_pos i

end

variable [Finite ι]

/-- Read the contraction condition directly from the displacement coordinates. -/
theorem mem_contracting_iff (hρ : Topology.IsClosedEmbedding ρ) (g : G) :
    g ∈ contractingSubgroup (conj s) ↔
      ∀ i, 1 ≤ A.eigenvalue i → A.b.equivFun ((ρ g : E) - 1) i = 0 := by
  let := Fintype.ofFinite ι
  rw [mem_contractingSubgroup,
    (A.splitCoordinates hρ).tendsto_iterate_nhds_one_iff_coord_eq_zero, splitCoordinates_coord]
  refine forall_congr' fun i ↦ ?_
  rw [abs_of_pos (A.splitCoordinates_scale_pos hρ i), splitCoordinates_scale]
  split
  · next hz => simp [hz g]
  · rfl

/-- Conjugation by the inverse element has reciprocal scales. -/
noncomputable def inverse :
    PositiveEigenbasis (Units.conjLinear ℝ (ρ s⁻¹)) ι :=
  A.reversed (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem inverse_e : A.inverse.b.equivFun = A.b.equivFun := by
  unfold inverse
  exact A.reversed_e _

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem inverse_scale (i : ι) : A.inverse.eigenvalue i = (A.eigenvalue i)⁻¹ := (rfl)

end Module.End.PositiveEigenbasis
