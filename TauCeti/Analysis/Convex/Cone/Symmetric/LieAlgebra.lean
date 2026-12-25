/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Analysis.Convex.Cone.Symmetric.Basic
public import TauCeti.Geometry.Lie.Subgroup.Units.Stabilizer
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.InnerProductSpace.Projection.FixedPoint
import TauCeti.Geometry.Lie.Subgroup.Units.Orbit
import TauCeti.Topology.Algebra.MulAction.Stabilizer

/-!
# Infinitesimal automorphisms of a symmetric cone

The self-adjoint part evaluates bijectively at every interior point. Its inverse at a
fixed point gives the multiplication operators for the Jordan product. The proof uses
the spectral theorem and a common fixed point obtained by metric projection.

See Faraut and Korányi, *Analysis on Symmetric Cones*, Chapter I and Theorem III.3.1.
-/

public section

noncomputable section

open scoped Pointwise Manifold ContDiff
open Manifold MulAction NormedSpace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {C : Set V}
variable {e : V} {X : V →L[ℝ] V}

local notation "G" => stabilizer (V →L[ℝ] V)ˣ C

section Complete

variable [CompleteSpace V]

/-- A real eigenvector of a generator fixing an interior point cannot have nonzero
eigenvalue. The exponential line would stretch a segment centered at the point to
arbitrarily large length inside the cone. -/
theorem IsSelfDualCone.eq_zero_of_hasEigenvalue_of_apply_eq_zero (hC : IsSelfDualCone C)
    (he : e ∈ interior C) (hX : X ∈ (G).linearLieAlgebra) (hXe : X e = 0) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue X.toLinearMap μ) : μ = 0 := by
  by_contra hne
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  have hvp := norm_pos_iff.mpr hv.2
  let a := r / 2 / ‖v‖
  have ha : 0 < a := by unfold a; positivity
  let z := a • v
  have hz : ‖z‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, div_mul_cancel₀ _ hvp.ne']
  have hp : e + z ∈ C := hb (by
    simpa [Metric.mem_ball, dist_eq_norm, hz] using half_lt_self hr)
  have hm : e - z ∈ C := hb (by
    simpa [Metric.mem_ball, dist_eq_norm, hz] using half_lt_self hr)
  let b := (‖e‖ + 1) / ‖z‖
  have hzp : 0 < ‖z‖ := hz.symm ▸ half_pos hr
  have hb' : 0 < b := by unfold b; positivity
  let t := Real.log b / μ
  have hf : MapsTo (exp (t • X) : V →L[ℝ] V) C C :=
    mapsTo_iff_image_subset.mpr (mem_linearLieAlgebra_stabilizer_iff.mp hX t).subset
  have he' : exp (t • X) e = e :=
    ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [hXe])
  have hv' : X v = μ • v := hv.apply_eq_smul
  have hz' : exp (t • X) z = b • z := by
    have h : (t • X) z = (t * μ) • z := by
      simp [z, hv', smul_smul, mul_comm, mul_left_comm]
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ h, ← Real.exp_eq_exp_ℝ,
      div_mul_cancel₀ _ hne, Real.exp_log hb']
  have h1 := hf hp
  have h2 := hf hm
  rw [map_add, he', hz'] at h1
  rw [map_sub, he', hz'] at h2
  have hle := hC.norm_le_of_add_mem_of_sub_mem h1 h2
  rw [norm_smul, Real.norm_of_nonneg hb'.le, div_mul_cancel₀ _ hzp.ne'] at hle
  linarith

end Complete

variable [FiniteDimensional ℝ V]

local notation "𝔤" => Subgroup.linearLieSubalgebra (stabilizer (V →L[ℝ] V)ˣ C)
local notation "𝔨" => LieSubalgebra.skewAdjointSubalgebra 𝔤
local notation "𝔭" => LieSubalgebra.selfAdjointSubmodule 𝔤

/-- The Lie algebra of a self-dual cone is stable under the adjoint. -/
theorem IsSelfDualCone.star_mem_linearLieSubalgebra (hC : IsSelfDualCone C)
    (hX : X ∈ 𝔤) : star X ∈ 𝔤 :=
  Subgroup.star_mem_linearLieSubalgebra (fun _ hg ↦ hC.star_mem_stabilizer hg) hX

theorem IsSelfDualCone.one_mem_selfAdjointSubmodule (hC : IsSelfDualCone C) :
    1 ∈ 𝔭 :=
  LieSubalgebra.mem_selfAdjointSubmodule.mpr
    ⟨Subgroup.mem_linearLieSubalgebra_iff.mpr (one_mem_linearLieAlgebra_stabilizer
      (fun _ ht _ hx ↦ hC.smul_mem ht.le hx)),
      IsSelfAdjoint.one _⟩

/-- At any interior point of a self-dual cone, evaluation on the self-adjoint part
is injective. -/
theorem IsSelfDualCone.injective_eval_selfAdjointSubmodule (hC : IsSelfDualCone C)
    (he : e ∈ interior C) :
    Function.Injective ((ContinuousLinearMap.apply ℝ V e).toLinearMap.domRestrict 𝔭) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨hX, hs⟩ := LieSubalgebra.mem_selfAdjointSubmodule.mp P.property
  exact Subtype.ext ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero
    (isCompactOperator_of_locallyCompactSpace_dom P.val) hs.isSymmetric).mp
    fun _ ↦ hC.eq_zero_of_hasEigenvalue_of_apply_eq_zero he
      (Subgroup.mem_linearLieSubalgebra_iff.mp hX) hP)

/-- At a fixed interior point it suffices to know that the orthogonal automorphisms fix
the point. The reverse implication for the group stabilizer is unnecessary. -/
theorem IsSelfDualCone.mem_skewAdjointSubalgebra_iff_apply_eq_zero (hC : IsSelfDualCone C)
    (he : e ∈ interior C)
    (hfix : ∀ g ∈ G, Isometry (g : V →L[ℝ] V) → (g : V →L[ℝ] V) e = e)
    (hX : X ∈ 𝔤) : X ∈ 𝔨 ↔ X e = 0 := by
  refine ⟨Subgroup.apply_eq_zero_of_mem_skewAdjointSubalgebra hfix, fun h ↦ ?_⟩
  obtain ⟨⟨K, P⟩, ⟨hk, hp, rfl⟩, -⟩ :=
    LieSubalgebra.existsUnique_add_skewAdjoint_selfAdjoint
      (fun _ hx ↦ hC.star_mem_linearLieSubalgebra hx) hX
  have hk0 := Subgroup.apply_eq_zero_of_mem_skewAdjointSubalgebra hfix hk
  rw [add_apply, hk0, zero_add] at h
  have hP : (⟨P, hp⟩ : 𝔭) = 0 := hC.injective_eval_selfAdjointSubmodule he
    (h.trans (map_zero _).symm)
  have h0 : P = 0 := congrArg Subtype.val hP
  rwa [h0, add_zero]

/-- There is an interior point where the skew-adjoint subalgebra is exactly the kernel
of evaluation. -/
theorem IsSelfDualCone.exists_mem_interior_skewAdjointSubalgebra_iff_apply_eq_zero
    (hC : IsSelfDualCone C) (hn : (interior C).Nonempty) :
    ∃ x ∈ interior C, ∀ X ∈ 𝔤, X ∈ 𝔨 ↔ X x = 0 := by
  obtain ⟨x, hx, hf⟩ := hC.convex.exists_mem_interior_fixed_of_isometry hC.isClosed hn
  refine ⟨x, hx, fun _ hX ↦ hC.mem_skewAdjointSubalgebra_iff_apply_eq_zero hx ?_ hX⟩
  exact fun g hg ↦ hf (ContinuousLinearEquiv.unitsEquiv ℝ V g).toLinearEquiv
    (mem_stabilizer_iff.mp hg)

/-! ### Evaluation for symmetric cones -/

namespace IsSymmetricCone

/-- At every interior point the infinitesimal automorphisms span all velocities. -/
theorem surjective_eval_linearLieSubalgebra (hC : IsSymmetricCone C) (he : e ∈ interior C) :
    Function.Surjective
      ((ContinuousLinearMap.apply ℝ V e).toLinearMap.domRestrict (𝔤).toSubmodule) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  refine Subgroup.surjective_domRestrict_apply_of_not_isMeagre_orbit
    (hC.selfDual.isClosed.isClosed_stabilizer_set
      (fun _ ↦ Units.continuous_val.clm_apply continuous_const)) fun hm ↦ ?_
  refine not_isMeagre_of_isOpen isOpen_interior ⟨e, he⟩ (hm.mono fun y hy ↦ ?_)
  obtain ⟨g, hg, hgy⟩ := hC.transitive e he y hy
  exact ⟨⟨g, hg⟩, hgy⟩

/-- The dimension of the self-adjoint part is computed at an interior point fixed by
the orthogonal automorphisms. -/
theorem finrank_selfAdjointSubmodule (hC : IsSymmetricCone C) :
    Module.finrank ℝ 𝔭 = Module.finrank ℝ V := by
  obtain ⟨x, hx, hkx⟩ :=
    hC.selfDual.exists_mem_interior_skewAdjointSubalgebra_iff_apply_eq_zero hC.nonempty_interior
  refine (LinearEquiv.ofBijective _
    ⟨hC.selfDual.injective_eval_selfAdjointSubmodule hx, ?_⟩).finrank_eq
  intro y
  obtain ⟨⟨X, hX⟩, hxy⟩ := hC.surjective_eval_linearLieSubalgebra hx y
  obtain ⟨⟨K, P⟩, ⟨hk, hp, heq⟩, -⟩ :=
    LieSubalgebra.existsUnique_add_skewAdjoint_selfAdjoint
      (fun _ h ↦ hC.selfDual.star_mem_linearLieSubalgebra h) hX
  refine ⟨⟨P, hp⟩, ?_⟩
  have h : X x = y := hxy
  rw [heq, add_apply, (hkx K (LieSubalgebra.mem_skewAdjointSubalgebra.mp hk).1).mp hk,
    zero_add] at h
  exact h

/-- Evaluation at an interior point identifies the self-adjoint part with the ambient space. -/
def selfAdjointEvalEquiv (hC : IsSymmetricCone C) (he : e ∈ interior C) : 𝔭 ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective _
    ⟨hC.selfDual.injective_eval_selfAdjointSubmodule he,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hC.finrank_selfAdjointSubmodule).mp
        (hC.selfDual.injective_eval_selfAdjointSubmodule he)⟩

@[simp]
theorem selfAdjointEvalEquiv_apply (hC : IsSymmetricCone C) (he : e ∈ interior C) (P : 𝔭) :
    hC.selfAdjointEvalEquiv he P = (P : V →L[ℝ] V) e :=
  (rfl)

@[simp]
theorem selfAdjointEvalEquiv_symm_apply_apply (hC : IsSymmetricCone C) (he : e ∈ interior C)
    (x : V) : ((hC.selfAdjointEvalEquiv he).symm x : V →L[ℝ] V) e = x :=
  (hC.selfAdjointEvalEquiv he).apply_symm_apply x

/-- Each vector determines a unique self-adjoint infinitesimal automorphism by its
value at the chosen interior point. -/
theorem existsUnique_mem_selfAdjointSubmodule_apply_eq (hC : IsSymmetricCone C)
    (he : e ∈ interior C) (x : V) : ∃! P : V →L[ℝ] V, P ∈ 𝔭 ∧ P e = x := by
  let f := hC.selfAdjointEvalEquiv he
  refine ⟨(f.symm x).val, ⟨(f.symm x).property, f.apply_symm_apply x⟩, fun P ⟨hp, hx⟩ ↦ ?_⟩
  exact congrArg Subtype.val (f.injective (a₁ := ⟨P, hp⟩) (hx.trans (f.apply_symm_apply x).symm))

/-- The dimension of the Lie algebra is the dimension of the skew-adjoint
part plus the dimension of the space. -/
theorem finrank_linearLieSubalgebra (hC : IsSymmetricCone C) :
    Module.finrank ℝ (𝔤).toSubmodule = Module.finrank ℝ (𝔨).toSubmodule + Module.finrank ℝ V := by
  have h := (LieSubalgebra.cartanEquiv
    (fun _ hx ↦ hC.selfDual.star_mem_linearLieSubalgebra hx)).symm.finrank_eq
  rwa [Module.finrank_prod, hC.finrank_selfAdjointSubmodule] at h

end IsSymmetricCone

end Set
