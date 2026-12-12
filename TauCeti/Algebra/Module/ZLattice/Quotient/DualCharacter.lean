/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import TauCeti.Algebra.Group.AddChar.Quotient
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.ZLattice.AddChar
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Characters of a lattice quotient

For `M ≤ L` and a real bilinear form `B`, exponentiating the form gives a pairing between
`B.dualSubmodule M / B.dualSubmodule L` and `L / M`. It identifies the former quotient with
the circle-valued character group of `L / M` if `L` is discrete and `B` is nondegenerate on a
finite-dimensional space. No spanning condition on `L` is needed.

For a self-dual period lattice `L`, the characters of the smaller-period quotient `L / M`
are thus indexed by translations in `B.dualSubmodule M` modulo `L`. This is the pairing used
in finite theta inversion; see
`New.IsThetaFunction.sum_ratShift_sum_signedShift` in `Lib/Weil/Construction/FourierInversion.lean`
of lsernau/grh-lean (`72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (B : LinearMap.BilinForm ℝ V) {M L : Submodule ℤ V}

/-- The character of `L / (M ∩ L)` given by `y ↦ exp(2πi B(x,y))`, for `x` in the dual of `M`. -/
private noncomputable def dualAddChar (x : B.dualSubmodule M) :
    AddChar (L ⧸ (M.submoduleOf L).toAddSubgroup) Circle :=
  AddChar.quotientLift
    (Real.fourierChar.compAddMonoidHom ((B x).toAddMonoidHom.comp L.subtype.toAddMonoidHom))
    _ fun y hy ↦ by
      rw [Submodule.toAddSubgroup_submoduleOf, AddSubgroup.mem_addSubgroupOf,
        Submodule.mem_toAddSubgroup] at hy
      simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply]
      rw [← Set.mem_singleton_iff, ← Set.mem_preimage, Real.preimage_fourierChar_one]
      simpa only [Set.mem_range, Submodule.mem_one, algebraMap_int_eq, Int.coe_castRingHom] using
        B.mem_dualSubmodule.mp x.property y hy

@[simp]
private theorem dualAddChar_mk (x : B.dualSubmodule M) (y : L) :
    B.dualAddChar x (QuotientAddGroup.mk y) = Real.fourierChar (B x y) := by
  simp [dualAddChar]

/-- The class of `x` in the dual of `M` modulo its intersection with the dual of `L` gives the
character `y ↦ exp(2πi B(x,y))` on `L / (M ∩ L)`. -/
noncomputable def dualQuotientAddChar (M L : Submodule ℤ V) :
    B.dualSubmodule M ⧸ ((B.dualSubmodule L).submoduleOf (B.dualSubmodule M)).toAddSubgroup →+
      AddChar (L ⧸ (M.submoduleOf L).toAddSubgroup) Circle :=
  QuotientAddGroup.lift _
    { toFun := B.dualAddChar
      map_zero' := by
        apply AddChar.ext
        intro q
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        simp
      map_add' x x' := by
        apply AddChar.ext
        intro q
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
        simp [AddChar.map_add_eq_mul] }
    fun x hx ↦ AddMonoidHom.mem_ker.mpr (by
      apply AddChar.ext
      intro q
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [Submodule.toAddSubgroup_submoduleOf, AddSubgroup.mem_addSubgroupOf,
        Submodule.mem_toAddSubgroup] at hx
      refine (dualAddChar_mk B x y).trans ?_
      rw [AddChar.zero_apply, ← Set.mem_singleton_iff, ← Set.mem_preimage,
        Real.preimage_fourierChar_one]
      simpa only [Set.mem_range, Submodule.mem_one, algebraMap_int_eq, Int.coe_castRingHom] using
        B.mem_dualSubmodule.mp hx y y.property)

/-- The pairing on representatives is the real Fourier character evaluated at `B x y`. -/
@[simp]
theorem dualQuotientAddChar_mk_mk (x : B.dualSubmodule M) (y : L) :
    B.dualQuotientAddChar M L (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) =
      Real.fourierChar (B x y) := by
  rw [dualQuotientAddChar, QuotientAddGroup.lift_mk]
  exact dualAddChar_mk B x y

/-- The classes in the quotient of the duals give distinct characters of `L / (M ∩ L)`. -/
theorem dualQuotientAddChar_injective (M L : Submodule ℤ V) :
    Function.Injective (B.dualQuotientAddChar M L) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  refine eq_bot_iff.mpr fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  apply (QuotientAddGroup.eq_zero_iff x).mpr
  rw [Submodule.toAddSubgroup_submoduleOf, AddSubgroup.mem_addSubgroupOf,
    Submodule.mem_toAddSubgroup]
  refine B.mem_dualSubmodule.mpr fun y hy ↦ ?_
  have he := congr($(AddMonoidHom.mem_ker.mp hq) (QuotientAddGroup.mk (⟨y, hy⟩ : L)))
  rw [dualQuotientAddChar_mk_mk, AddChar.zero_apply, ← Set.mem_singleton_iff, ← Set.mem_preimage,
    Real.preimage_fourierChar_one] at he
  simpa only [Set.mem_range, Submodule.mem_one, algebraMap_int_eq, Int.coe_castRingHom] using he

end LinearMap.BilinForm

namespace LinearMap.BilinForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (B : LinearMap.BilinForm ℝ V) {M L : Submodule ℤ V} [DiscreteTopology L]

/-- Every character of a quotient of a discrete lattice is given by pairing with a vector in
its sublattice's dual, when the ambient bilinear form is nondegenerate. -/
theorem dualQuotientAddChar_surjective (hML : M ≤ L) (hB : B.Nondegenerate) :
    Function.Surjective (B.dualQuotientAddChar M L) := by
  intro ψ
  -- First lift the character to a real-linear form on the span of `L`, then extend to `V`.
  let W := Submodule.span ℝ (L : Set V)
  let L' := ZLattice.comap ℝ L W.subtype
  let incl : L' →+ L :=
    { toFun := fun y ↦ ⟨y, (ZLattice.mem_comap ℝ L W.subtype).mp y.property⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ψ' := ψ.compAddMonoidHom ((QuotientAddGroup.mk' _).comp incl)
  obtain ⟨ℓ, hℓ⟩ := ψ'.exists_continuousLinearMap_forall_apply_eq_circleExp
  obtain ⟨g, hg⟩ := ((2 * Real.pi)⁻¹ • ℓ.toLinearMap).exists_extend
  let x := (B.toDual hB).symm g
  have hval (y : L) : ψ (QuotientAddGroup.mk y) = Real.fourierChar (B x y) := by
    have hy : (y : V) ∈ W := Submodule.subset_span y.property
    let y' : L' := ⟨⟨y, hy⟩, y.property⟩
    have he : B x y = (2 * Real.pi)⁻¹ * ℓ y' := by
      rw [apply_toDual_symm_apply]
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
        smul_eq_mul, ContinuousLinearMap.coe_coe] using LinearMap.congr_fun hg (y' : W)
    have hincl : incl y' = y := rfl
    rw [Real.fourierChar_apply', he, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    simpa only [ψ', AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, hincl] using hℓ y'
  have hx : x ∈ B.dualSubmodule M := B.mem_dualSubmodule.mpr fun m hm ↦ by
    have he := (hval ⟨m, hML hm⟩).symm
    have hm' : (⟨m, hML hm⟩ : L) ∈ (M.submoduleOf L).toAddSubgroup := by
      rw [Submodule.toAddSubgroup_submoduleOf, AddSubgroup.mem_addSubgroupOf,
        Submodule.mem_toAddSubgroup]
      exact hm
    rw [(QuotientAddGroup.eq_zero_iff _).mpr hm', AddChar.map_zero_eq_one,
      ← Set.mem_singleton_iff, ← Set.mem_preimage, Real.preimage_fourierChar_one] at he
    simpa only [Set.mem_range, Submodule.mem_one, algebraMap_int_eq, Int.coe_castRingHom] using he
  refine ⟨QuotientAddGroup.mk (⟨x, hx⟩ : B.dualSubmodule M), ?_⟩
  apply AddChar.ext
  intro q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [dualQuotientAddChar_mk_mk, hval]

/-- The quotient of the duals of `M ≤ L` is canonically the circle-valued character group of
`L / M`. The lattice `L` need not span the ambient space. -/
noncomputable def dualQuotientAddCharEquiv (hML : M ≤ L) (hB : B.Nondegenerate) :
    B.dualSubmodule M ⧸ ((B.dualSubmodule L).submoduleOf (B.dualSubmodule M)).toAddSubgroup ≃+
      AddChar (L ⧸ (M.submoduleOf L).toAddSubgroup) Circle :=
  AddEquiv.ofBijective (B.dualQuotientAddChar M L)
    ⟨B.dualQuotientAddChar_injective M L, B.dualQuotientAddChar_surjective hML hB⟩

/-- On representatives the dual quotient equivalence is given by the exponentiated form. -/
@[simp]
theorem dualQuotientAddCharEquiv_mk_mk (hML : M ≤ L) (hB : B.Nondegenerate)
    (x : B.dualSubmodule M) (y : L) :
    B.dualQuotientAddCharEquiv hML hB (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) =
      Real.fourierChar (B x y) := by
  -- Unfolding the equivalence for rewriting exposes a conjunction-typed witness where
  -- the application lemma expects `Function.Bijective`. Specialize the lemma first.
  have happly : B.dualQuotientAddCharEquiv hML hB (QuotientAddGroup.mk x) =
      B.dualQuotientAddChar M L (QuotientAddGroup.mk x) :=
    AddEquiv.ofBijective_apply (B.dualQuotientAddChar M L) _ _
  rw [happly, dualQuotientAddChar_mk_mk]

end LinearMap.BilinForm
