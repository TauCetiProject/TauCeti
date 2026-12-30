/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group

/-!
# Restriction of integral lattice isometries

An isometry carrying one submodule onto another induces an isometry of the restricted
lattices. On the setwise stabilizer of a submodule this gives a group homomorphism
whose kernel fixes the submodule pointwise.
-/

public noncomputable section

namespace TauCeti.IntegralLattice.Isometry

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W}

/-- Restrict an isometry carrying `S` onto `T` to the corresponding lattices. -/
def restrictOfMapEq (g : Isometry L M) (S : Submodule ℤ L) (T : Submodule ℤ M)
    (h : S.map g.carrierEquiv.toLinearMap = T) : Isometry (L.restrict S) (M.restrict T) := by
  refine ofCarrierEquiv ((L.restrictCarrierEquiv S).symm.trans
    ((g.carrierEquiv.ofSubmodules S T h).trans (M.restrictCarrierEquiv T))) ?_
  intro x y
  obtain ⟨x, rfl⟩ := (L.restrictCarrierEquiv S).surjective x
  obtain ⟨y, rfl⟩ := (L.restrictCarrierEquiv S).surjective y
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [M.integralForm_restrictCarrierEquiv, L.integralForm_restrictCarrierEquiv]
  simpa only [LinearEquiv.ofSubmodules_apply] using g.carrierEquiv_map_integralForm x y

@[simp] theorem restrictOfMapEq_apply (g : Isometry L M) (S : Submodule ℤ L) (T : Submodule ℤ M)
    (h : S.map g.carrierEquiv.toLinearMap = T) (x : S) :
    (g.restrictOfMapEq S T h).carrierEquiv (L.restrictCarrierEquiv S x) =
      M.restrictCarrierEquiv T ⟨g.carrierEquiv x, by
        rw [← h]
        exact Submodule.mem_map_of_mem x.property⟩ := by
  simp only [restrictOfMapEq, carrierEquiv_ofCarrierEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg _ (Subtype.ext (LinearEquiv.ofSubmodules_apply _ _ _))

-- The simp normal form already follows from restrictOfMapEq_apply and symm_apply_apply.
/-- Reading the restricted image back in the ambient lattice recovers the original image. -/
theorem coe_restrictCarrierEquiv_symm_restrictOfMapEq_apply (g : Isometry L M)
    (S : Submodule ℤ L) (T : Submodule ℤ M) (h : S.map g.carrierEquiv.toLinearMap = T) (x : S) :
    ((M.restrictCarrierEquiv T).symm
      ((g.restrictOfMapEq S T h).carrierEquiv (L.restrictCarrierEquiv S x)) : M) =
        g.carrierEquiv x := by
  rw [restrictOfMapEq_apply, LinearEquiv.symm_apply_apply]

end TauCeti.IntegralLattice.Isometry

namespace Submodule

open TauCeti TauCeti.IntegralLattice TauCeti.IntegralLattice.Isometry

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W}

variable (S : Submodule ℤ L)

open scoped Pointwise

/-- The subgroup of isometries preserving the submodule setwise. -/
def latticeIsometryStabilizer : Subgroup (Isometry L L) :=
  (MulAction.stabilizer (L ≃ₗ[ℤ] L) S).comap (carrierEquivHom L)

@[simp] theorem mem_latticeIsometryStabilizer_iff (g : Isometry L L) :
    g ∈ latticeIsometryStabilizer S ↔ S.map g.carrierEquiv.toLinearMap = S := by
  rw [latticeIsometryStabilizer, Subgroup.mem_comap, carrierEquivHom_apply,
    Submodule.mem_stabilizer_submodule_iff_map_eq]
  have he : DistribSMul.toLinearMap ℤ L g.carrierEquiv = g.carrierEquiv.toLinearMap :=
    LinearMap.ext (LinearEquiv.smul_def g.carrierEquiv)
  rw [he]

/-- Isometries out of a restricted lattice are determined by their values on the submodule. -/
theorem latticeIsometry_ext_restrict {e f : Isometry (L.restrict S) M}
    (h : ∀ x : S, e.carrierEquiv (L.restrictCarrierEquiv S x) =
      f.carrierEquiv (L.restrictCarrierEquiv S x)) : e = f := by
  apply carrierEquiv_injective
  ext x : 1
  obtain ⟨x, rfl⟩ := (L.restrictCarrierEquiv S).surjective x
  exact h x

/-- The action of the setwise stabilizer on the restricted lattice. -/
def latticeIsometryRestrictHom :
    latticeIsometryStabilizer S →* Isometry (L.restrict S) (L.restrict S) where
  toFun g := g.val.restrictOfMapEq S S ((mem_latticeIsometryStabilizer_iff S _).mp g.property)
  map_one' := by
    refine latticeIsometry_ext_restrict S fun x ↦ ?_
    simp only [restrictOfMapEq_apply, Subgroup.coe_one, carrierEquiv_one_apply]
  map_mul' g h := by
    refine latticeIsometry_ext_restrict S fun x ↦ ?_
    simp only [restrictOfMapEq_apply, Subgroup.coe_mul, carrierEquiv_mul_apply]

@[simp] theorem latticeIsometryRestrictHom_apply (g : latticeIsometryStabilizer S) (x : S) :
    (latticeIsometryRestrictHom S g).carrierEquiv (L.restrictCarrierEquiv S x) =
      L.restrictCarrierEquiv S
        ⟨g.val.carrierEquiv x, by
          exact le_of_eq ((mem_latticeIsometryStabilizer_iff S _).mp g.property)
            (Submodule.mem_map_of_mem x.property)⟩ :=
  restrictOfMapEq_apply _ _ _ _ _

/-- The restriction is trivial exactly when the submodule is fixed pointwise. -/
theorem mem_ker_latticeIsometryRestrictHom_iff (g : latticeIsometryStabilizer S) :
    g ∈ (latticeIsometryRestrictHom S).ker ↔ ∀ x ∈ S, g.val.carrierEquiv x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg x hx
    have h := latticeIsometryRestrictHom_apply S g ⟨x, hx⟩
    rw [hg, carrierEquiv_one_apply] at h
    have he := congrArg Subtype.val ((L.restrictCarrierEquiv _).injective h.symm)
    exact he
  · intro hg
    refine latticeIsometry_ext_restrict S fun x ↦ ?_
    simp only [latticeIsometryRestrictHom_apply, carrierEquiv_one_apply, hg x x.property]

end Submodule
