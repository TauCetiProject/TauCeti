/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
  exact g.carrierEquiv_map_integralForm x y

@[simp] theorem restrictOfMapEq_apply (g : Isometry L M) (S : Submodule ℤ L) (T : Submodule ℤ M)
    (h : S.map g.carrierEquiv.toLinearMap = T) (x : S) :
    (g.restrictOfMapEq S T h).carrierEquiv (L.restrictCarrierEquiv S x) =
      M.restrictCarrierEquiv T (g.carrierEquiv.ofSubmodules S T h x) := by
  simp only [restrictOfMapEq, carrierEquiv_ofCarrierEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

variable (S : Submodule ℤ L)

/-- The subgroup of isometries preserving the submodule setwise. -/
def submoduleStabilizer : Subgroup (Isometry L L) where
  carrier := {g | S.map g.carrierEquiv.toLinearMap = S}
  one_mem' := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, carrierEquiv_one_apply,
      exists_eq_right]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    have he : (g * h).carrierEquiv.toLinearMap =
        g.carrierEquiv.toLinearMap.comp h.carrierEquiv.toLinearMap :=
      LinearMap.ext (carrierEquiv_mul_apply g h)
    rw [he, Submodule.map_comp, hh, hg]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [carrierEquiv_inv]
    rw [Submodule.map_symm_eq_iff]
    exact hg

@[simp] theorem mem_submoduleStabilizer_iff (g : Isometry L L) :
    g ∈ submoduleStabilizer S ↔ S.map g.carrierEquiv.toLinearMap = S := Iff.rfl

/-- Isometries out of a restricted lattice are determined by their values on the submodule. -/
theorem ext_restrict {e f : Isometry (L.restrict S) M}
    (h : ∀ x : S, e.carrierEquiv (L.restrictCarrierEquiv S x) =
      f.carrierEquiv (L.restrictCarrierEquiv S x)) : e = f := by
  apply carrierEquiv_injective
  ext x : 1
  obtain ⟨x, rfl⟩ := (L.restrictCarrierEquiv S).surjective x
  exact h x

/-- The action of the setwise stabilizer on the restricted lattice. -/
def restrictHom : submoduleStabilizer S →* Isometry (L.restrict S) (L.restrict S) where
  toFun g := g.val.restrictOfMapEq S S ((mem_submoduleStabilizer_iff S _).mp g.property)
  map_one' := by
    refine ext_restrict S fun x ↦ ?_
    rw [restrictOfMapEq_apply, carrierEquiv_one_apply]
    refine congrArg _ (Subtype.ext ?_)
    rw [LinearEquiv.ofSubmodules_apply, Subgroup.coe_one, carrierEquiv_one_apply]
  map_mul' g h := by
    refine ext_restrict S fun x ↦ ?_
    rw [restrictOfMapEq_apply, carrierEquiv_mul_apply, restrictOfMapEq_apply,
      restrictOfMapEq_apply]
    refine congrArg _ (Subtype.ext ?_)
    rw [LinearEquiv.ofSubmodules_apply, Subgroup.coe_mul, carrierEquiv_mul_apply,
      LinearEquiv.ofSubmodules_apply, LinearEquiv.ofSubmodules_apply]

@[simp] theorem restrictHom_apply (g : submoduleStabilizer S) (x : S) :
    (restrictHom S g).carrierEquiv (L.restrictCarrierEquiv S x) =
      L.restrictCarrierEquiv S
        (g.val.carrierEquiv.ofSubmodules S S ((mem_submoduleStabilizer_iff S _).mp g.property) x) :=
  restrictOfMapEq_apply _ _ _ _ _

/-- The restriction is trivial exactly when the submodule is fixed pointwise. -/
theorem mem_ker_restrictHom_iff (g : submoduleStabilizer S) :
    g ∈ (restrictHom S).ker ↔ ∀ x ∈ S, g.val.carrierEquiv x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg x hx
    have h := restrictHom_apply S g ⟨x, hx⟩
    rw [hg, carrierEquiv_one_apply] at h
    have he := congrArg Subtype.val ((L.restrictCarrierEquiv _).injective h.symm)
    rw [LinearEquiv.ofSubmodules_apply] at he
    exact he
  · intro hg
    refine ext_restrict S fun x ↦ ?_
    rw [restrictHom_apply, carrierEquiv_one_apply]
    refine congrArg _ (Subtype.ext ?_)
    rw [LinearEquiv.ofSubmodules_apply, hg x x.property]

end TauCeti.IntegralLattice.Isometry
