/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Discriminant groups of primitive sublattices

In a unimodular lattice, pairing with a primitive sublattice surjects onto its integral dual.
Modulo the sublattice, the kernel of this pairing is the sum of the sublattice and its
orthogonal complement. This presents its discriminant group as a quotient of the ambient
integral lattice.
-/

public section

namespace TauCeti.IntegralLattice

open LinearMap TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {L : IntegralLattice V}

/-- For a primitive nondegenerate sublattice `S` of a unimodular lattice, pairing with `S`
identifies `L / (S + S^⊥)` with the discriminant group of `S`. -/
noncomputable def IsUnimodular.quotientSupOrthogonalEquivDiscriminantGroup (hL : L.IsUnimodular)
    (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate]
    (hS : Module.IsTorsionFree ℤ (L ⧸ S)) :
    (L ⧸ (S ⊔ L.integralForm.orthogonal S)) ≃ₗ[ℤ] (L.restrict S).DiscriminantGroup := by
  let R := L.restrict S
  let e : R.dualCarrier ≃ₗ[ℤ] Module.Dual ℤ S :=
    R.dualPairingEquiv.trans (L.restrictCarrierEquiv S).dualMap
  let f := e.symm.toLinearMap.comp (L.integralForm.compl₂ S.subtype)
  have hf : Function.Surjective f :=
    e.symm.surjective.comp (hL.integralForm_compl₂_surjective S hS)
  have hker : ker f = L.integralForm.orthogonal S := by
    have hp : L.integralForm.compl₂ S.subtype =
        S.dualRestrict.comp (LinearMap.flip L.integralForm) := by
      ext x y
      simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Submodule.dualRestrict_apply,
        LinearMap.flip_apply, Submodule.subtype_apply]
      exact L.isSymm_integralForm.eq x y
    simp only [f, LinearEquiv.ker_comp, hp, LinearMap.BilinForm.ker_dualRestrict_comp_flip]
  have hmap : S.map f = R.carrierInDual := by
    have h (x : S) : f x = Submodule.inclusion R.le_dualCarrier (L.restrictCarrierEquiv S x) := by
      apply e.injective
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      ext y
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, LinearMap.compl₂_apply,
        Submodule.subtype_apply]
      rw [← L.integralForm_restrictCarrierEquiv S x y]
      have hy := LinearMap.congr_fun
        (LinearMap.congr_fun R.integralForm_eq_dualPairingEquiv_comp (L.restrictCarrierEquiv S x))
        (L.restrictCarrierEquiv S y)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hy
    ext z
    rw [Submodule.mem_map, R.mem_carrierInDual_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h ⟨x, hx⟩]
      exact (L.restrictCarrierEquiv S ⟨x, hx⟩).property
    · intro hz
      obtain ⟨x, hx⟩ := (L.restrictCarrierEquiv S).surjective ⟨z.val, hz⟩
      refine ⟨x, x.property, (h x).trans ?_⟩
      exact Subtype.ext (congrArg (fun w : R ↦ (w : ℚ ⊗[ℤ] S)) hx)
  have hk : S ⊔ L.integralForm.orthogonal S = R.carrierInDual.comap f := by
    rw [← hmap, Submodule.comap_map_eq, hker]
  exact (Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotientComapEquivOfSupEqTop _ (by rw [LinearMap.range_eq_top.mpr hf, top_sup_eq]))

/-- The quotient equivalence sends the class of `x` to the class of the dual vector representing
the integral pairing of `x` with `S`. -/
theorem IsUnimodular.quotientSupOrthogonalEquivDiscriminantGroup_mk (hL : L.IsUnimodular)
    (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate]
    (hS : Module.IsTorsionFree ℤ (L ⧸ S)) (x : L) (z : (L.restrict S).dualCarrier)
    (hz : ∀ y : S, (L.restrict S).dualPairing z (L.restrictCarrierEquiv S y) =
      L.integralForm x y) :
    hL.quotientSupOrthogonalEquivDiscriminantGroup S hS (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk z := by
  simp only [quotientSupOrthogonalEquivDiscriminantGroup, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, quotientComapEquivOfSupEqTop_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext y
  simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, LinearMap.compl₂_apply,
    Submodule.subtype_apply, ← LinearEquiv.coe_toLinearMap (L.restrict S).dualPairingEquiv,
    dualPairingEquiv_toLinearMap]
  exact (hz y).symm

end TauCeti.IntegralLattice
