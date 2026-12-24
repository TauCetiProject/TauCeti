/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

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
    ext x
    rw [mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff,
      LinearMap.ext_iff, LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun h y hy ↦ (L.isSymm_integralForm.eq y x).trans (h ⟨y, hy⟩),
      fun h y ↦ (L.isSymm_integralForm.eq x y).trans (h y y.property)⟩
  have hmap : S.map f = R.carrierInDual := by
    have h (x : S) : f x = Submodule.inclusion R.le_dualCarrier (L.restrictCarrierEquiv S x) := by
      apply e.injective
      rw [show e (f x) = (L.integralForm.compl₂ S.subtype) x by exact e.apply_symm_apply _]
      ext y
      have hy := congrArg (fun g : Module.Dual ℤ R ↦ g (L.restrictCarrierEquiv S y))
        (LinearMap.congr_fun R.integralForm_eq_dualPairingEquiv_comp (L.restrictCarrierEquiv S x))
      exact ((L.integralForm_restrictCarrierEquiv S x y).symm.trans hy)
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
  have hk : ker (R.carrierInDual.mkQ.comp f) = S ⊔ L.integralForm.orthogonal S := by
    rw [ker_comp, Submodule.ker_mkQ, ← hmap, Submodule.comap_map_eq, hker]
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℤ L) (by simp [hk])).trans
    ((R.carrierInDual.mkQ.comp f).quotKerEquivOfSurjective (R.carrierInDual.mkQ_surjective.comp hf))

end TauCeti.IntegralLattice
