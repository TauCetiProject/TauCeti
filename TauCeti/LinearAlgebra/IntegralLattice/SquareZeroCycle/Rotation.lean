/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.WeightedPairing

/-!
# Displacements of isometries rotating a square-zero cycle

For an isometry rotating the components by `k` and translating the cycle orthogonal by
a functional `f`, the class of `g(e) - e` for any degree-one vector `e` maps to `(f, k)`
under the joint negative and weighted pairing. This gives one inclusion in the image
description of the translation group without requiring the ambient lattice to be unimodular.
-/

public section

open Submodule
namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

/-- The weighted pairing of the displacement equals the rotation index times the degree. -/
theorem weightedPairing_isotropicQuotientMap_carrierEquiv_sub (g : Isometry L L) {k : ZMod n}
    (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) (e : L) :
    C.weightedPairing (L.isotropicQuotientMap C.nullClass ⟨g.carrierEquiv e - e,
      g.carrierEquiv_sub_mem_orthogonal_of_fixed
        (C.carrierEquiv_nullClass_of_perm g (Equiv.addRight k) hg) e⟩) =
        k * (L.integralForm C.nullClass e : ZMod n) := by
  rw [weightedPairing_apply]
  simp only [isotropicQuotientComp_def, IntegralLattice.isotropicQuotientMap,
    integralForm_restrictRadicalQuotientMap, coe_nullOrthogonalComp, map_sub, Int.cast_sub,
    mul_sub, Finset.sum_sub_distrib, C.sum_mul_integralForm_carrierEquiv_of_rotation g hg,
    add_sub_cancel_left]

/-- The translation law on the cycle orthogonal fixes the null class, whose image in
the isotropic quotient vanishes. -/
theorem carrierEquiv_nullClass_of_translation (g : Isometry L L)
    (f : Module.Dual ℤ C.isotropicQuotientOrthogonal)
    (hf : ∀ x : L, ∀ hx : x ∈ C.cycleOrthogonal,
      g.carrierEquiv x = x + f ⟨_, C.isotropicQuotientMap_mem_isotropicQuotientOrthogonal hx⟩ •
        C.nullClass) :
    g.carrierEquiv C.nullClass = C.nullClass := by
  have hz : (⟨_, C.isotropicQuotientMap_mem_isotropicQuotientOrthogonal
      C.nullClass_mem_cycleOrthogonal⟩ : C.isotropicQuotientOrthogonal) = 0 :=
    Subtype.ext (L.isotropicQuotientMap_self C.integralForm_nullClass_self)
  rw [hf C.nullClass C.nullClass_mem_cycleOrthogonal, hz, map_zero, zero_smul, add_zero]

/-- The translation law on the cycle orthogonal determines the functional coordinate
of the displacement without any condition on the action on components. -/
theorem negPairingOnOrthogonal_isotropicQuotientMap_carrierEquiv_sub (g : Isometry L L)
    (f : Module.Dual ℤ C.isotropicQuotientOrthogonal)
    (hf : ∀ x : L, ∀ hx : x ∈ C.cycleOrthogonal,
      g.carrierEquiv x = x + f ⟨_, C.isotropicQuotientMap_mem_isotropicQuotientOrthogonal hx⟩ •
        C.nullClass)
    (e : L) :
    C.negPairingOnOrthogonal (L.isotropicQuotientMap C.nullClass ⟨g.carrierEquiv e - e,
      g.carrierEquiv_sub_mem_orthogonal_of_fixed
        (C.carrierEquiv_nullClass_of_translation g f hf) e⟩) =
          L.integralForm e C.nullClass • f := by
  have hu := C.carrierEquiv_nullClass_of_translation g f hf
  apply LinearMap.ext
  rintro ⟨y, hy⟩
  rw [C.isotropicQuotientOrthogonal_eq_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have h := g.carrierEquiv_map_integralForm e x
  have hδ : L.integralForm (g.carrierEquiv e) C.nullClass =
      L.integralForm e C.nullClass := by
    simpa only [hu] using
      g.carrierEquiv_map_integralForm e C.nullClass
  rw [hf x hx, map_add, map_zsmul, hδ, zsmul_eq_mul, mul_comm _ (L.integralForm e C.nullClass)] at h
  rw [negPairingOnOrthogonal_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [isotropicQuotientMap, integralForm_restrictRadicalQuotientMap,
    map_sub, LinearMap.sub_apply, neg_sub]
  exact sub_eq_of_eq_add' h.symm

/-- The displacement represents the translation functional and rotation index scaled
by the degree of the input vector. -/
theorem negPairingOnOrthogonalProdWeightedPairing_isotropicQuotientMap_carrierEquiv_sub
    (g : Isometry L L)
    {k : ZMod n} (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k))
    (f : Module.Dual ℤ C.isotropicQuotientOrthogonal)
    (hf : ∀ x : L, ∀ hx : x ∈ C.cycleOrthogonal,
      g.carrierEquiv x = x + f ⟨_, C.isotropicQuotientMap_mem_isotropicQuotientOrthogonal hx⟩ •
        C.nullClass)
    (e : L) :
    C.negPairingOnOrthogonalProdWeightedPairing
      (L.isotropicQuotientMap C.nullClass ⟨g.carrierEquiv e - e,
        g.carrierEquiv_sub_mem_orthogonal_of_fixed
        (C.carrierEquiv_nullClass_of_perm g (Equiv.addRight k) hg) e⟩) =
          L.integralForm e C.nullClass • (f, k) := by
  rw [negPairingOnOrthogonalProdWeightedPairing_apply,
    C.negPairingOnOrthogonal_isotropicQuotientMap_carrierEquiv_sub g f hf,
    C.weightedPairing_isotropicQuotientMap_carrierEquiv_sub g hg,
    L.isSymm_integralForm.eq C.nullClass, Prod.smul_mk, zsmul_eq_mul, mul_comm k]

/-- For an isometry translating the cycle orthogonal, the displacement of any degree-one
class represents both the translation functional and the rotation index. -/
theorem negPairingOnOrthogonalProdWeightedPairing_isotropicQuotientMap_carrierEquiv_sub_of_one
    (g : Isometry L L)
    {k : ZMod n} (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k))
    (f : Module.Dual ℤ C.isotropicQuotientOrthogonal)
    (hf : ∀ x : L, ∀ hx : x ∈ C.cycleOrthogonal,
      g.carrierEquiv x = x + f ⟨_, C.isotropicQuotientMap_mem_isotropicQuotientOrthogonal hx⟩ •
        C.nullClass)
    (e : L) (he : L.integralForm e C.nullClass = 1) :
    C.negPairingOnOrthogonalProdWeightedPairing
      (L.isotropicQuotientMap C.nullClass ⟨g.carrierEquiv e - e,
        g.carrierEquiv_sub_mem_orthogonal_of_fixed
        (C.carrierEquiv_nullClass_of_perm g (Equiv.addRight k) hg) e⟩) = (f, k) := by
  rw [C.negPairingOnOrthogonalProdWeightedPairing_isotropicQuotientMap_carrierEquiv_sub
    g hg f hf, he, one_smul]

end TauCeti.IntegralLattice.SquareZeroCycle
