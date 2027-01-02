/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Tuple
import TauCeti.GroupTheory.SemidirectProduct.CyclicTwo

/-!
# Inversion on the multiplicative group

Let `C₂` act by inversion on the multiplicative group `𝔾ₘ` over `ℚ`, with semidirect product `J`.
The coordinate of `𝔾ₘ`, extended by zero, is invariant under conjugation by `𝔾ₘ` and separates the
points `2` and `2⁻¹`, which `𝔾ₘ` does not conjugate. The invariants of `J` do not separate them.
-/

open TauCeti TauCeti.CommHopfAlgCat TauCeti.ConstantGroup TauCeti.DiagonalizableGroup WithConv
open TauCeti.HopfAlgebra

example :
    let β := inversionAction (Multiplicative ℤ)
    let ρ := β.diagonalizableAction ℚ
    let i := BialgHom.mapDomain (A := ℚ) (action ρ).coordinateInl.hom
    let χ : Multiplicative ℤ →* ℚˣ := zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)
    let n := (pointsMulEquiv (R := ℚ)).symm χ
    let x := (semidirectProductAlgEquiv ρ).symm
      (Pi.single 1 (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1))
    (∀ h, i h * i n * (i h)⁻¹ ≠ i n⁻¹) ∧
      (PiTensorProduct.tprod ℚ fun _ : Fin 1 ↦ x) ∈
        (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin 1) ∧
      (i n).ofConv x ≠ (i n⁻¹).ofConv x ∧
      ∀ F ∈ HopfAlgebra.conjugationInvariants ℚ (action ρ).coordinateHopfAlgebra,
        (i n⁻¹).ofConv F = (i n).ofConv F := by
  intro β ρ i χ n x
  have hχ : χ (.ofAdd 1) ≠ χ⁻¹ (.ofAdd 1) := fun h ↦ by
    norm_num [χ, Units.ext_iff] at h
  have hn : n⁻¹ = (pointsMulEquiv (R := ℚ)).symm χ⁻¹ := (map_inv _ χ).symm
  rw [hn]
  refine ⟨fun h ↦ ρ.conj_mapDomain_coordinateInl_ne h
      ((pointsMulEquiv (R := ℚ)).symm.injective.ne (ne_of_apply_ne (· (.ofAdd 1)) hχ)),
    ρ.tprod_semidirectProductAlgEquiv_symm_single_mem_tupleInvariantsAlong
      (by rw [conjugationInvariants_eq_classFunctions, classFunctions_eq_top]; trivial),
    β.ofConv_mapDomain_coordinateInl_semidirectProductAlgEquiv_symm_single_ne hχ,
    hn ▸ β.conjugationInvariants_apply_coordinateInl_inv (inversionAction_ofAdd_one _) n⟩
