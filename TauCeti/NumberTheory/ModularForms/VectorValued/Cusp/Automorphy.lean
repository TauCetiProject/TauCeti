/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Coordinate

/-!
# Automorphy and bounds in cusp coordinates

Automorphy under a specified integral lift of a cusp generator gives a translation equation in
its scaling coordinate. Bounds at integral translates give bounds in an integral cusp scaling.
-/

namespace TauCeti.Subgroup.CuspDatum

open UpperHalfPlane
open scoped MatrixGroups

public noncomputable section

/-- Automorphy under an integral lift of the cusp generator becomes translation by the cusp
width after applying the inverse scaling. No structure on the codomain is required. -/
theorem apply_inv_smul_width_vadd {G : Subgroup SL(2, ℤ)} {V : Type*}
    (ρ : G → V → V) (F : ℍ → V)
    (haut : ∀ γ : G, ∀ τ : ℍ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (D : (G.map sl2zToPSL2R).CuspDatum) (γ : G)
    (hγ : sl2zToPSL2R (γ : SL(2, ℤ)) = D.generator) (z : ℍ) :
    F (D.scaling⁻¹ • (D.width +ᵥ z)) = ρ γ (F (D.scaling⁻¹ • z)) := by
  rw [inv_smul_width_vadd, ← hγ, UpperHalfPlane.sl2zToPSL2R_smul]
  exact haut γ (D.scaling⁻¹ • z)

/-- Boundedness at every integral translate supplies boundedness in an
integral cusp scaling coordinate. -/
theorem isBoundedAtImInfty_inv_smul
    {V : Type*} [NormedAddCommGroup V]
    {F : ℍ → V} (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ z in atImInfty, ‖F (g • z)‖ ≤ C)
    {G : Subgroup SL(2, ℤ)} (E : (G.map sl2zToPSL2R).CuspDatum)
    (g : SL(2, ℤ)) (hEs : E.scaling = sl2zToPSL2R g) :
    IsBoundedAtImInfty (fun z => F (E.scaling⁻¹ • z)) := by
  obtain ⟨C, hC⟩ := hbdd g⁻¹
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hC
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨C, A, fun z hz => ?_⟩
  rw [hEs, ← map_inv, UpperHalfPlane.sl2zToPSL2R_smul]
  exact hA z hz

end

end TauCeti.Subgroup.CuspDatum
