/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.IdealLattice
public import TauCeti.NumberTheory.QuadraticOrder.ComplexFractionalIdeal
public import TauCeti.NumberTheory.QuadraticOrder.Maximal

/-!
# Area of ideal lattices of fundamental discriminant

For a negative fundamental discriminant `D`, the order of discriminant `D` is the ring of
integers. Its existing complex fractional ideal construction therefore has area
`‖c‖² · N(I) · √|D| / 2` after scaling by `c`, where `N(I)` is read in the ring of integers.
This allows the same fractional ideal representatives to be used for ideal classes and for
area computations on the associated complex lattices.
-/

public noncomputable section

open NumberField QuadraticAlgebra TauCeti.GlobalNumberFields
open scoped nonZeroDivisors Pointwise Real

namespace TauCeti.QuadraticOrder

variable {D : ℤ} {hD : D % 4 = 0 ∨ D % 4 = 1} [Fact (¬ IsSquare D)]

/-- For negative fundamental `D`, the area of `c · ι(I)` is the norm of the ideal `I` times
`‖c‖² · √|D| / 2`, with the norm taken after identifying the order with the ring of integers. -/
theorem covolume_smul_complexFractionalIdeal (hD0 : D ≤ 0) (hfund : Int.IsFundamentalDiscr D)
    (I : (numberFieldOrder D hD).invertibleProperFractionalIdeals) (c : ℂˣ) :
    ZLattice.covolume ((c : ℂ) • complexFractionalIdeal hD0 I.val) =
      ‖(c : ℂ)‖ ^ 2 *
        (FractionalIdeal.absNorm (fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund I).val : ℝ) *
        √|(D : ℝ)| / 2 := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hnegative : (D : ℚ) < 0 := by exact_mod_cast lt_of_le_of_ne hD0 hfund.ne_zero
  have : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr hnegative
  let σ : K →ₐ[ℚ] ℂ := complexEmbedding (Int.cast_nonpos.mpr hD0)
  let J := fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund I
  have hL : complexFractionalIdeal hD0 I.val =
      ((J : Submodule (𝓞 K) K).restrictScalars ℤ).map
        σ.toRingHom.toAddMonoidHom.toIntLinearMap := by
    ext z
    simp only [mem_complexFractionalIdeal_iff, Submodule.mem_map, Submodule.restrictScalars_mem,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_ofClass,
      FractionalIdeal.mem_coeToSubmodule]
    exact exists_congr fun x ↦
      and_congr (mem_fractionalIdealUnitsEquivOfIsFundamentalDiscr hfund).symm Iff.rfl
  rw [hL, mixedEmbedding.covolume_smul_map_fractionalIdeal
    (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0),
    QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hfund]

end TauCeti.QuadraticOrder
