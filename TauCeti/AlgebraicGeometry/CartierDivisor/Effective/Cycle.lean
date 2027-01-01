/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.AlgebraicCycle
public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# The cycle of an effective Cartier divisor

Let `D = V(I)` be an effective Cartier divisor on a locally Noetherian integral scheme `X`. The
coefficient of the algebraic cycle of `D` at a point `x` of codimension one is the length of the
local ring `𝒪_{D,x} = 𝒪_{X,x} ⧸ I_x`
(`Scheme.IdealSheafData.IsEffectiveCartier.toAlgebraicCycle_toCartierDivisor_apply`). So the cycle
of `D` as a Cartier divisor is the fundamental cycle of the closed subscheme `D`, which counts each
component of `D` with the length of its local ring.
-/

public section

open Order TauCeti.AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- **The cycle of an effective Cartier divisor.** At a point `x` of codimension one, the cycle of
an effective Cartier divisor `D = V(I)` has the coefficient `length(𝒪_{X,x} ⧸ I_x)`, the length of
the local ring of `D`. -/
theorem IsEffectiveCartier.toAlgebraicCycle_toCartierDivisor_apply {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) {x : X} (hx : coheight x = 1) :
    hI.toCartierDivisor.toAlgebraicCycle x =
      (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalkIdeal x)).toNat := by
  obtain ⟨U, hxU, a, ha, hUa⟩ := (isEffectiveCartier_iff I).mp hI x
  have : Nonempty U.val := ⟨⟨x, hxU⟩⟩
  have ha0 : a ≠ 0 := ha.isLeftRegular.ne_zero
  rw [CartierDivisor.toAlgebraicCycle_apply_eq_ord
    (CartierDivisor.isLocalEquationAt_iff.mpr
      ⟨U.val, hxU, (hI.toCartierDivisor_restrict U ha0 hUa).symm⟩), Units.val_mk0,
    ← X.algebraMap_germ_eq_germToFunctionField hxU a, ord_algebraMap_stalk hx,
    I.stalkIdeal_eq_map U x hxU, hUa, Ideal.map_span, Set.image_singleton, Ring.ord]

end AlgebraicGeometry.Scheme.IdealSheafData
