/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition
import TauCeti.RepresentationTheory.WeilDeligne.Special

/-!
# Checks for composition with an algebraic representation

* The composite does not depend on the basis, up to isomorphism.
* Composing with the dual of the standard representation gives the dual parameter.
* Composing `Sp(2)` with the standard representation keeps the nonzero monodromy, and composing any
  parameter with zero monodromy gives zero monodromy.
-/

namespace TauCeti.WeilDeligneParameter.AlgebraicCompositionChecks

open GeneralLinear GroupWeilDeligneParameter

attribute [local instance] standardComodule

variable {E W V : Type*} [Field E] [Group W] [TopologicalSpace W] [SeparatelyContinuousMul W]
  [AddCommGroup V] [Module E V] {deg : W →* Multiplicative ℤ} {q n : ℕ}
  (D : WeilDeligneParameter E W V deg q) (b b' : Module.Basis (Fin n) E V)

/-- Two bases give isomorphic composites. -/
example (M : Type*) [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebra E n) M]
    [FiniteDimensional E M] :
    Nonempty (Iso ((ofLinear D b).algebraicComp M) ((ofLinear D b').algebraicComp M)) :=
  ⟨(Iso.refl D).algebraicComp b M b'⟩

/-- The dual of the standard representation gives the dual parameter. -/
example :
    letI : Comodule E (coordinateHopfAlgebra E n) (Module.Dual E (Fin n → E)) :=
      Comodule.dual _ _ _
    Nonempty (Iso ((ofLinear D b).algebraicComp (Module.Dual E (Fin n → E))) D.dual) := by
  let _ : Comodule E (coordinateHopfAlgebra E n) (Module.Dual E (Fin n → E)) :=
    Comodule.dual _ _ _
  rw [algebraicComp_dual]
  exact ⟨(D.algebraicCompStandardIso b).dual⟩

/-- Zero monodromy is kept by every composition. -/
example (hD : D.N = 0) (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E (coordinateHopfAlgebra E n) M] [FiniteDimensional E M] :
    ((ofLinear D b).algebraicComp M).N = 0 := by
  rw [ofLinear_algebraicComp_N, hD, map_zero, map_zero]

/-- The monodromy of `Sp(2)` survives the standard representation. -/
example (hdeg : Continuous deg) (hq : (q : E) ≠ 0) (b : Module.Basis (Fin 2) E (Fin 2 → E)) :
    ((ofLinear (special (W := W) q 2 hdeg hq) b).algebraicComp (Fin 2 → E)).N ≠ 0 := by
  rw [ofLinear_algebraicComp_N, matrixDifferential_standardComodule]
  intro h
  have h' : LinearMap.toMatrix b b (special (W := W) q 2 hdeg hq).N = 0 :=
    Matrix.mulVecLin_injective (by rw [h, Matrix.mulVecLin_zero])
  exact special_N_ne_zero hdeg hq le_rfl ((LinearEquiv.map_eq_zero_iff _).1 h')

end TauCeti.WeilDeligneParameter.AlgebraicCompositionChecks
