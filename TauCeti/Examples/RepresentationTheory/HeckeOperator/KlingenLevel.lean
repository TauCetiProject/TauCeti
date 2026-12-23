/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.KlingenLevel.GSp4

/-!
# The Klingen Hecke operator on an unramified principal series of `GSp₄(ℚ₃)`

For `p = 3` and the Hecke parameters `(α, β, γ, δ) = (1, 1, 9, 9)`, the characteristic polynomial of
the double coset operator of `diag(p², p, p, 1)` on the Klingen invariants of the unramified
principal series is `(X - 1/3) (X - 3)² (X - 27)`
(`TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter`). The root
`1/3 = p⁻¹ α β` is isolated, so its eigenspace is the image of the spherical line
(`TauCeti.GSp.bijOn_isolatedRootProjection_klingenLevel_heckeParameterCharacter`), although the root
`3` is repeated.
-/

public section

open Module Polynomial Representation

namespace TauCeti.Examples.KlingenHeckeOperator

open GSp

variable {p : ℕ} [Fact p.Prime]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GSp (Fin 2) ℚ_[p]) V}
  {U : Module.End ℂ (invariants (ρ.comp ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
    (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype))}

/-- For `p = 3` and `(α, β, γ, δ) = (1, 1, 9, 9)` the characteristic polynomial is
`(X - 1/3) (X - 3)² (X - 27)`, with a repeated root. -/
example {c : ℂˣ} (hc : (c : ℂ) = 9) (hp : p = 3)
    (e : ρ.Equiv ((ofLinearCharacter ((heckeParameterCharacter (p := p) 1 c c).comp
      (borelDiag (Fin 2) ℚ_[p]))).coind
        (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toRepresentation)
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])))
          (klingenCocharacter (Fin 2) ℚ_[p] (Sum.inl 0) (padicPrimeUnit p)) v) :
    haveI := finite_invariants_klingenLevel_toZMod (heckeParameterCharacter_unitsMap 1 c c) e 0
    U.charpoly = (X - C (1 / 3)) * (X - C 3) ^ 2 * (X - C 27) := by
  have := finite_invariants_klingenLevel_toZMod (heckeParameterCharacter_unitsMap 1 c c) e 0
  have h₁ : (9 : ℂ) / 3 = 3 := by norm_num
  have h₂ : (9 : ℂ) * 9 / 3 = 27 := by norm_num
  rw [charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter (α := 1) rfl e hU, hc, hp]
  simp only [Units.val_one, one_mul, Nat.cast_ofNat, h₁, h₂]
  ring

end TauCeti.Examples.KlingenHeckeOperator
