/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.Relrank
public import TauCeti.Algebra.Colimit.MulLeftRat
public import TauCeti.NumberTheory.LocalField.Unramified.Existence

/-!
# The colimit of the integers along the degrees of finite Galois extensions

Let `K` be a nonarchimedean local field and `Ω` a separably closed extension of `K`. Take one copy
of `ℤ` for each finite Galois extension `E` of `K` in `Ω`, with multiplication by the degree
`[E' : E]` as the transition map from `E` to `E'`. The colimit is `ℚ`, by the map that takes `n` at
level `E` to `n / [E : K]` (`relfinrankDirectLimitEquivRat`). This colimit is the character group
of the band of the local Kottwitz gerb.

## References

* R. E. Kottwitz, *B(G) for all local and global fields* (2014), §10.5, p. 47.
-/

public section

open IntermediateField

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [DecidableEq (FiniteGaloisIntermediateField K Ω)]

/-- For a nonarchimedean local field `K` and a separably closed extension `Ω`, the colimit of
copies of `ℤ` over the finite Galois extensions of `K` in `Ω`, along multiplication by the relative
degrees, is `ℚ`. The integer `n` at level `E` goes to `n / [E : K]`. -/
noncomputable def relfinrankDirectLimitEquivRat :
    AddCommGroup.DirectLimit (fun _ : FiniteGaloisIntermediateField K Ω ↦ ℤ)
      (fun E E' _ ↦ AddMonoidHom.mulLeft
        (relfinrank E.toIntermediateField E'.toIntermediateField : ℤ)) ≃+ ℚ :=
  AddCommGroup.DirectLimit.mulLeftEquivRat
    (d := fun E : FiniteGaloisIntermediateField K Ω ↦ Module.finrank K E)
    (fun _ ↦ Module.finrank_pos.ne')
    (fun E E' h ↦ by
      rw [← relfinrank_bot_left, ← relfinrank_bot_left,
        relfinrank_mul_relfinrank bot_le ((FiniteGaloisIntermediateField.le_iff E E').mp h)])
    fun m hm ↦ ⟨⟨unramifiedExtension K Ω m⟩, (finrank_unramifiedExtension hm).symm.dvd⟩

/-- `relfinrankDirectLimitEquivRat` takes `n` at level `E` to `n / [E : K]`. -/
@[simp] theorem relfinrankDirectLimitEquivRat_of (E : FiniteGaloisIntermediateField K Ω) (n : ℤ) :
    relfinrankDirectLimitEquivRat K Ω (AddCommGroup.DirectLimit.of _ _ E n) =
      n / Module.finrank K E :=
  AddCommGroup.DirectLimit.mulLeftEquivRat_of _ _ _ E n

end TauCeti
