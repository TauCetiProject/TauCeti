/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.ZeroFree
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.CyclicFamily.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic

/-!
# Zero-free half-planes and cyclic families of Dirichlet characters

Raising the level adds Euler factors but does not change the orders in `0 < Re(s)`. Thus
zero-freeness at one modulus can be tested just on primitive characters of conductors dividing
that modulus. Over all moduli it can equivalently be tested on the cyclic families of primitive
characters. This lets a bound proved separately for each such family yield a statement about
all characters, including imprimitive ones.

`DirichletCharacter.zeroFreeRightOf_LFunction_iff_LFunction_ne_zero` converts the order-form
predicate `TauCeti.ZeroFreeRightOf` into nonvanishing of the values of `χ.LFunction` for an
arbitrary cutoff, with the principal character's pole excepted. It reads the order through
`DirichletCharacter.meromorphicOrderAt_LFunction_pos_iff`, whose principal case is the simple pole
`TauCeti.meromorphicOrderAt_LFunctionTrivChar_one`.
Combined with Mathlib's nonvanishing on `1 ≤ Re(s)` (away from `s = 1` for the principal
character), it gives
`DirichletCharacter.zeroFreeRightOf_one_LFunction`: every Dirichlet L-function is zero-free right
of `1`.

The reduction at the Riemann hypothesis threshold corresponds to Levent Alpöge's
`Formalism.HC.zeroFreeOn_of_levels` in `ExplicitFormulaErrorOfHostConditions.lean` and
`UpperTheory.Top.imprimitive` in `Imprimitive.lean` in the [published formalization][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005
-/

public section

open TauCeti

namespace DirichletCharacter

/-- Zero-freeness of `χ.LFunction` to the right of `σ`, measured by meromorphic order, is
nonvanishing of its values there, with the pole at `s = 1` of the principal character excepted. -/
theorem zeroFreeRightOf_LFunction_iff_LFunction_ne_zero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (σ : ℝ) :
    ZeroFreeRightOf σ χ.LFunction ↔
      ∀ s : ℂ, σ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0 := by
  rw [zeroFreeRightOf_iff]
  refine forall₂_congr fun s _ ↦ ⟨fun h hregular hzero ↦ h.not_gt
    (χ.meromorphicOrderAt_LFunction_pos_iff.mpr ⟨hzero, hregular.symm⟩), fun h ↦ ?_⟩
  refine le_of_not_gt fun hpos ↦ ?_
  obtain ⟨hzero, hregular⟩ := χ.meromorphicOrderAt_LFunction_pos_iff.mp hpos
  exact h hregular.symm hzero

/-- Every Dirichlet L-function is zero-free right of `1`: it has no zero with `1 < re s`
(`DirichletCharacter.LFunction_ne_zero_of_one_le_re`). For the principal character the pole at
`1` lies on the boundary line, outside this half-plane. -/
theorem zeroFreeRightOf_one_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ZeroFreeRightOf 1 χ.LFunction :=
  (χ.zeroFreeRightOf_LFunction_iff_LFunction_ne_zero 1).2 fun _ hs hχs ↦
    χ.LFunction_ne_zero_of_one_le_re hχs hs.le

/-- For a nonnegative threshold, lifting a character to a multiple of its level preserves
zero-freeness to the right of that threshold. The pole of a principal character is allowed. -/
@[simp]
theorem zeroFreeRightOf_LFunction_changeLevel_iff {M N : ℕ} [NeZero M] [NeZero N]
    (χ : DirichletCharacter ℂ M) (hMN : M ∣ N) {σ : ℝ} (hσ : 0 ≤ σ) :
    ZeroFreeRightOf σ (changeLevel hMN χ).LFunction ↔ ZeroFreeRightOf σ χ.LFunction := by
  simp only [zeroFreeRightOf_iff]
  exact forall₂_congr fun _ hs ↦ by
    rw [χ.meromorphicOrderAt_LFunction_changeLevel hMN (hσ.trans_lt hs).ne']

end DirichletCharacter

namespace TauCeti

open DirichletCharacter

/-- Zero-freeness for all characters modulo `N` is equivalent to zero-freeness for the primitive
characters whose conductors divide `N`. -/
theorem forall_zeroFreeRightOf_LFunction_iff_forall_level_dvd {N : ℕ} [NeZero N] {σ : ℝ}
    (hσ : 0 ≤ σ) :
    (∀ χ : DirichletCharacter ℂ N, ZeroFreeRightOf σ χ.LFunction) ↔
      ∀ ψ : PrimitiveDirichletCharacter, (ψ.level : ℕ) ∣ N →
        ZeroFreeRightOf σ ψ.character.LFunction := by
  refine ⟨fun h ψ hψ ↦ ?_, fun h χ ↦ ?_⟩
  · exact (ψ.character.zeroFreeRightOf_LFunction_changeLevel_iff hψ hσ).mp (h _)
  · let ψ := PrimitiveDirichletCharacter.of χ
    have hd : (ψ.level : ℕ) ∣ N := PrimitiveDirichletCharacter.level_of_dvd χ
    simpa only [ψ, PrimitiveDirichletCharacter.changeLevel_character_of] using
      (ψ.character.zeroFreeRightOf_LFunction_changeLevel_iff hd hσ).mpr (h ψ hd)

/-- To rule out zeros to the right of a nonnegative threshold for all Dirichlet characters,
it suffices and is necessary to do so for every member of every primitive cyclic family.
At threshold `1/2` this is the cyclic-family reduction of the generalized Riemann hypothesis. -/
theorem forall_zeroFreeRightOf_LFunction_iff_forall_mem_cyclicFamily {σ : ℝ} (hσ : 0 ≤ σ) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), ZeroFreeRightOf σ χ.LFunction) ↔
      ∀ ψ : PrimitiveDirichletCharacter, ∀ κ ∈ ψ.cyclicFamily,
        ZeroFreeRightOf σ κ.character.LFunction := by
  refine ⟨fun h _ κ _ ↦ h κ.level κ.character, fun h N _ ↦ ?_⟩
  exact (forall_zeroFreeRightOf_LFunction_iff_forall_level_dvd hσ).mpr fun ψ _ ↦
    h ψ ψ ψ.mem_cyclicFamily_self

end TauCeti
