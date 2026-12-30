/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.TopCoinvariants.Basic
public import TauCeti.RingTheory.MilnorK.Basic
import TauCeti.RingTheory.MilnorK.Exchange

/-!
# The top homology of the complex of frames and Milnor K-theory

Let `F` be a field for which tuples of vectors of `Fⁿ` in general position have common extensions
(`TauCeti.HasGeneralPositionVector`): an infinite field, or any field if `n ≤ 1`. Then the
coinvariants `Sₙ(F)` of the top homology of the complex of frames of `Fⁿ` are presented by the
classes `⟨a₁, …, aₙ⟩` with the exchange relation (`TauCeti.topFrameCoinvariantsLift`). The
Milnor symbols `{a₁, …, aₙ}` satisfy the same relation
(`TauCeti.MilnorK.symbol_ofFn_mul_sub_symbol_ofFn`), so there is a homomorphism
`Sₙ(F) → K_nᴹ(F)` with `⟨a₁, …, aₙ⟩ ↦ {a₁, …, aₙ}`, and it is onto. For `n = 1` it is the
identification of both sides with `Fˣ`, but for even `n ≠ 0` it kills the nonzero class `⟨1, …, 1⟩`.

## Main definitions

* `TauCeti.topFrameCoinvariantsToMilnorK F n`: the homomorphism `Sₙ(F) → K_nᴹ(F)`.

## Main results

* `TauCeti.eq_topFrameCoinvariantsToMilnorK`: it is the only additive map sending `⟨a₁, …, aₙ⟩` to
  `{a₁, …, aₙ}`.
* `TauCeti.topFrameCoinvariantsToMilnorK_surjective`: it is surjective.
* `TauCeti.topFrameCoinvariantsToMilnorK_one`: its value for `n = 1`.
* `TauCeti.not_injective_topFrameCoinvariantsToMilnorK`: it is not injective for even `n ≠ 0`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

namespace TauCeti

variable (F : Type*) [Field F] (n : ℕ) [HasGeneralPositionVector F (Fin n)]

/-- The homomorphism `Sₙ(F) → K_nᴹ(F)` from the coinvariants of the top homology of the complex of
frames of `Fⁿ`, for an infinite field `F` or `n ≤ 1`, sending `⟨a₁, …, aₙ⟩` to the symbol
`{a₁, …, aₙ}`. -/
def topFrameCoinvariantsToMilnorK : topFrameCoinvariants ℤ F n →+ MilnorK.degree F n :=
  (topFrameCoinvariantsLift
    (fun a ↦ (⟨_, MilnorK.symbol_ofFn_mem_degree a⟩ : MilnorK.degree F n)) fun a l u hu ↦
      Subtype.ext (by simpa using MilnorK.symbol_ofFn_mul_sub_symbol_ofFn a l u hu)).toAddMonoidHom

variable {F n}

@[simp]
theorem coe_topFrameCoinvariantsToMilnorK_topFrameClass (a : Fin n → Fˣ) :
    (topFrameCoinvariantsToMilnorK F n (topFrameClass ℤ a) : MilnorK F) =
      MilnorK.symbol (List.ofFn a) := by
  simp [topFrameCoinvariantsToMilnorK]

/-- `TauCeti.topFrameCoinvariantsToMilnorK` is the only additive map which sends each class
`⟨a₁, …, aₙ⟩` to the symbol `{a₁, …, aₙ}`. -/
theorem eq_topFrameCoinvariantsToMilnorK {f : topFrameCoinvariants ℤ F n →+ MilnorK.degree F n}
    (hf : ∀ a, (f (topFrameClass ℤ a) : MilnorK F) = MilnorK.symbol (List.ofFn a)) :
    f = topFrameCoinvariantsToMilnorK F n :=
  topFrameCoinvariants_addHom_ext fun a ↦ Subtype.ext (by simp [hf])

variable (F n) in
/-- The homomorphism `Sₙ(F) → K_nᴹ(F)` is surjective. -/
theorem topFrameCoinvariantsToMilnorK_surjective :
    Function.Surjective (topFrameCoinvariantsToMilnorK F n) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, -, hy⟩ := MilnorK.surjOn_degree_of_symbol_mem_image
    ((MilnorK.degree F n).subtype.toAddMonoidHom.comp (topFrameCoinvariantsToMilnorK F n))
    (A := ⊤) (n := n) (fun l hl ↦ by
      subst hl
      exact ⟨topFrameClass ℤ l.get, trivial, by simp⟩) hx
  exact ⟨y, Subtype.ext hy⟩

/-- For `n = 1` the homomorphism `Sₙ(F) → K_nᴹ(F)` is the identification of both sides with the
units of `F`. -/
theorem topFrameCoinvariantsToMilnorK_one (x : topFrameCoinvariants ℤ F 1) :
    topFrameCoinvariantsToMilnorK F 1 x =
      MilnorK.degreeOneEquiv (topFrameCoinvariantsOneEquiv F x) := by
  suffices topFrameCoinvariantsToMilnorK F 1 = MilnorK.degreeOneEquiv.toAddMonoidHom.comp
      (topFrameCoinvariantsOneEquiv F).toAddMonoidHom from DFunLike.congr_fun this x
  refine topFrameCoinvariants_addHom_ext fun a ↦ Subtype.ext ?_
  simp

/-- For even `n ≠ 0` the homomorphism `Sₙ(F) → K_nᴹ(F)` is not injective: it sends the nonzero class
`⟨1, …, 1⟩` to `{1, …, 1} = 0`. -/
theorem not_injective_topFrameCoinvariantsToMilnorK (hn : Even n) (h0 : n ≠ 0) :
    ¬ Function.Injective (topFrameCoinvariantsToMilnorK F n) := fun h ↦ by
  refine topFrameClass_ne_zero (k := ℤ) (R := F) hn 1 (h (Subtype.ext ?_))
  rw [coe_topFrameCoinvariantsToMilnorK_topFrameClass, map_zero]
  simp [Pi.one_def, h0]

end TauCeti
