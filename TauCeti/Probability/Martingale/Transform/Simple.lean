/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Basic

/-!
# Bundled simple scalar transforms

`MeasureTheory.SimpleFunc.predictableTransform` constructs an adapted simple path from an
arbitrary simple initial value and predictable simple coefficients. Its successor law
lets estimates for bundled simple paths apply to the usual `TauCeti.scalarTransform`.
The coefficient indexed by `n` multiplies the increment from `n` to `n + 1`.
-/

public section

namespace MeasureTheory.SimpleFunc

variable {Ω E 𝕂 : Type*} [AddCommGroup E] [SMul 𝕂 E]
  {m : MeasurableSpace Ω} {F : Filtration ℕ m}

/-- The adapted simple scalar transform with initial value `g₀`. The coefficient `c n`
is measurable at time `n` and multiplies the next increment of `f`. -/
def predictableTransform (g₀ : @SimpleFunc Ω (F 0) E)
    (f : (n : ℕ) → @SimpleFunc Ω (F n) E)
    (c : (n : ℕ) → @SimpleFunc Ω (F n) 𝕂) : (n : ℕ) → @SimpleFunc Ω (F n) E
  | 0 => g₀
  | n + 1 => (predictableTransform g₀ f c n).toLargerSpace (F.mono n.le_succ) +
      @SimpleFunc.map Ω (𝕂 × E) E (F (n + 1)) (fun z ↦ z.1 • z.2)
        (@SimpleFunc.pair Ω 𝕂 E (F (n + 1))
          ((c n).toLargerSpace (F.mono n.le_succ))
          (f (n + 1) - (f n).toLargerSpace (F.mono n.le_succ)))

@[simp]
theorem predictableTransform_zero (g₀ : @SimpleFunc Ω (F 0) E)
    (f : (n : ℕ) → @SimpleFunc Ω (F n) E)
    (c : (n : ℕ) → @SimpleFunc Ω (F n) 𝕂) : predictableTransform g₀ f c 0 = g₀ :=
  (rfl)

/-- The next simple transform value adds the predictable multiple of the next increment. -/
theorem predictableTransform_succ_apply (g₀ : @SimpleFunc Ω (F 0) E)
    (f : (n : ℕ) → @SimpleFunc Ω (F n) E)
    (c : (n : ℕ) → @SimpleFunc Ω (F n) 𝕂) (n : ℕ) (ω : Ω) :
    predictableTransform g₀ f c (n + 1) ω =
      predictableTransform g₀ f c n ω + c n ω • (f (n + 1) ω - f n ω) := by
  simp only [predictableTransform, _root_.add_apply, map_apply, pair_apply,
    _root_.sub_apply, coe_toLargerSpace_eq]

/-- Standard initialization identifies the bundled path with `TauCeti.scalarTransform`.
Its coefficient at zero is `v₀`, and its coefficient at `n + 1` is `c n`.
Use this bridge explicitly with `rw`. -/
theorem coe_predictableTransform (v₀ : @SimpleFunc Ω (F 0) 𝕂)
    (f : (n : ℕ) → @SimpleFunc Ω (F n) E)
    (c : (n : ℕ) → @SimpleFunc Ω (F n) 𝕂) (n : ℕ) :
    ⇑(predictableTransform (@SimpleFunc.map Ω (𝕂 × E) E (F 0) (fun z ↦ z.1 • z.2)
      (@SimpleFunc.pair Ω 𝕂 E (F 0) v₀ (f 0))) f c n) =
      TauCeti.scalarTransform (fun j ↦ Nat.casesOn j (⇑v₀) (fun k ↦ ⇑(c k)))
        (fun j ↦ ⇑(f j)) n := by
  induction n with
  | zero =>
    ext ω
    simp only [predictableTransform_zero, map_apply, pair_apply, TauCeti.scalarTransform_zero]
    rfl
  | succ n ih =>
    ext ω
    rw [predictableTransform_succ_apply, TauCeti.scalarTransform_succ, ih]

end MeasureTheory.SimpleFunc
