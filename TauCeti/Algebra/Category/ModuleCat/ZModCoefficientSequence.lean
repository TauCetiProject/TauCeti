/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Data.ZMod.MulCastHom
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The mod-`n` coefficient sequence

For a natural number `n`, multiplication by `n` on the integers followed by reduction modulo `n`
forms the sequence `ℤ → ℤ → ℤ/n` of `ℤ`-modules, which is the short exact sequence
`0 → ℤ → ℤ → ℤ/n → 0` when `n ≠ 0`. Universe lifting makes this coefficient sequence available
for homology constructions in arbitrary universes.

* `TauCeti.zmodCoefficientSequence` packages the multiplication and reduction maps.
* `TauCeti.zmodCoefficientSequence_shortExact` proves its short exactness for `n ≠ 0`.
* `TauCeti.zmodMulCastCoefficientSequence` is the sequence `ℤ/m → ℤ/n → ℤ/k`, for `m * k = n`,
  of multiplication by `k` and reduction modulo `k`, lifted along `ModuleCat.uliftFunctor`;
  `TauCeti.zmodMulCastCoefficientSequence_shortExact` proves its short exactness for `k ≠ 0`.
* `TauCeti.zmodCoefficientSequenceToMulCast` is the morphism from `ℤ → ℤ → ℤ/k` to this sequence
  given by reduction modulo `m` and modulo `n`.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti

/-- The universe-lifted coefficient sequence `ℤ → ℤ → ℤ/n`, whose first map is multiplication
by `n` and whose second map is reduction modulo `n`. The abbreviation keeps its objects and maps
definitionally equal to the prescribed module carriers in importing modules. -/
abbrev zmodCoefficientSequence (n : ℕ) : ShortComplex (ModuleCat.{u} ℤ) :=
  let Z := ModuleCat.of ℤ (ULift.{u} ℤ)
  let q : Z ⟶ ModuleCat.of ℤ (ULift.{u} (ZMod n)) := ModuleCat.ofHom
    ((AddEquiv.ulift.symm.toAddMonoidHom.comp (Int.castAddHom (ZMod n))).comp
      AddEquiv.ulift.toAddMonoidHom).toIntLinearMap
  ShortComplex.mk ((n : ℤ) • 𝟙 Z) q (by
    ext a
    simp [q, Z, AddEquiv.ulift, Equiv.ulift])

/-- The first coefficient map is multiplication by `n`. -/
@[simp]
theorem zmodCoefficientSequence_f (n : ℕ) :
    (zmodCoefficientSequence.{u} n).f = (n : ℤ) • 𝟙 (ModuleCat.of ℤ (ULift.{u} ℤ)) := rfl

/-- The second coefficient map reduces an integer modulo `n`. -/
@[simp↓]
theorem zmodCoefficientSequence_g_apply (n : ℕ) (z : ℤ) :
    (zmodCoefficientSequence.{u} n).g (ULift.up z) = ULift.up (z : ZMod n) := rfl

/-- For `n ≠ 0`, multiplication by `n` and reduction modulo `n` form a short exact coefficient
sequence, including after universe lifting. -/
theorem zmodCoefficientSequence_shortExact (n : ℕ) [NeZero n] :
    (zmodCoefficientSequence.{u} n).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro a
    constructor
    · intro ha
      have ha' : (a.down : ZMod n) = 0 := congrArg ULift.down ha
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a.down n).mp ha'
      exact ⟨ULift.up b, ULift.down_injective
        (by simpa [zmodCoefficientSequence] using hb.symm)⟩
    · rintro ⟨b, rfl⟩
      apply ULift.down_injective
      simp [zmodCoefficientSequence, AddEquiv.ulift, Equiv.ulift]
  · intro a b hab
    apply ULift.down_injective
    have hab' := congrArg ULift.down hab
    simpa [zmodCoefficientSequence, NeZero.ne n] using hab'
  · intro a
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective a.down
    exact ⟨ULift.up b, ULift.down_injective hb⟩

section MulCast

variable {m n : ℕ} (k : ℕ) (h : m * k = n)

/-- For `m * k = n`, the universe-lifted coefficient sequence `ℤ/m → ℤ/n → ℤ/k`, whose first map
is multiplication by `k` (`ZMod.mulCastHom`) and whose second map is reduction modulo `k`
(`ZMod.castHom`). Its maps are those of `ModuleCat.uliftFunctor`, written out so that the objects
are the prescribed module carriers in importing modules. -/
abbrev zmodMulCastCoefficientSequence : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ (ZMod.mulCastHom k h).toIntLinearMap ∘ₗ
      ULift.moduleEquiv.toLinearMap) :
        ModuleCat.of ℤ (ULift.{u} (ZMod m)) ⟶ ModuleCat.of ℤ (ULift.{u} (ZMod n)))
    (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
      (ZMod.castHom (Dvd.intro_left m h) (ZMod k)).toIntLinearMap ∘ₗ
        ULift.moduleEquiv.toLinearMap) :
        ModuleCat.of ℤ (ULift.{u} (ZMod n)) ⟶ ModuleCat.of ℤ (ULift.{u} (ZMod k))) (by
      ext ⟨a⟩
      exact (ZMod.exact_mulCastHom_castHom k h).apply_apply_eq_zero a)

/-- The first map of `ℤ/m → ℤ/n → ℤ/k` is multiplication by `k`. -/
@[simp↓]
theorem zmodMulCastCoefficientSequence_f_apply (a : ZMod m) :
    (zmodMulCastCoefficientSequence.{u} k h).f (ULift.up a) = ULift.up (ZMod.mulCastHom k h a) :=
  rfl

/-- The second map of `ℤ/m → ℤ/n → ℤ/k` is reduction modulo `k`. -/
@[simp↓]
theorem zmodMulCastCoefficientSequence_g_apply (a : ZMod n) :
    (zmodMulCastCoefficientSequence.{u} k h).g (ULift.up a) =
      ULift.up (ZMod.castHom (Dvd.intro_left m h) (ZMod k) a) :=
  rfl

/-- For `k ≠ 0` and `m * k = n`, multiplication by `k` and reduction modulo `k` form a short exact
coefficient sequence `0 → ℤ/m → ℤ/n → ℤ/k → 0`, including after universe lifting. -/
theorem zmodMulCastCoefficientSequence_shortExact (hk : k ≠ 0) :
    (zmodMulCastCoefficientSequence.{u} k h).ShortExact :=
  (ModuleCat.shortComplex_shortExact (ShortComplex.mk (ModuleCat.ofHom
      (ZMod.mulCastHom k h).toIntLinearMap) (ModuleCat.ofHom
        (ZMod.castHom (Dvd.intro_left m h) (ZMod k)).toIntLinearMap)
      (by ext a; exact (ZMod.exact_mulCastHom_castHom k h).apply_apply_eq_zero a))
    (ZMod.exact_mulCastHom_castHom k h) (ZMod.mulCastHom_injective k h hk)
    (ZMod.castHom_surjective (Dvd.intro_left m h))).map_of_exact (ModuleCat.uliftFunctor.{u} ℤ)

/-- The morphism from the integral coefficient sequence `ℤ → ℤ → ℤ/k` to `ℤ/m → ℤ/n → ℤ/k`,
for `m * k = n`, given by reduction modulo `m` and modulo `n` and the identity of `ℤ/k`. -/
def zmodCoefficientSequenceToMulCast :
    zmodCoefficientSequence.{u} k ⟶ zmodMulCastCoefficientSequence.{u} k h where
  τ₁ := (zmodCoefficientSequence m).g
  τ₂ := (zmodCoefficientSequence n).g
  τ₃ := 𝟙 _
  comm₁₂ := by
    ext ⟨a⟩
    exact (ZMod.intCast_natCast_mul_eq_mulCastHom k h a).symm
  comm₂₃ := by
    ext ⟨a⟩
    exact map_intCast (ZMod.castHom (Dvd.intro_left m h) (ZMod k)) a

/-- The first component of `zmodCoefficientSequenceToMulCast` is reduction modulo `m`. -/
@[simp]
theorem zmodCoefficientSequenceToMulCast_τ₁ :
    (zmodCoefficientSequenceToMulCast.{u} k h).τ₁ = (zmodCoefficientSequence m).g :=
  (rfl)

/-- The second component of `zmodCoefficientSequenceToMulCast` is reduction modulo `n`. -/
@[simp]
theorem zmodCoefficientSequenceToMulCast_τ₂ :
    (zmodCoefficientSequenceToMulCast.{u} k h).τ₂ = (zmodCoefficientSequence n).g :=
  (rfl)

/-- The third component of `zmodCoefficientSequenceToMulCast` is the identity of `ℤ/k`. -/
@[simp]
theorem zmodCoefficientSequenceToMulCast_τ₃ :
    (zmodCoefficientSequenceToMulCast.{u} k h).τ₃ = 𝟙 _ :=
  (rfl)

end MulCast

end TauCeti
