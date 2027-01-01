/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.DeltaRing.Localization
public import TauCeti.RingTheory.DeltaRing.Log.Free.Flat

/-!
# Checks for free `δ_log`-rings

These examples exercise the free `δ_log`-ring on one generator over `ℤ_(p)`, the ring
`ℤ_(p){x}_δlog = ℤ_(p)[x, y_0, y_1, …]` with `y_0 = δ_log x` and `y_{n+1} = δ y_n`. Its Frobenius
sends `x` to `x ^ p * (1 + p * y_0)` and is faithfully flat. It is not of rank
one. Evaluating at the unit `-1` of `ℤ` for `p = 2` sends `y_0` to
`δ_log (-1) = δ (-1) * (-1) ^ (-2) = -1`.
-/

public section

noncomputable section

namespace TauCeti.Examples

open DeltaRing FreeDeltaLogAlgebra Multiplicative

section OneGenerator

variable (p : ℕ) [Fact p.Prime]

/-- The prime ideal `(p)` of `ℤ`. -/
local instance : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Int.ideal_span_isMaximal_of_prime p).isPrime

local notation "ℤ_(p)" => Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- The `δ`-structure on `ℤ_(p)` extending that of `ℤ`. -/
local instance : DeltaRing p ℤ_(p) :=
  localization (isUnit_algebraMap_frobenius_int (S := (Ideal.span {(p : ℤ)}).primeCompl))

-- The Frobenius of `ℤ_(p){x}_δlog` is faithfully flat, as that of `ℤ_(p)` is the identity.
example : (frobenius p (FreeDeltaLogAlgebra p ℤ_(p) Unit)).FaithfullyFlat := by
  have hφ : frobenius p ℤ_(p) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (RingHom.ext_int _ _)
  exact faithfullyFlat_frobenius (hφ ▸ .of_bijective Function.bijective_id)

-- `φ x = x ^ p * (1 + p * δ_log x)`.
example : frobenius p (FreeDeltaLogAlgebra p ℤ_(p) Unit) (X ()) =
    X () ^ p * (1 + (p : FreeDeltaLogAlgebra p ℤ_(p) Unit) *
      (logStructure p ℤ_(p) Unit).deltaLog (ofAdd (Finsupp.single () 1))) := by
  simp

-- `ℤ_(p){x}_δlog` is not of rank one: `δ_log x` is a variable of the polynomial ring.
example : ¬ (logStructure p ℤ_(p) Unit).IsRankOne := fun h ↦ by
  have h0 := (DeltaLogStructure.isRankOne_iff _).1 h (ofAdd (Finsupp.single () 1))
  rw [deltaLog_logStructure_generator] at h0
  simpa using congrArg (equivMvPolynomial p ℤ_(p) Unit) h0

end OneGenerator

-- At `p = 2`, evaluating the generator at the unit `-1` of `ℤ` sends `y_0` to `δ_log (-1) = -1`.
example : (lift (DeltaLogStructure.units 2 ℤ) (RingHom.id ℤ) (isDeltaMap_id 2 ℤ)
    fun _ : Unit ↦ -1).ringHom (Y () 0) = -1 := by
  simp [delta_int]

-- A `δ_log`-ring over `(A, M)` and a family in its monoid give exactly one morphism out of the free
-- `δ_log`-ring.
example {p : ℕ} [Fact p.Prime] {A M B L S : Type*} [CommRing A] [DeltaRing p A] [Monoid M]
    {α : M →* A} (D : DeltaLogStructure p α) [CommRing B] [DeltaRing p B] [CommMonoid L]
    {γ : L →* B} (E : DeltaLogStructure p γ) (f : D.Hom E) (g : S → L) :
    ∃! F : (D.free S).Hom E, F.comp (D.toFree S) = f ∧
      ∀ s, F.monoidHom (1, ofAdd (Finsupp.single s 1)) = g s :=
  ⟨DeltaLogStructure.freeLift f g, ⟨by simp, by simp⟩, fun _ hF ↦
    DeltaLogStructure.free_hom_ext (by simp [hF.1]) (by simp [hF.2])⟩

end TauCeti.Examples
