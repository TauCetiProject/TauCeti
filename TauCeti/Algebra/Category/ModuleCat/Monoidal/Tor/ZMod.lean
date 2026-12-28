/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.RingTheory.Regular.Tor
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic

/-!
# Self-Tor of the integers modulo n

The degree-one Tor of `ZMod n` with itself over ℤ gives the degree −1 term of derived reduction
of `ZMod n` modulo `n`.

* `ModuleCat.torOneZModSelfIso` identifies this Tor module with `ZMod n` for `n ≠ 0`.
* `ModuleCat.torOneZModSelfIso_hom` describes the map through the regular quotient.
* `ModuleCat.isZero_torOneZModSelf_iff` shows that it vanishes precisely when `n = 0` or `n = 1`.
  In particular it is nonzero for every prime modulus.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  Calculation 3.1.1, p. 66, for the torsion formula for cyclic groups.
* `ModuleCat.torOneQuotientSpanSingletonSelfIso` and `Int.quotientSpanNatEquivZMod` for the
  ideal quotient computation and its identification with `ZMod n`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

/-- For `n ≠ 0`, the first Tor of `ZMod n` with itself over ℤ is isomorphic to `ZMod n`. -/
def torOneZModSelfIso {n : ℕ} (hn : n ≠ 0) :
    ((Tor (ModuleCat ℤ) 1).obj (of ℤ (ZMod n))).obj (of ℤ (ZMod n)) ≅ of ℤ (ZMod n) :=
  let e := (Int.quotientSpanNatEquivZMod n).toAddEquiv.toIntLinearEquiv.toModuleIso
  ((Tor (ModuleCat ℤ) 1).obj (of ℤ (ZMod n))).mapIso e.symm ≪≫
    ((Tor (ModuleCat ℤ) 1).mapIso e.symm).app _ ≪≫
    torOneQuotientSpanSingletonSelfIso (IsSMulRegular.of_ne_zero (Int.ofNat_ne_zero.mpr hn)) ≪≫ e

/-- The forward map transports both arguments to the ideal quotient, computes its self-Tor,
and identifies the quotient with `ZMod n`. -/
@[simp, reassoc]
theorem torOneZModSelfIso_hom {n : ℕ} (hn : n ≠ 0) :
    (torOneZModSelfIso hn).hom =
      let e := (Int.quotientSpanNatEquivZMod n).toAddEquiv.toIntLinearEquiv.toModuleIso
      ((Tor (ModuleCat ℤ) 1).obj (of ℤ (ZMod n))).map e.inv ≫
        ((Tor (ModuleCat ℤ) 1).map e.inv).app _ ≫
        (torOneQuotientSpanSingletonSelfIso
          (IsSMulRegular.of_ne_zero (Int.ofNat_ne_zero.mpr hn))).hom ≫ e.hom := by
  simp only [torOneZModSelfIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_hom]

/-- The first Tor of `ZMod n` with itself over ℤ vanishes exactly when `n = 0` or `n = 1`. -/
theorem isZero_torOneZModSelf_iff (n : ℕ) :
    IsZero (((Tor (ModuleCat ℤ) 1).obj (of ℤ (ZMod n))).obj (of ℤ (ZMod n))) ↔
      n = 0 ∨ n = 1 := by
  by_cases hn : n = 0
  · subst n
    -- `ZMod 0` is ℤ, so the first argument is flat.
    let : Module.Flat ℤ (of ℤ (ZMod 0)) := Module.Flat.self
    exact iff_of_true (isZero_Tor_succ_of_flat (of ℤ (ZMod 0)) (of ℤ (ZMod 0)) 0)
      (Or.inl rfl)
  rw [(torOneZModSelfIso hn).isZero_iff, isZero_iff_subsingleton, or_iff_right hn]
  exact ZMod.subsingleton_iff

example : IsZero (((Tor (ModuleCat ℤ) 1).obj (of ℤ (ZMod 0))).obj (of ℤ (ZMod 0))) :=
  (isZero_torOneZModSelf_iff 0).mpr (Or.inl rfl)

example : IsZero (((Tor (ModuleCat ℤ) 1).obj (of ℤ (ZMod 1))).obj (of ℤ (ZMod 1))) :=
  (isZero_torOneZModSelf_iff 1).mpr (Or.inr rfl)

example : ¬ IsZero (((Tor (ModuleCat ℤ) 1).obj (of ℤ (ZMod 2))).obj (of ℤ (ZMod 2))) :=
  mt (isZero_torOneZModSelf_iff 2).mp (by decide)

end ModuleCat
