/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.ZMod.SignReduction

/-!
# Cyclotomic restriction with bounded dyadic order

If an automorphism has small `2`-part of its order on a field containing a real dyadic
layer, its exponent is a sign on a smaller layer. The loss of dyadic levels is at most
that `2`-part's exponent. This is the short-orbit congruence underlying the discarded
prime estimate in Levent Alpöge's `Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in
[`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open IntermediateField NumberField _root_.IsCyclotomicExtension.Rat

namespace TauCeti.IsCyclotomicExtension.Rat

/-- If `E` contains the real dyadic layer of level `2 ^ (n + j + 2)` and the order of `σ`
on `E` is not divisible by `2 ^ (j + 1)`, then its cyclotomic exponent reduces to a sign
modulo `2 ^ (n + 2)`. -/
theorem unitsMap_eq_one_or_neg_one_of_not_dvd_orderOf_restrictNormal
    {N n j : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
    [_root_.IsCyclotomicExtension {N} ℚ L] (h : 2 ^ (n + j + 2) ∣ N)
    (E : IntermediateField ℚ L) [Normal ℚ E] (hE : realCyclotomicSubfield h ≤ E)
    (σ : Gal(L/ℚ)) (hσ : ¬ 2 ^ (j + 1) ∣ orderOf (σ.restrictNormal E)) :
    let h' : 2 ^ (n + 2) ∣ N := (pow_dvd_pow 2 (show n + 2 ≤ n + j + 2 by omega)).trans h
    ZMod.unitsMap h' (galEquivZMod N L σ) = 1 ∨ ZMod.unitsMap h' (galEquivZMod N L σ) = -1 := by
  intro h'
  let r := orderOf (σ.restrictNormal E)
  have hfix : σ ^ r ∈ E.fixingSubgroup := by
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
    exact pow_orderOf_eq_one (σ.restrictNormal E)
  have hu : (ZMod.unitsMap h (galEquivZMod N L σ)) ^ r ∈ Subgroup.zpowers (-1) := by
    simpa only [map_pow] using Subgroup.mem_zpowers_neg_one_iff.mpr
      ((realCyclotomicSubfield_le_iff h E).mp hE _ hfix)
  have hs := ZMod.unitsMap_mem_zpowers_neg_one_of_pow hσ hu
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp] at hs
  exact Subgroup.mem_zpowers_neg_one_iff.mp hs

end TauCeti.IsCyclotomicExtension.Rat
