/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Nilpotent
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.LinearAlgebra.End.Exp

/-!
# Exponentials of adjoint actions on the enveloping algebra

Let `x` be an element of a rational Lie algebra `L` with locally nilpotent adjoint action. The
automorphism of the enveloping algebra `U(L)` induced by the inner automorphism `exp (ad x)` of `L`
is the exponential of the adjoint action of `x` on `U(L)`.

## Main results

* `UniversalEnvelopingAlgebra.map_expAd_eq_locallyNilpotentExp`.
-/

public section

open LieAlgebra Finset Module.End TauCeti TauCeti.UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ L
local notation "ιU" => _root_.UniversalEnvelopingAlgebra.ι ℚ

variable {x : L} (hx : ∀ y, ∃ k, (ad ℚ L x ^ k) y = 0)

/-- On `U(L)`, the automorphism induced by `exp (ad x)` is the exponential of the adjoint
action of `x` on `U(L)`. -/
theorem map_expAd_eq_locallyNilpotentExp (u : U) :
    map ℚ (expAd x hx).toLieHom u =
      locallyNilpotentExp (ad ℚ U (ιU x)) (exists_ad_ι_pow_apply_eq_zero hx) u := by
  induction u using induction_ι with
  | ι y =>
    obtain ⟨k, hk⟩ := hx y
    rw [map_ι, LieEquiv.coe_toLieHom, expAd_apply_eq_sum hx hk, locallyNilpotentExp_apply_eq_sum
      _ _ (k := k) (by rw [← LieHom.map_ad_pow, hk, map_zero]), map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [← LieHom.map_ad_pow, map_smul]
  | algebraMap r =>
    rw [AlgHom.commutes, locallyNilpotentExp_apply_eq_sum _ _ (k := 1)
      (by simp [Ring.lie_def, Algebra.commutes])]
    simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, hu, hv, locallyNilpotentExp_mul_of_leibniz fun a b ↦ by
      rw [← coe_innerDerivation, derivationLieAlgebra.leibniz, add_comm]]

end UniversalEnvelopingAlgebra
