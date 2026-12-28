/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The Frobenius of a reduced scheme is scheme-theoretically dominant

Let `p` be a prime and let `X` be a scheme in which `p` vanishes. The absolute Frobenius of `X` is
the identity on points and the `p`-th power map on sections. So it is scheme-theoretically dominant
exactly when the `p`-th power map is injective on sections, that is, when `X` is reduced.

For a quasi-compact and scheme-theoretically dominant morphism, the pullback of finite locally free
sheaves is faithful (`AlgebraicGeometry.Scheme.Modules.hom_ext_of_pullback_map_eq`). By the
instances of this file this applies to the Frobenius of a reduced scheme: a morphism of finite
locally free sheaves is zero if its Frobenius pullback is zero.

## Main results

* `AlgebraicGeometry.Scheme.isSchemeTheoreticallyDominant_frobenius_iff`: the absolute Frobenius of
  `X` is scheme-theoretically dominant if and only if `X` is reduced.
* `AlgebraicGeometry.Scheme.isSchemeTheoreticallyDominant_iterateFrobenius`: the iterated absolute
  Frobenius of a reduced scheme is scheme-theoretically dominant.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {p : ℕ} [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- The iterated absolute Frobenius of a reduced scheme is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_iterateFrobenius [IsReduced X] (n : ℕ) :
    IsSchemeTheoreticallyDominant (X.iterateFrobenius p hX n) :=
  .of_isDominant _

/-- The absolute Frobenius of a reduced scheme is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_frobenius [IsReduced X] :
    IsSchemeTheoreticallyDominant (X.frobenius p hX) :=
  .of_isDominant _

/-- **The absolute Frobenius is scheme-theoretically dominant if and only if the scheme is
reduced.** -/
theorem isSchemeTheoreticallyDominant_frobenius_iff :
    IsSchemeTheoreticallyDominant (X.frobenius p hX) ↔ IsReduced X := by
  refine ⟨fun h ↦ ⟨fun U ↦ (isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun s hs ↦ ?_⟩,
    fun _ ↦ inferInstance⟩
  apply (X.frobenius p hX).app_injective U
  rw [map_zero, Scheme.Hom.app_eq_appLE, frobenius_appLE_apply, ← map_pow, hs, map_zero]

end AlgebraicGeometry.Scheme
