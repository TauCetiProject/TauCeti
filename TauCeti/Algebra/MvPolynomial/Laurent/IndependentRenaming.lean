/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

/-!
# Independence of Laurent renaming operators

Renamings of the variables of the Laurent ring along distinct maps are linearly independent over
the target Laurent ring, over every commutative coefficient ring. This is Dedekind's character
independence argument: two distinct renamings differ at some variable `X_i` by the difference
`X_{f i} - X_{g i}` of distinct variables, which is regular in the Laurent ring
(`TauCeti.LaurentRing.isRegular_X_sub_X`). It is the Laurent counterpart of the polynomial
`TauCeti.linearIndependent_rename`.

## Main results

* `TauCeti.LaurentRing.linearIndependent_rename`: renamings along distinct maps of the variables
  are linearly independent over the target Laurent ring.
-/

public section

namespace TauCeti.LaurentRing

variable (R σ : Type*) [CommRing R]

/-- **Dedekind independence of Laurent renamings.** Renamings of the variables along distinct
maps `σ → τ` are linearly independent over the target Laurent ring, which multiplies their
values. This holds over every commutative ring, since two distinct renamings differ at a variable
by the regular element `X_{f i} - X_{g i}`. This is the Laurent counterpart of the polynomial
`TauCeti.linearIndependent_rename`. -/
theorem linearIndependent_rename (τ : Type*) :
    LinearIndependent (LaurentRing R τ)
      (fun f : σ → τ ↦ (rename f : LaurentRing R σ → LaurentRing R τ)) := by
  refine linearIndependent_monoidHom_of_isRegular
    (fun f : σ → τ ↦ ((rename f : LaurentRing R σ →ₐ[R] LaurentRing R τ) :
      LaurentRing R σ →* LaurentRing R τ)) fun f g hfg ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
  exact ⟨X i, by simpa using isRegular_X_sub_X (R := R) hi⟩

/-- Laurent renamings as `R`-linear maps are independent over the target Laurent ring
acting by multiplication on their values. This is the Laurent counterpart of
`TauCeti.linearIndependent_rename_toLinearMap`. -/
theorem linearIndependent_rename_toLinearMap (τ : Type*) :
    LinearIndependent (LaurentRing R τ) (fun f : σ → τ ↦ (rename (R := R) f).toLinearMap) := by
  apply LinearIndependent.of_comp (LinearMap.ltoFun R _ _ (LaurentRing R τ))
  exact linearIndependent_rename R σ τ

end TauCeti.LaurentRing
