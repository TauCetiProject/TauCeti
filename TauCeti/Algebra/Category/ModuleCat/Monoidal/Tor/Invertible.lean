/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# `Tor₁` of a quotient by a projective or invertible ideal

Let `I` be an ideal of a commutative ring `A` that is projective as an `A`-module. If no nonzero
element of an `A`-module `M` is killed by `I`, then `Tor₁^A(A ⧸ I, M) = 0`. Indeed the map
`M ⊗[A] I → M` is injective (`Ideal.lTensor_subtype_injective_of_forall_smul_eq_zero`), and the
short exact sequence `0 → I → A → A ⧸ I → 0` identifies `Tor₁^A(A ⧸ I, M)` with the kernel of this
map.

When `I` is invertible and `M = B` is a commutative `A`-algebra, the condition on `B` says that the
ideal `I B` is an invertible `B`-module (`Ideal.invertible_map_iff`). For instance, for a map of
prisms `(A, I) → (B, J)` the ideals `I` and `J = I B` are invertible, so `B ⊗^L_A A ⧸ I` is the
discrete module `B ⧸ J`.

## Main results

* `Ideal.isZero_Tor_one_quotient_of_forall_smul_eq_zero`: `Tor₁^A(A ⧸ I, M) = 0` when `I` is
  projective and no nonzero element of `M` is killed by `I`.
* `Ideal.isZero_Tor_one_quotient_of_invertible_map`: `Tor₁^A(A ⧸ I, B) = 0` when `I` and `I B` are
  invertible.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

namespace Ideal

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- **`Tor₁` of a quotient by a projective ideal.** If an ideal `I` of `A` is a projective
`A`-module and no nonzero element of `M` is killed by `I`, then `Tor₁^A(A ⧸ I, M) = 0`, that is,
`M ⊗[A] I → M` is injective.

Projectivity of `I` is needed: for `I = (x, y)` in `A = k[x, y]` and `M = A ⧸ (y)`, no nonzero
element of `M` is killed by `I`, but `Tor₁^A(A ⧸ I, M) = (y) ⧸ (x y, y ^ 2) ≠ 0`. -/
theorem isZero_Tor_one_quotient_of_forall_smul_eq_zero (I : Ideal A) [Module.Projective A I]
    (M : ModuleCat.{u} A) (h : ∀ x : M, (∀ a ∈ I, a • x = 0) → x = 0) :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A (A ⧸ I))).obj M) :=
  I.shortExact_quotientShortComplex.isZero_Tor_one_X₃ M
    (ModuleCat.isZero_Tor_succ_of_flat (.of A A) M 0)
    ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).1
      (lTensor_subtype_injective_of_forall_smul_eq_zero h))

/-- **`Tor₁` of a quotient by an invertible ideal that stays invertible.** If an ideal `I` of `A` is
an invertible `A`-module and the ideal `I B` it generates in an `A`-algebra `B` is an invertible
`B`-module, then `Tor₁^A(A ⧸ I, B) = 0`. -/
theorem isZero_Tor_one_quotient_of_invertible_map (I : Ideal A) [Module.Invertible A I]
    [Module.Invertible B (I.map (algebraMap A B))] :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A (A ⧸ I))).obj (.of A B)) :=
  isZero_Tor_one_quotient_of_forall_smul_eq_zero I (.of A B) fun x hx ↦
    (invertible_map_iff B).1 inferInstance x (by simpa only [Algebra.smul_def] using hx)

end Ideal
