/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# `Tor₁` of a quotient by an ideal that becomes invertible

Let `B` be a commutative `A`-algebra and `I` an ideal of `A` that is an invertible `A`-module and
whose extension `I B` is an invertible `B`-module. Then `Tor₁^A(A ⧸ I, B) = 0`. Indeed the
`B`-linear surjection `B ⊗[A] I → I B` between invertible modules is bijective
(`Module.Invertible.bijective_of_surjective`), so `B ⊗[A] I → B` is injective, and the short exact
sequence `0 → I → A → A ⧸ I → 0` identifies `Tor₁^A(A ⧸ I, B)` with the kernel of this map.

For instance, for a map of prisms `(A, I) → (B, J)` the ideals `I` and `J = I B` are invertible, so
`B ⊗^L_A A ⧸ I` is the discrete module `B ⧸ J`.

## Main results

* `Ideal.isZero_Tor_one_quotient_of_invertible_map`: `Tor₁^A(A ⧸ I, B) = 0` when `I` and `I B` are
  invertible.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

namespace Ideal

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- **`Tor₁` of a quotient by an invertible ideal that stays invertible.** If an ideal `I` of `A` is
an invertible `A`-module and the ideal `I B` it generates in an `A`-algebra `B` is an invertible
`B`-module, then `Tor₁^A(A ⧸ I, B) = 0`, that is, `B ⊗[A] I → B` is injective.

Invertibility of `I` is needed: for `I = (x, y)` in `A = k[x, y]` and `B = A ⧸ (y)`, the ideal
`I B = (x)` of `k[x]` is invertible, but `Tor₁^A(A ⧸ I, B) = (y) ⧸ (x y, y ^ 2) ≠ 0`. -/
theorem isZero_Tor_one_quotient_of_invertible_map (I : Ideal A) [Module.Invertible A I]
    [Module.Invertible B (I.map (algebraMap A B))] :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A (A ⧸ I))).obj (.of A B)) := by
  -- The surjection `B ⊗[A] I → I B`, `b ⊗ x ↦ b x`, between invertible modules is bijective.
  let g := LinearMap.liftBaseChange B (Algebra.idealMap B I)
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨y, hy⟩ -
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨1 ⊗ₜ ⟨x, hx⟩, Subtype.ext (by simp [g])⟩
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul b y _ hy => exact (LinearMap.range g).smul_mem b hy
  have hinj : Function.Injective ((Submodule.subtype I).lTensor B) := by
    intro x y hxy
    have key (z : B ⊗[A] I) :
        TensorProduct.rid A B ((Submodule.subtype I).lTensor B z) = (g z : B) := by
      induction z using TensorProduct.inductionOn with
      | tmul b x => simp [g, Algebra.smul_def, mul_comm]
      | add z w hz hw => simp only [map_add, hz, hw, Submodule.coe_add]
    refine (Module.Invertible.bijective_of_surjective hg).injective (Subtype.ext ?_)
    rw [← key, ← key, hxy]
  exact I.shortExact_quotientShortComplex.isZero_Tor_one_X₃ (.of A B)
    (ModuleCat.isZero_Tor_succ_of_flat (.of A A) (.of A B) 0)
    ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).1 hinj)

end Ideal
