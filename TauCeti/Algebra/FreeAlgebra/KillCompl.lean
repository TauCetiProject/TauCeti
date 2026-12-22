/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Logic.Function.Basic
import TauCeti.Algebra.FreeAlgebra

/-!
# Killing the generators of a free algebra outside the image of an injection

An injection `f : I → L` of index types embeds the free algebra on `I` in the free algebra on `L`.
We define the projection back, which kills the generators outside the image of `f`. It is the
analogue for free algebras of `MvPolynomial.killCompl`.

## Main definitions

* `FreeAlgebra.killCompl`: the projection along an injection.

## Main results

* `FreeAlgebra.killCompl_lift_ι_comp`: the projection is a retraction of the embedding.
-/

public section

noncomputable section

namespace FreeAlgebra

variable {R I L : Type*} [CommSemiring R] {f : I → L}

/-- The projection of the free algebra on `L` to the free algebra on `I` along an injection
`f : I → L`: it sends the generator `f i` to `i`, and the generators outside the image of `f` to
`0`. -/
def killCompl (_hf : Function.Injective f) : FreeAlgebra R L →ₐ[R] FreeAlgebra R I :=
  lift R (Function.extend f (ι R) 0)

@[simp]
theorem killCompl_ι (hf : Function.Injective f) (i : I) : killCompl hf (ι R (f i)) = ι R i := by
  rw [killCompl, lift_ι_apply, hf.extend_apply]

@[simp]
theorem killCompl_ι_eq_zero (hf : Function.Injective f) {l : L} (hl : ∀ i, f i ≠ l) :
    killCompl hf (ι R l) = 0 := by
  rw [killCompl, lift_ι_apply, Function.extend_apply' _ _ _ (not_exists.2 hl), Pi.zero_apply]

/-- The projection along `f` is a retraction of the embedding along `f`. -/
@[simp]
theorem killCompl_lift_ι_comp (hf : Function.Injective f) (x : FreeAlgebra R I) :
    killCompl hf (lift R (ι R ∘ f) x) = x := by
  have h : (killCompl hf).comp (lift R (ι R ∘ f)) = AlgHom.id R (FreeAlgebra R I) := by
    ext i
    simp
  exact DFunLike.congr_fun h x

/-- The projection does not change the constant term. -/
@[simp]
theorem algebraMapInv_killCompl (hf : Function.Injective f) (x : FreeAlgebra R L) :
    algebraMapInv (killCompl hf x) = algebraMapInv x := by
  have h : (algebraMapInv : FreeAlgebra R I →ₐ[R] R).comp (killCompl hf) = algebraMapInv := by
    ext l
    by_cases hl : ∃ i, f i = l
    · obtain ⟨i, rfl⟩ := hl
      simp
    · simp [killCompl_ι_eq_zero hf (not_exists.1 hl)]
  exact DFunLike.congr_fun h x

end FreeAlgebra
