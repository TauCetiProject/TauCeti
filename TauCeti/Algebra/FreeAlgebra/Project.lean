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
# The projection of free algebras along an injection of generators

An injection `f : I → L` of index types embeds the free algebra on `I` in the free algebra on `L`.
We define the projection back, which kills the generators outside the image of `f`.

## Main definitions

* `FreeAlgebra.project`: the projection along `f`.

## Main results

* `FreeAlgebra.project_lift_ι_comp`: the projection is a retraction of the embedding.
-/

public section

noncomputable section

namespace FreeAlgebra

variable {R I L : Type*} [CommSemiring R] {f : I → L}

/-- The projection of the free algebra on `L` to the free algebra on `I` along an injection
`f : I → L`: it sends the generator `f i` to `i`, and the generators outside the image of `f` to
`0`. -/
def project (f : I → L) : FreeAlgebra R L →ₐ[R] FreeAlgebra R I :=
  lift R fun l => (Function.partialInv f l).elim 0 (ι R)

theorem project_ι (hf : Function.Injective f) (i : I) : project f (ι R (f i)) = ι R i := by
  simp [project, Function.partialInv_left hf]

theorem project_ι_of_ne {l : L} (hl : ∀ i, f i ≠ l) : project f (ι R l) = 0 := by
  simp [project, Function.partialInv, hl]

/-- The projection along `f` is a retraction of the embedding along `f`. -/
theorem project_lift_ι_comp (hf : Function.Injective f) (x : FreeAlgebra R I) :
    project f (lift R (ι R ∘ f) x) = x := by
  have h : (project f).comp (lift R (ι R ∘ f)) = AlgHom.id R (FreeAlgebra R I) := by
    ext i
    simp [project_ι hf]
  exact DFunLike.congr_fun h x

/-- The projection does not change the constant term. -/
@[simp]
theorem algebraMapInv_project (f : I → L) (x : FreeAlgebra R L) :
    algebraMapInv (project f x) = algebraMapInv x := by
  have h : (algebraMapInv : FreeAlgebra R I →ₐ[R] R).comp (project f) = algebraMapInv := by
    ext l
    cases h : Function.partialInv f l <;> simp [project, h]
  exact DFunLike.congr_fun h x

end FreeAlgebra
