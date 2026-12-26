/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Logic.Equiv.Basic

/-!
# The negated pullback along an involution

For an involution `f` of a type `ι` and a module `M`, the map `v ↦ -(v ∘ f)` of `ι → M` is an
involutive linear equivalence, `LinearEquiv.negFunLeft`: in coordinates `(-v (f i))ᵢ`, sending the
basis vector `c eᵢ` to `-c e_{f i}`. The case `f = Fin.rev` reverses the order of coordinates and
negates them, as in the reflection of three particles on a line or the involution induced by the
reversal of an upper-unitriangular group on the adjacent quotient. The involution it induces on the
abelianized stabilizer uses instead the reversal `(i, j) ↦ (rev j, rev i)` of matrix positions.

## Main declarations

* `LinearEquiv.negFunLeft`: the negated pullback along an involution, with coordinates
  `LinearEquiv.negFunLeft_apply` and values on basis vectors `LinearEquiv.negFunLeft_single`.
* `LinearEquiv.negFunLeft_negFunLeft`, `LinearEquiv.negFunLeft_symm`: it is an involution.
-/

public section

open Function

namespace LinearEquiv

variable (R : Type*) (M : Type*) {ι : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  {f : ι → ι}

/-- The **negated pullback** `v ↦ -(v ∘ f)` along an involution `f` of `ι`, an involutive linear
equivalence of `ι → M`. -/
def negFunLeft (hf : Involutive f) : (ι → M) ≃ₗ[R] (ι → M) :=
  ofInvolutive (-LinearMap.funLeft R M f) fun v ↦ by
    ext i
    simp [LinearMap.funLeft_apply, hf i]

variable {R M}

/-- The `i`-th coordinate of the negated pullback of `v` along `f` is `-v (f i)`. -/
@[simp]
theorem negFunLeft_apply (hf : Involutive f) (v : ι → M) (i : ι) :
    negFunLeft R M hf v i = -v (f i) :=
  (rfl)

/-- The negated pullback along `f` sends the basis vector `c eᵢ` to `-c e_{f i}`. -/
@[simp]
theorem negFunLeft_single [DecidableEq ι] (hf : Involutive f) (i : ι) (c : M) :
    negFunLeft R M hf (Pi.single i c) = Pi.single (f i) (-c) := by
  ext j
  rw [negFunLeft_apply, ← Pi.neg_apply, ← Pi.single_neg]
  simpa only [comp_apply, Involutive.coe_toPerm, Involutive.toPerm_symm] using
    congrFun (Pi.single_comp_equiv (hf.toPerm f) i (-c)) j

/-- The negated pullback along an involution is an involution. -/
@[simp]
theorem negFunLeft_negFunLeft (hf : Involutive f) (v : ι → M) :
    negFunLeft R M hf (negFunLeft R M hf v) = v := by
  ext i
  simp [hf i]

/-- The negated pullback along an involution is its own inverse. -/
@[simp]
theorem negFunLeft_symm (hf : Involutive f) : (negFunLeft R M hf).symm = negFunLeft R M hf :=
  LinearEquiv.ext fun v ↦ by rw [symm_apply_eq, negFunLeft_negFunLeft]

end LinearEquiv
