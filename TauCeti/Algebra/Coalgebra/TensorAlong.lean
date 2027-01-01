/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.Along

/-!
# Base change of a coalgebra along a ring homomorphism

For a ring homomorphism `f : A →+* B` and a coalgebra `C` over `A`, the extension of scalars
`TauCeti.TensorAlong f C = B ⊗[A, f] C` is a coalgebra over `B`, cocommutative when `C` is. The type
synonym allows `B = A` with `f` an endomorphism of `A` other than the identity, for which the
structure `f.toAlgebra` cannot be installed as an instance.

## Main definitions

* `TauCeti.TensorAlong.instCoalgebraStruct`: the counit and the comultiplication over `B`.
* `TauCeti.TensorAlong.instCoalgebra`: the coalgebra structure over `B`.

## Main results

* `TauCeti.TensorAlong.instIsCocomm`: base change preserves cocommutativity.
* `TauCeti.TensorAlong.counit_tmul`, `TauCeti.TensorAlong.comul_tmul`: the counit and the
  comultiplication on pure tensors, which do not depend on the coalgebra axioms.
-/

public section

noncomputable section

open Coalgebra
open scoped TensorProduct

namespace TauCeti.TensorAlong

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
  (C : Type*) [AddCommMonoid C] [Module A C]

/-- The counit and the comultiplication of `B ⊗[A, f] C`, for `C` with a counit and a
comultiplication over `A` which need not satisfy the coalgebra axioms. -/
instance instCoalgebraStruct [CoalgebraStruct A C] : CoalgebraStruct B (TensorAlong f C) :=
  letI := f.toAlgebra
  (inferInstance : CoalgebraStruct B (B ⊗[A] C))

/-- The base change `B ⊗[A, f] C` of an `A`-coalgebra is a `B`-coalgebra. -/
instance instCoalgebra [Coalgebra A C] : Coalgebra B (TensorAlong f C) :=
  letI := f.toAlgebra
  (inferInstance : Coalgebra B (B ⊗[A] C))

/-- The base change of a cocommutative coalgebra is cocommutative. -/
instance instIsCocomm [Coalgebra A C] [IsCocomm A C] : IsCocomm B (TensorAlong f C) :=
  letI := f.toAlgebra
  (inferInstance : IsCocomm B (B ⊗[A] C))

variable {f C} [CoalgebraStruct A C]

@[simp]
theorem counit_tmul (b : B) (c : C) :
    counit (R := B) (tmul b c : TensorAlong f C) = b * f (counit (R := A) c) := by
  rw [mul_comm, tmul_def]
  exact letI := f.toAlgebra; TensorProduct.counit_tmul b c

/-- The comultiplication of `B ⊗[A, f] C` on `b ⊗ c` is `b` times the image of the comultiplication
of `c` under the two tautological maps. -/
@[simp]
theorem comul_tmul (b : B) (c : C) :
    comul (R := B) (tmul b c : TensorAlong f C) =
      b • TensorProduct.map (includeRight f C) (includeRight f C) (comul (R := A) c) := by
  let := f.toAlgebra
  have key (z : C ⊗[A] C) : TensorProduct.AlgebraTensorModule.tensorTensorTensorComm A B A B B B C C
      ((1 ⊗ₜ[B] 1) ⊗ₜ[A] z) = TensorProduct.map (includeRight f C) (includeRight f C) z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [tmul_def]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  have hb : (tmul b c : TensorAlong f C) = b • tmul 1 c := by simp
  rw [hb, map_smul, ← key, tmul_def]
  exact congr(b • $(TensorProduct.comul_tmul (1 : B) c))

end TauCeti.TensorAlong
