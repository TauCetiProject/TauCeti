/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Images of basis vectors and intermediate fields

An algebra homomorphism takes all its values in an intermediate field as soon as it sends the
elements of a basis into that field.

## Main results

* `AlgHom.apply_mem_intermediateField_of_basis`: an algebra homomorphism lands
  in an intermediate field if the images of a basis do.
-/

public section

namespace AlgHom

/-- An `F`-algebra homomorphism `e : E →ₐ[F] L` takes all its values in an
intermediate field `K` of `L/F` if it sends every element of an `F`-basis of `E` into `K`.
Here `E` is an `F`-algebra with an underlying semiring. -/
theorem apply_mem_intermediateField_of_basis {F E L : Type*} [Field F] [Semiring E]
    [Algebra F E] [Field L] [Algebra F L] {ι : Type*} (e : E →ₐ[F] L)
    (b : Module.Basis ι F E) {K : IntermediateField F L} (hb : ∀ i, e (b i) ∈ K) (a : E) :
    e a ∈ K := by
  have h : K.toSubalgebra.toSubmodule.comap e.toLinearMap = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem b).mpr hb
  have ha : a ∈ K.toSubalgebra.toSubmodule.comap e.toLinearMap := by
    rw [h]
    exact Submodule.mem_top
  simpa only [Submodule.mem_comap, AlgHom.toLinearMap_apply, Subalgebra.mem_toSubmodule,
    IntermediateField.mem_toSubalgebra] using ha

end AlgHom
