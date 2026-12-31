/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Nilpotent
public import TauCeti.Algebra.Lie.BaseChange.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Lie.Submodule.Finrank

/-!
# Extension of scalars of a Lie subalgebra

For a Lie subalgebra `H` of a Lie algebra `L` over `R` and an `R`-algebra `A`, the extension of
scalars `H.baseChange A` is the Lie subalgebra of `A ⊗[R] L` over `A` spanned by the tensors
`1 ⊗ h`, `h ∈ H`: the image of `A ⊗[R] H` under the extended inclusion `LieHom.baseChange`. Its
underlying submodule is Mathlib's `Submodule.baseChange`. It is nilpotent when `H` is, and over
fields it has the same dimension as `H`.

## Main definitions

* `LieSubalgebra.baseChange`: the extension of scalars of a Lie subalgebra.
* `LieSubalgebra.includeRightBaseChange`: the inclusion `h ↦ 1 ⊗ h` of `H` in `H.baseChange A`.

## Main results

* `LieSubalgebra.toSubmodule_baseChange`: its underlying submodule is `Submodule.baseChange`.
* `LieSubalgebra.finrank_baseChange`: over fields, extension of scalars preserves dimension.
-/

public section

open TensorProduct Module

namespace LieSubalgebra

section CommRing

variable {R L : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [LieRing L]
  [LieAlgebra R L] (H : LieSubalgebra R L)

/-- The extension of scalars `A ⊗ H` of a Lie subalgebra `H` of `L`, as a Lie subalgebra of
`A ⊗[R] L` over `A`: the image of `A ⊗[R] H`, the `A`-span of the tensors `1 ⊗ h` for `h ∈ H`. -/
def baseChange : LieSubalgebra A (A ⊗[R] L) :=
  (H.incl.baseChange A).range

/-- The underlying submodule of `H.baseChange A` is the extension of scalars
`Submodule.baseChange` of the underlying submodule of `H`. -/
@[simp]
theorem toSubmodule_baseChange : (H.baseChange A).toSubmodule = H.toSubmodule.baseChange A := by
  rw [baseChange, LieHom.range_toSubmodule, LieHom.coe_baseChange]
  -- `Submodule.baseChange` is the range of the extended inclusion, and the linear map underlying
  -- `H.incl` is by definition the inclusion `H.toSubmodule.subtype`.
  rfl

variable {A H} in
/-- Membership in `H.baseChange A` is membership in the extension of scalars of the underlying
submodule of `H`. -/
theorem mem_baseChange_iff {z : A ⊗[R] L} :
    z ∈ H.baseChange A ↔ z ∈ H.toSubmodule.baseChange A := by
  rw [← mem_toSubmodule, toSubmodule_baseChange]

variable {A H} in
/-- The tensor `a ⊗ x` lies in `H.baseChange A` for every `x ∈ H`. -/
theorem tmul_mem_baseChange (a : A) {x : L} (hx : x ∈ H) : a ⊗ₜ[R] x ∈ H.baseChange A :=
  mem_baseChange_iff.mpr (Submodule.tmul_mem_baseChange_of_mem a hx)

/-- **The inclusion of a Lie subalgebra in its extension of scalars**, `h ↦ 1 ⊗ h`, as an
`R`-linear map from `H` to `H.baseChange A`. A weight of `H.baseChange A` restricts along it to a
function on `H`. -/
def includeRightBaseChange : H →ₗ[R] H.baseChange A where
  toFun h := ⟨1 ⊗ₜ[R] (h : L), tmul_mem_baseChange 1 h.property⟩
  map_add' h h' := by ext; simp [tmul_add]
  map_smul' c h := by ext; simp

@[simp]
theorem coe_includeRightBaseChange_apply (h : H) :
    (H.includeRightBaseChange A h : A ⊗[R] L) = 1 ⊗ₜ[R] (h : L) :=
  (rfl)

/-- The extension of scalars of a nilpotent Lie subalgebra is nilpotent. -/
instance [LieRing.IsNilpotent H] : LieRing.IsNilpotent (H.baseChange A) :=
  (H.incl.baseChange A).isNilpotent_range

end CommRing

section Field

variable {K L : Type*} (A : Type*) [Field K] [Field A] [Algebra K A] [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L)

/-- **Extension of scalars preserves dimension**: over fields, `H.baseChange A` has the same
dimension over `A` as `H` over `K`. -/
@[simp]
theorem finrank_baseChange : finrank A (H.baseChange A) = finrank K H := by
  rw [← finrank_toSubmodule, toSubmodule_baseChange,
    ← (Submodule.toBaseChange.toLinearEquiv A H.toSubmodule).finrank_eq, Module.finrank_baseChange,
    finrank_toSubmodule]

end Field

end LieSubalgebra
