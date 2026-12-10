/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.Weights.Basic
public import TauCeti.Algebra.Lie.BaseChange.Hom
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Algebra.Lie.Weights.Rank
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Cartan subalgebras under extension of scalars

For a Lie subalgebra `H` of a Lie algebra `L` over `R` and an `R`-algebra `A`, the extension of
scalars `H.baseChange A` is the Lie subalgebra of `A ⊗[R] L` over `A` spanned by the tensors
`1 ⊗ h`, `h ∈ H`: the image of `A ⊗[R] H`. Its underlying submodule is Mathlib's
`Submodule.baseChange`.

When `A` is free over `R`, a Cartan subalgebra stays a Cartan subalgebra after extending scalars
(`LieSubalgebra.isCartanSubalgebra_baseChange`). It stays nilpotent because `A ⊗[R] H` is. For
self-normalization, use Mathlib's criterion that a nilpotent `H` is a Cartan subalgebra exactly when
it is its own zero root space (`LieAlgebra.zeroRootSubalgebra_eq_iff_is_cartan`). Expand an element
`z` of the zero root space of `H.baseChange A` in a basis of `A` over `R`. Since `ad (1 ⊗ h)` is the
extension of scalars of `ad h`, each coordinate of `z` is killed by a power of every `ad h`, so lies
in the zero root space `H` of `H`, and `z` lies in `H.baseChange A`.

Over fields the dimension is unchanged. With the theorem that the rank of a Lie algebra with
nondegenerate Killing form over an algebraically closed field of characteristic zero is the
dimension of each of its Cartan subalgebras (`LieSubalgebra.rank_eq_finrank_cartan`), this shows
that every Cartan subalgebra `H` of a Lie algebra `L` with nondegenerate Killing form over a field
`K` of characteristic zero has dimension the rank of `A ⊗[K] L`, for an algebraically closed
extension `A` of `K`. In particular all Cartan subalgebras of `L` have the same dimension, even
when they are not split, such as the Cartan subalgebras of a real semisimple Lie algebra.

## Main definitions

* `LieSubalgebra.baseChange`: the extension of scalars of a Lie subalgebra.

## Main results

* `LieSubalgebra.toSubmodule_baseChange`: its underlying submodule is `Submodule.baseChange`.
* `LieSubalgebra.finrank_baseChange`: over fields, extension of scalars preserves dimension.
* `LieSubalgebra.isCartanSubalgebra_baseChange`: a Cartan subalgebra stays a Cartan subalgebra
  after a free extension of scalars.
* `LieSubalgebra.rank_baseChange_eq_finrank`: in characteristic zero, for nondegenerate Killing
  form, the rank of `A ⊗[K] L` over an algebraically closed extension `A` of `K` (more generally,
  one over which `H.baseChange A` is split) is the dimension of every Cartan subalgebra `H` of `L`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Chapter VII, §2, no. 1 (Cartan
  subalgebras and extension of scalars).
-/

public section

open TensorProduct LieAlgebra LieModule Module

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

/-- The extension of scalars of a nilpotent Lie subalgebra is nilpotent. -/
instance [LieRing.IsNilpotent H] : LieRing.IsNilpotent (H.baseChange A) :=
  (H.incl.baseChange A).isNilpotent_range

/-- **A Cartan subalgebra stays a Cartan subalgebra after a free extension of scalars.** If `A` is
free over `R` and `H` is a Cartan subalgebra of a Noetherian `L`, then `H.baseChange A` is a Cartan
subalgebra of `A ⊗[R] L`. -/
instance isCartanSubalgebra_baseChange [Module.Free R A] [IsNoetherian R L]
    [IsNoetherian A (A ⊗[R] L)] [H.IsCartanSubalgebra] : (H.baseChange A).IsCartanSubalgebra := by
  classical
  rw [← zeroRootSubalgebra_eq_iff_is_cartan]
  refine le_antisymm (fun z hz ↦ ?_) (le_zeroRootSubalgebra A (A ⊗[R] L) _)
  rw [mem_zeroRootSubalgebra] at hz
  -- Test membership in `H.baseChange A` coordinatewise in a basis of `A` over `R`.
  rw [mem_baseChange_iff, Submodule.baseChange, LinearMap.mem_range]
  simp only [LinearMap.baseChange_eq_lTensor]
  refine ((Module.Free.chooseBasis R A).mem_range_lTensor_subtype_iff H.toSubmodule z).mpr
    fun i ↦ ?_
  -- Each coordinate is killed by a power of every `ad h`, `h ∈ H`, so lies in the zero root
  -- space of `H`, which is `H`.
  rw [← zeroRootSubalgebra_eq_of_is_cartan R L H, mem_toSubmodule, mem_zeroRootSubalgebra]
  intro h
  obtain ⟨k, hk⟩ := hz ⟨1 ⊗ₜ[R] (h : L), tmul_mem_baseChange 1 h.property⟩
  refine ⟨k, ?_⟩
  rw [toEnd_mk, toEnd_baseChange, ← LinearMap.baseChange_pow, LinearMap.baseChange_eq_lTensor,
    (Module.Free.chooseBasis R A).lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft] at hk
  exact hk i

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

/-- **Every Cartan subalgebra has dimension the rank of a split extension of scalars.** Let `L`
be a finite-dimensional Lie algebra with nondegenerate Killing form over a field `K` of
characteristic zero, `H` a Cartan subalgebra of `L`, and `A` a field extension of `K` over which
`H.baseChange A` acts triangularizably on `A ⊗[K] L`, for instance an algebraically closed one.
Then `H` has dimension the rank of `A ⊗[K] L`. -/
theorem rank_baseChange_eq_finrank [CharZero K] [FiniteDimensional K L] [IsKilling K L]
    [H.IsCartanSubalgebra] [IsTriangularizable A (H.baseChange A) (A ⊗[K] L)] :
    LieAlgebra.rank A (A ⊗[K] L) = finrank K H := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).mpr inferInstance
  rw [(H.baseChange A).rank_eq_finrank_cartan, finrank_baseChange]

end Field

end LieSubalgebra
