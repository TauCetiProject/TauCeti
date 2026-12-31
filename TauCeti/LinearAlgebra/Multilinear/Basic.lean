/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multilinear maps over the integers

`MultilinearMap.map_zsmul_univ` is `MultilinearMap.map_smul_univ` for a multilinear map over `ℤ`,
stated with the multiples `n • x` of abelian groups. The module structures over `ℤ` for which the
map is multilinear are arbitrary: they agree with multiples, but need not do so by definition.
-/

public section

/-- A multilinear map over `ℤ` takes integer multiples of its arguments to the product of the
multiples: `f (a₁ • m₁, …, aₙ • mₙ) = (∏ᵢ aᵢ) • f (m₁, …, mₙ)`. Here `•` is the integer multiple in
an abelian group, whatever the `ℤ`-module structures for which `f` is multilinear. -/
theorem MultilinearMap.map_zsmul_univ {ι : Type*} [Fintype ι] {M : ι → Type*} {N : Type*}
    [∀ i, AddCommGroup (M i)] [AddCommGroup N] [∀ i, Module ℤ (M i)] [Module ℤ N]
    (f : MultilinearMap (RingHom.id ℤ) M N) (a : ι → ℤ) (m : ∀ i, M i) :
    f (fun i ↦ a i • m i) = (∏ i, a i) • f m :=
  (congrArg f (funext fun i ↦ (int_smul_eq_zsmul _ (a i) (m i)).symm)).trans
    ((f.map_smul_univ a m).trans (int_smul_eq_zsmul _ _ _))
