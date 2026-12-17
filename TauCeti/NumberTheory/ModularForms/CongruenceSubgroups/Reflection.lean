/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic

/-!
# Reflection preserves principal congruence subgroups

Conjugation by `diag(1, -1)` preserves `Γ(n)` at every level, including zero.
Consequently precomposing a group representation by this reflection preserves exactly
which principal congruence subgroups lie in its kernel. This transports congruence levels
between conventions that invert both modular generators.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace CongruenceSubgroup

/-- Coordinate reflection preserves membership in the principal congruence subgroup.
This is prioritized before entrywise membership tests. -/
@[simp high] theorem conjJ_mem_Gamma_iff {n : ℕ} {g : SL(2, ℤ)} :
    conjJ g ∈ Gamma n ↔ g ∈ Gamma n := by
  simp [Gamma_mem]

/-- Every principal congruence subgroup is fixed by pullback along coordinate reflection. -/
@[simp] theorem comap_conjJMulAut_Gamma (n : ℕ) :
    (Gamma n).comap
      ((conjJMulAut : MulAut SL(2, ℤ)) : SL(2, ℤ) →* SL(2, ℤ)) = Gamma n := by
  ext g
  simp

end CongruenceSubgroup

namespace MonoidHom

/-- Inverting both modular generators by reflection preserves every congruence-kernel
containment, and hence preserves the exact congruence level whenever it exists. -/
theorem Gamma_le_ker_comp_conjJ_iff {G : Type*} [Monoid G] (ρ : SL(2, ℤ) →* G) (n : ℕ) :
    CongruenceSubgroup.Gamma n ≤
        (ρ.comp (conjJMulAut : MulAut SL(2, ℤ)).toMonoidHom).ker ↔
      CongruenceSubgroup.Gamma n ≤ ρ.ker := by
  constructor
  · intro h g hg
    have h' : (ρ.comp (conjJMulAut : MulAut SL(2, ℤ)).toMonoidHom) (conjJ g) = 1 :=
      h (CongruenceSubgroup.conjJ_mem_Gamma_iff.mpr hg)
    simpa only [mem_ker, comp_apply, MulEquiv.coe_toMonoidHom,
      conjJMulAut_apply, conjJ_conjJ] using h'
  · intro h g hg
    simpa only [mem_ker, comp_apply, MulEquiv.coe_toMonoidHom, conjJMulAut_apply] using
      h (CongruenceSubgroup.conjJ_mem_Gamma_iff.mpr hg)

end MonoidHom
