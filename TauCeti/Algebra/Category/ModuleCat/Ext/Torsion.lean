/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.FreeModule.FullRank

/-!
# Torsion in positive Ext over a domain

For a finite module over a domain, a single nonzero scalar annihilates all positive
Ext groups out of the module, independently of the second argument. This makes the
correction term in the universal coefficient sequence disappear over the fraction field.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe w u v

namespace ModuleCat

variable {R : Type u} [CommRing R] [IsDomain R] [HasExt.{w} (ModuleCat.{v} R)]
  (X : ModuleCat.{v} R) [Module.Finite R X]

/-- A common nonzero annihilator for all positive Ext groups out of a finite module.
The scalar carries the module into a free submodule of full rank. -/
theorem exists_ne_zero_smul_ext_succ_eq_zero :
    ∃ a : R, a ≠ 0 ∧ ∀ (Y : ModuleCat.{v} R) (n : ℕ) (e : Ext.{w} X Y (n + 1)), a • e = 0 := by
  obtain ⟨F, f, a, hfree, -, ha, hf, -⟩ :=
    TauCeti.exists_finite_free_submodule_comp_eq_smul (R := R) (M := X)
  refine ⟨a, ha, fun Y i e ↦ TauCeti.ext_smul_eq_zero_of_projective R
    (ofHom f) (ofHom F.subtype) ?_ e⟩
  ext x
  exact LinearMap.congr_fun hf x

/-- Positive Ext out of a finite module over a domain is torsion. -/
theorem isTorsion_ext_succ (Y : ModuleCat.{v} R) (n : ℕ) :
    Module.IsTorsion R (Ext.{w} X Y (n + 1)) := by
  obtain ⟨a, ha, h⟩ := X.exists_ne_zero_smul_ext_succ_eq_zero.{w}
  exact fun {e} ↦ ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, h Y n e⟩

end ModuleCat
