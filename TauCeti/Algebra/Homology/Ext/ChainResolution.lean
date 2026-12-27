/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Vanishing of `Ext` from a left resolution

Let `K` be a chain complex in an abelian category which is exact in positive degrees, so that
`⋯ ⟶ K₁ ⟶ K₀` is a left resolution of the cokernel `K.opcycles 0` of `K₁ ⟶ K₀`, and let `F` be an
object such that the complex `Hom(K, F)` is exact in positive degrees. If `Extʲ⁺¹(Kᵢ, F) = 0` for
all `i + j = m`, then `Extᵐ⁺¹(K.opcycles 0, F) = 0`
(`ChainComplex.subsingleton_ext_opcycles_of_exactAt`).

Only finitely many groups `Ext(Kᵢ, F)` enter in each degree, and `Extᵐ⁺¹(Kᵢ, F)` enters only for
`i = 0`. This is what allows an induction on the degree when the objects `Kᵢ` for `i > 0` are of
the same kind as the resolved object, as for the Čech nerve of a covering.

## References

* The Stacks Project, Cohomology on Sites, Lemma 21.10.9 (tag 03F9), for the application to
  Čech complexes.
-/

public section

open CategoryTheory Limits Abelian

universe w v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (K : ChainComplex C ℕ) {F : C}

/-- **Vanishing of `Ext` from a left resolution.** Let `K` be a chain complex which is exact in
positive degrees and such that every morphism `Kₙ₊₁ ⟶ F` vanishing on `Kₙ₊₂` extends to `Kₙ`. If
`Extʲ⁺¹(Kₙ₊ᵢ, F) = 0` for all `i + j = m`, then `Extᵐ⁺¹` from the cokernel `K.opcycles n` of
`Kₙ₊₁ ⟶ Kₙ` to `F` vanishes. -/
theorem subsingleton_ext_opcycles_of_exactAt (hK : ∀ n, K.ExactAt (n + 1))
    (hF : ∀ n (f : K.X (n + 1) ⟶ F), K.d (n + 2) (n + 1) ≫ f = 0 → ∃ g, K.d (n + 1) n ≫ g = f)
    {m : ℕ} (n : ℕ) (hm : ∀ i j, i + j = m → Subsingleton (Ext.{w} (K.X (n + i)) F (j + 1))) :
    Subsingleton (Ext.{w} (K.opcycles n) F (m + 1)) := by
  induction m generalizing n with
  | zero =>
    have hS := K.shortExact_mk_fromOpcycles_pOpcycles (n + 1) n rfl (hK n)
    have : Subsingleton (Ext.{w} (K.X n) F 1) := hm 0 0 rfl
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS F x (Subsingleton.elim _ _) (add_zero 1)
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    -- The morphism `φ` extends to `K.X n`, since its composite with the projection is a cocycle.
    obtain ⟨g, hg⟩ := hF n (K.pOpcycles (n + 1) ≫ φ) (by simp)
    obtain rfl : K.fromOpcycles (n + 1) n ≫ g = φ := by
      rw [← cancel_epi (K.pOpcycles (n + 1)), ← hg, K.p_fromOpcycles_assoc]
    rw [← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc _
  | succ m ih =>
    have hS := K.shortExact_mk_fromOpcycles_pOpcycles (n + 1) n rfl (hK n)
    have : Subsingleton (Ext.{w} (K.X n) F (m + 1 + 1)) := hm 0 (m + 1) (zero_add _)
    have := ih (n + 1) fun i j hij ↦ by
      rw [add_assoc, add_comm 1 i]
      exact hm (i + 1) j (by lia)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS F x (Subsingleton.elim _ _)
      (add_comm 1 (m + 1))
    rw [Subsingleton.elim y 0, Ext.comp_zero]

end ChainComplex
