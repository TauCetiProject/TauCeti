/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Detection
public import TauCeti.Algebra.Module.ProjectiveCover.Ext
public import TauCeti.RingTheory.GlobalDimension
import TauCeti.CategoryTheory.Preadditive.LeftPerfect
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Global dimension from labelled simple modules

A projective dimension bound on the simples passes to all modules by detection
on radical layers. The converse follows by taking the simple modules themselves.

`globalDimension_eq_iSup_simple` is the labelled-simple form of Auslander's theorem
`TauCeti.globalDimension_eq_projectiveDimension_quotient_jacobson`.

## References

* M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Corollary 11 (b), p. 73.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  [IsSemiprimaryRing R]

section

variable [EnoughInjectives (ModuleCat.{v} R)]

/-- A common projective dimension bound for the simples in a support bounds
the projective dimension of any module supported there. -/
theorem projectiveDimension_le_of_supportedOn {M : ModuleCat.{v} R} {s : Set I}
    (hM : D.supportedOn s M) {c : WithBot ℕ∞} (h : ∀ i ∈ s, projectiveDimension (D.L i) ≤ c) :
    projectiveDimension M ≤ c := by
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  apply D.hasProjectiveDimensionLT_of_supportedOn hM
  exact fun i hi ↦ projectiveDimension_lt_iff.mp ((h i hi).trans_lt hn)

/-- Over a semiprimary ring, the global dimension is the supremum of the projective
dimensions of the labelled simples. This includes infinite global dimension and the
empty labelling of the zero ring. -/
theorem globalDimension_eq_iSup_simple :
    globalDimension.{v} R = ⨆ i, projectiveDimension (D.L i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ Abelian.projectiveDimension_le_globalDimension (D.L i))
  refine (Abelian.globalDimension_le_iff (ModuleCat.{v} R) _).mpr fun M ↦ ?_
  apply D.projectiveDimension_le_of_supportedOn (s := Set.univ) (by simp)
  exact fun i _ ↦ le_iSup (fun j ↦ projectiveDimension (D.L j)) i

/-- A finite global dimension bound can be checked on the labelled simple modules. -/
theorem globalDimension_le_iff (d : ℕ) :
    globalDimension.{v} R ≤ (d : WithBot ℕ∞) ↔
      ∀ i, HasProjectiveDimensionLT (D.L i) (d + 1) := by
  rw [D.globalDimension_eq_iSup_simple, iSup_le_iff]
  exact forall_congr' fun i ↦ projectiveDimension_le_iff (D.L i) d

end

variable [Small.{v} R]

/-- A single degree of Ext between the labelled simples detects whether
the global dimension reaches that degree. This includes degree zero. -/
theorem le_globalDimension_iff_exists_ext_ne_zero [HasExt.{t} (ModuleCat.{v} R)] (n : ℕ) :
    (n : WithBot ℕ∞) ≤ globalDimension.{v} R ↔
      ∃ i j, ∃ x : Ext.{t} (D.L i) (D.L j) n, x ≠ 0 := by
  rw [← not_iff_not, not_le]
  push Not
  simp_rw [← D.hasProjectiveDimensionLT_iff_forall_ext_simple_eq_zero, ← projectiveDimension_lt_iff]
  rw [D.globalDimension_eq_iSup_simple]
  cases n with
  | zero => simp only [Nat.cast_zero, WithBot.lt_zero_iff_eq_bot, iSup_eq_bot]
  | succ n => simp only [Nat.cast_succ, ENat.WithBot.lt_add_one_iff, iSup_le_iff]

end TauCeti.LabelledCovers
