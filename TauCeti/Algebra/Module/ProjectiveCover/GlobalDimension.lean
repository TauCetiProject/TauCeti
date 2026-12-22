/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Detection
public import TauCeti.Algebra.Module.ProjectiveCover.Ext
public import TauCeti.RingTheory.GlobalDimension.Semiprimary
import TauCeti.CategoryTheory.Preadditive.LeftPerfect
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Global dimension from labelled simple modules

Over a semiprimary ring, Auslander reduces the global dimension to the projective dimension
of the radical quotient. This quotient has finite length even if the regular module does not.
Applying the support bound to it reduces the computation to the labelled simple modules.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  [Small.{v} R] [IsSemiprimaryRing R]

/-- Over a semiprimary ring, the global dimension is the supremum of the projective
dimensions of the labelled simples. This includes infinite global dimension and the
empty labelling of the zero ring. -/
theorem globalDimension_eq_iSup_simple :
    globalDimension.{v} R = ⨆ i, projectiveDimension (D.L i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ Abelian.projectiveDimension_le_globalDimension (D.L i))
  rw [globalDimension_eq_projectiveDimension_quotient_jacobson]
  let J := Ring.jacobson R
  let e : R ⧸ J →ₛₗ[Ideal.Quotient.mk J] R ⧸ J := ⟨.id _, fun _ _ ↦ rfl⟩
  have : IsArtinian R (Shrink.{v} (R ⧸ J)) := by
    rw [(Shrink.linearEquiv R (R ⧸ J)).isArtinian_iff,
      e.isArtinian_iff_of_bijective Function.bijective_id]
    infer_instance
  have : IsNoetherian R (Shrink.{v} (R ⧸ J)) :=
    IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr ‹_›
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  apply D.hasProjectiveDimensionLT_of_supportedOn (s := Set.univ) (by simp)
  exact fun i _ ↦ projectiveDimension_lt_iff.mp ((le_iSup (fun j ↦
    projectiveDimension (D.L j)) i).trans_lt hn)

/-- A finite global dimension bound can be checked on the labelled simple modules. -/
theorem globalDimension_le_iff (d : ℕ) :
    globalDimension.{v} R ≤ (d : WithBot ℕ∞) ↔
      ∀ i, HasProjectiveDimensionLT (D.L i) (d + 1) := by
  rw [D.globalDimension_eq_iSup_simple, iSup_le_iff]
  exact forall_congr' fun i ↦ projectiveDimension_le_iff (D.L i) d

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
