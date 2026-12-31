/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Detection
public import TauCeti.Algebra.Module.ProjectiveCover.Ext
public import TauCeti.RingTheory.GlobalDimension
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Module.Projective.Jacobson
import TauCeti.Algebra.Module.Projective.Range
import TauCeti.CategoryTheory.Preadditive.LeftPerfect

/-!
# Global dimension and projective covers of simple modules

Over a hereditary ring with nilpotent Jacobson radical, every nonzero endomorphism
of a projective cover of a simple module acts nontrivially on its head.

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

namespace TauCeti

universe t u v w

variable {R : Type u} [Ring R]

/-- Over a hereditary ring with nilpotent Jacobson radical, a nonzero endomorphism
of a projective cover of a simple module cannot kill the simple head. -/
theorem IsProjectiveCover.comp_ne_zero_of_globalDimension_le_one
    {P S : ModuleCat.{v} R} [Simple S] {π : P ⟶ S} (hπ : IsProjectiveCover π.hom)
    (hd : globalDimension.{v} R ≤ 1) (hJ : IsNilpotent (Ring.jacobson R))
    {g : P ⟶ P} (hg : g ≠ 0) : g ≫ π ≠ 0 := by
  have := hπ.projective
  have := (projective_iff_hasProjectiveDimensionLE_zero _).mpr
    (g.hom.range.hasProjectiveDimensionLE_of_globalDimension_le (n := 0) (by simpa using hd))
  have := g.hom.rangeRestrict.moduleProjective_of_projective_of_surjective
    g.hom.surjective_rangeRestrict
  have hg' : g.hom ≠ 0 := fun h ↦ hg (ModuleCat.hom_ext h)
  have hinj := hπ.isIndecomposableModule.injective_of_projective_range hg'
  -- Killing the head would make this injection nilpotent.
  intro h
  have hker : LinearMap.range g.hom ≤ LinearMap.ker π.hom :=
    LinearMap.range_le_ker_iff.mpr (ModuleCat.hom_ext_iff.mp h)
  have hrad := hker.trans hπ.ker_le_jacobson
  rw [jacobson_eq_jacobson_smul_top_of_projective] at hrad
  obtain ⟨n, hn⟩ := Ideal.isNilpotent_of_mem_ker_endMapQ _ _ hJ
    ((Ideal.mem_ker_endMapQ_iff _ _).mpr hrad)
  apply hg'
  ext x
  apply hinj.iterate n
  simp only [← pow_apply_eq_iterate, hn, LinearMap.zero_apply]

namespace LabelledCovers

variable {I : Type w} (D : LabelledCovers.{u, v} R I) [IsSemiprimaryRing R]

section

variable [EnoughInjectives (ModuleCat.{v} R)]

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

end LabelledCovers

end TauCeti
