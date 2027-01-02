/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.FieldTheory.SolvablyClosed
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RealAddValuation

import TauCeti.Analysis.Normed.Field.Dense
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import TauCeti.Topology.Algebra.IntermediateField

/-!
# Intermediate fields of `PadicAlgCl p` and their norms

An extension `L` of `ℚ_[p]` embedded in the algebraic closure `PadicAlgCl p`, for instance an
intermediate field, carries two norms: the restriction of the spectral norm of `PadicAlgCl p`, and
the norm `algebraicExtensionNormedField ℚ_[p] L` that `L` has as an algebraic extension of
`ℚ_[p]`. Both extend the norm of `ℚ_[p]`, so uniqueness of such extensions makes them equal. In
particular the norm of `PadicAlgCl p` induces on `L` the order of its valuation, and on a finite
intermediate field, viewed as a nonarchimedean local field, norm bounds are valuation bounds.

The intermediate fields finite over `ℚ_[p]` are countably many, and all intermediate fields are
closed. Hence the image of a solvably closed field, being dense, generates `PadicAlgCl p`.

## Main results

* `TauCeti.PadicAlgCl.norm_algebraMap_eq`: the two norms on an embedded extension agree.
* `TauCeti.PadicAlgCl.norm_algebraMap_le_norm_algebraMap_iff`: the norm of `PadicAlgCl p` induces
  the order of the valuation on an embedded extension.
* `IntermediateField.norm_coe_padicAlgCl`: the two norms on an intermediate field agree.
* `IntermediateField.norm_coe_padicAlgCl_le_rpow_iff`: on a finite intermediate field with
  absolute ramification index `e`, `‖x‖ ≤ p ^ (-r / e)` exactly when `r ≤ v(x)`.
* `TauCeti.PadicAlgCl.countable_setOf_finiteDimensional`: `PadicAlgCl p` has countably many
  intermediate fields finite over `ℚ_[p]`.
* `TauCeti.PadicAlgCl.countable_setOf_finiteDimensional_of_isScalarTower`: the same over any
  extension of `ℚ_[p]` inside `PadicAlgCl p`.
* `IntermediateField.isClosed_padicAlgCl`: every intermediate field is closed.
* `RingHom.adjoin_range_padicAlgCl_eq_top`: the image of a solvably closed field generates
  `PadicAlgCl p` over `ℚ_[p]`.

## References

* J. Neukirch, *Kennzeichnung der endlich-algebraischen Zahlkörper durch die Galoisgruppe der
  maximal auflösbaren Erweiterungen*, J. reine angew. Math. 238 (1969), 135–147, Lemma 5.
-/

public section

namespace TauCeti.PadicAlgCl

section EmbeddedExtension

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ_[p] L]
  [Algebra L (PadicAlgCl p)] [IsScalarTower ℚ_[p] L (PadicAlgCl p)]

/-- The norm induced by an embedding of an extension `L` of `ℚ_[p]` into `PadicAlgCl p` agrees with
the spectral norm of `L` over `ℚ_[p]`. The embedding makes `L` algebraic over `ℚ_[p]`. -/
theorem norm_algebraMap_eq (x : L) :
    haveI := Algebra.IsAlgebraic.tower_bot ℚ_[p] L (PadicAlgCl p)
    letI := algebraicExtensionNormedField ℚ_[p] L
    ‖algebraMap L (PadicAlgCl p) x‖ = ‖x‖ := by
  have := Algebra.IsAlgebraic.tower_bot ℚ_[p] L (PadicAlgCl p)
  rw [norm_eq_algebraicExtensionNormedField_norm_padic (p := p),
    algebraicExtensionNormedField_norm_def, algebraicExtensionNormedField_norm_def]
  -- Both spectral norms are taken over `ℚ_[p]` with its normalized absolute value.
  let _ : NormedField ℚ_[p] := (normalizedNontriviallyNormedField ℚ_[p]).toNormedField
  exact (spectralNorm.eq_of_tower x).symm

/-- The norm of `PadicAlgCl p` induces on an embedded extension of `ℚ_[p]` the order of its
valuation. -/
theorem norm_algebraMap_le_norm_algebraMap_iff [ValuativeRel L] [ValuativeExtension ℚ_[p] L]
    (x y : L) :
    ‖algebraMap L (PadicAlgCl p) x‖ ≤ ‖algebraMap L (PadicAlgCl p) y‖ ↔
      ValuativeRel.valuation L x ≤ ValuativeRel.valuation L y := by
  have := Algebra.IsAlgebraic.tower_bot ℚ_[p] L (PadicAlgCl p)
  rw [norm_algebraMap_eq, norm_algebraMap_eq,
    ← vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p] x y,
    (ValuativeRel.valuation L).vle_iff_le]

end EmbeddedExtension

end TauCeti.PadicAlgCl

namespace IntermediateField

open TauCeti

/-- The norm induced by the embedding into the p-adic algebraic closure agrees with the
local-field spectral norm on an intermediate field. -/
theorem norm_coe_padicAlgCl {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : L) :
    letI := algebraicExtensionNormedField ℚ_[p] L
    ‖(x : PadicAlgCl p)‖ = ‖x‖ := by
  rw [← IntermediateField.algebraMap_apply, PadicAlgCl.norm_algebraMap_eq]

section Valuation

open ValuativeRel

variable {p : ℕ} [Fact p.Prime]

/-- **Norm bounds are valuation bounds.** On a finite intermediate field `F` of `PadicAlgCl p`,
viewed as a nonarchimedean local field with absolute ramification index `e`, the norm of
`PadicAlgCl p` satisfies `‖x‖ ≤ p ^ (-r / e)` exactly when `r ≤ v_F(x)`. -/
theorem norm_coe_padicAlgCl_le_rpow_iff (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeExtension ℚ_[p] F] (x : F) (r : ℝ) :
    ‖(x : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-r / TauCeti.absoluteRamificationIndex F p) ↔
      (r : WithTop ℝ) ≤ (valuation F).normalizedRealAddVal x := by
  rw [norm_coe_padicAlgCl, ← TauCeti.padicNormedField_norm_def F p x]
  exact TauCeti.padicNormedField_norm_le_rpow_iff p x r

end Valuation

end IntermediateField

namespace TauCeti.PadicAlgCl

/-- `PadicAlgCl p` has countably many intermediate fields finite over `ℚ_[p]`.

Ports `PadicAlgCl.countable_finiteDimensional` from TauCetiProject/TauCeti#43004 by chrisflav. -/
theorem countable_setOf_finiteDimensional (p : ℕ) [Fact p.Prime] :
    {E : IntermediateField ℚ_[p] (PadicAlgCl p) | FiniteDimensional ℚ_[p] E}.Countable :=
  (IntermediateField.countable_setOf_finiteDimensional_and_isSeparable_of_denseRange
    (Ω := PadicAlgCl p) (Padic.denseRange_ratCast p)).mono fun E h ↦ by
    rw [Set.mem_ofPred_eq] at h ⊢
    exact ⟨h, inferInstance⟩

/-- Let `K` be an extension of `ℚ_[p]` inside `PadicAlgCl p`, not necessarily finite. There are
countably many intermediate fields of `PadicAlgCl p / K` that are finite over `K`. -/
theorem countable_setOf_finiteDimensional_of_isScalarTower (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] :
    {E : IntermediateField K (PadicAlgCl p) | FiniteDimensional K E}.Countable :=
  IntermediateField.countable_setOf_finiteDimensional_of_isScalarTower K
    (countable_setOf_finiteDimensional p)

end TauCeti.PadicAlgCl

/-- Every intermediate field of `PadicAlgCl p` over an extension of `ℚ_[p]` is closed, since
the automorphisms of `PadicAlgCl p` over `ℚ_[p]` are continuous. -/
theorem IntermediateField.isClosed_padicAlgCl {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    (E : IntermediateField K (PadicAlgCl p)) :
    IsClosed (E : Set (PadicAlgCl p)) := by
  rw [← IntermediateField.coe_restrictScalars ℚ_[p] (E := E)]
  exact isClosed_of_forall_continuous AlgEquiv.continuous_padicAlgCl _

/-- **The image of a solvably closed field generates `PadicAlgCl p` over `ℚ_[p]`**: for an embedding
`e : Ω →+* PadicAlgCl p` of a solvably closed field `Ω`, the compositum of `e(Ω)` and `ℚ_[p]` is
the whole algebraic closure. -/
theorem RingHom.adjoin_range_padicAlgCl_eq_top {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [TauCeti.IsSolvablyClosed Ω] (e : Ω →+* PadicAlgCl p) :
    IntermediateField.adjoin ℚ_[p] (Set.range e) = ⊤ :=
  top_unique fun x _ ↦ closure_minimal (IntermediateField.subset_adjoin ℚ_[p] (Set.range e))
    (IntermediateField.isClosed_padicAlgCl _) (e.denseRange_padicAlgCl x)
