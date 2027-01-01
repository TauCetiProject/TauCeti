/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.CompactOpen
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ContinuousDet
import TauCeti.NumberTheory.NumberField.Global.Ideles.Determinant
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.CompactOpen

/-!
# Hecke characters on adelic general linear groups

Pulling a Hecke character back along the determinant gives a continuous character of
`GL ι 𝔸[K]` trivial on rational matrices. In positive rank every idele is a determinant,
so this construction preserves the order of the character.
-/

public noncomputable section

open NumberField Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing MatrixGroups

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Pullback of Hecke characters along the determinant followed by passage to idele classes. -/
def compDet : HeckeCharacter K →ₜ* (GL ι 𝔸[K] →ₜ* ℂˣ) :=
  ContinuousMonoidHom.compLeft ℂˣ
    ((QuotientTopGroup.mk (IdeleGroup.principalSubgroup (𝓞 K) K)).comp (continuousDet ι 𝔸[K]))

variable {ι}

/-- The determinant character evaluates the Hecke character on the class of the determinant. -/
@[simp]
theorem compDet_apply (χ : HeckeCharacter K) (g : GL ι 𝔸[K]) :
    compDet ι χ g = χ (QuotientGroup.mk (det g)) := by
  simp only [compDet, ContinuousMonoidHom.compLeft_apply, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, QuotientTopGroup.mk_apply, continuousDet_apply]

/-- The determinant pullback of a Hecke character is trivial on rational matrices. -/
@[simp↓]
theorem compDet_map (χ : HeckeCharacter K) (g : GL ι K) :
    compDet ι χ (Matrix.GeneralLinearGroup.map (algebraMap K 𝔸[K]) g) = 1 := by
  rw [compDet_apply, det_map_eq_unitEmbedding]
  exact (congrArg χ ((QuotientGroup.eq_one_iff _).mpr ⟨det g, rfl⟩)).trans (map_one χ)

variable (ι) [Nonempty ι]

/-- In positive rank, the determinant character determines the Hecke character. -/
theorem compDet_injective : Function.Injective (compDet (K := K) ι) := by
  intro χ ψ h
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨g, rfl⟩ := det_surjective (n := ι) x
  simpa only [compDet_apply] using DFunLike.congr_fun h g

/-- In positive rank, pulling back along the determinant preserves character order. -/
@[simp]
theorem orderOf_compDet (χ : HeckeCharacter K) : orderOf (compDet ι χ) = orderOf χ :=
  orderOf_injective (compDet ι).toMonoidHom (compDet_injective ι) χ

end TauCeti.GlobalNumberFields.HeckeCharacter
