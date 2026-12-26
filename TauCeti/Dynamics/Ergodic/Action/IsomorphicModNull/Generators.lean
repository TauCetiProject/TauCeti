/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.Action.Factor.Generators
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull

/-!
# Isomorphism mod 0 of `ℕ`- and `ℤ`-actions

For additive actions of `ℕ` or `ℤ` where the generator `1 +ᵥ ·` (and, for `ℤ`, also `-1 +ᵥ ·`) is
quasi-measure-preserving on at least one side, an isomorphism mod 0 of the actions is an
isomorphism mod 0 of the single systems given by the generator `1 +ᵥ ·`: a map through its
iterates, and an invertible map through its integer powers. For the almost-everywhere inverse maps
this is `TauCeti.isIsomorphismModNullVAdd_nat_iff` and `TauCeti.isIsomorphismModNullVAdd_int_iff`,
from the corresponding statements for factor maps (`TauCeti.isFactorMapVAdd_nat_iff`,
`TauCeti.isFactorMapVAdd_int_iff`). Isomorphism mod 0 of the actions is the conull-set notion
`TauCeti.IsIsomorphicModNull` of the generators
(`TauCeti.isIsomorphicModNullVAdd_nat_iff`, `TauCeti.isIsomorphicModNullVAdd_int_iff`).
-/

public section

open MeasureTheory Filter Function

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {f : X → Y} {g : Y → X}

private theorem isIsomorphicModNullVAdd_iff_of_fixed {M : Type*} [VAdd M X] [VAdd M Y] (m : M)
    (hm : QuasiMeasurePreserving (m +ᵥ · : X → X) μ μ ∨
      QuasiMeasurePreserving (m +ᵥ · : Y → Y) ν ν)
    (hconv : ∀ (f : X → Y) (g : Y → X), IsFactorMap f (m +ᵥ ·) (m +ᵥ ·) μ ν →
      IsFactorMap g (m +ᵥ ·) (m +ᵥ ·) ν μ → g ∘ f =ᵐ[μ] id → f ∘ g =ᵐ[ν] id →
        IsIsomorphismModNullVAdd M f g μ ν) :
    IsIsomorphicModNullVAdd M μ ν ↔
      IsIsomorphicModNull (m +ᵥ · : X → X) μ (m +ᵥ · : Y → Y) ν :=
  ⟨fun h ↦ h.toIsIsomorphicModNull m hm, fun h ↦
    (isIsomorphicModNull_iff_nonempty.1 h).elim fun e ↦
      (hconv e.toFun e.invFun e.isFactorMap e.isFactorMap_invFun
        e.invFun_comp_toFun_ae_eq e.toFun_comp_invFun_ae_eq).isIsomorphicModNullVAdd⟩

section Nat

variable [AddAction ℕ X] [AddAction ℕ Y]

/-- **Isomorphisms mod 0 of `ℕ`-actions.** For additive actions of `ℕ` where at least one
generator `1 +ᵥ ·` is quasi-measure-preserving, two maps are an isomorphism mod 0 of the actions
exactly when they are almost-everywhere inverse factor maps of the single systems `1 +ᵥ ·`. -/
theorem isIsomorphismModNullVAdd_nat_iff
    (h1 : QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : X → X) μ μ ∨
      QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphismModNullVAdd ℕ f g μ ν ↔
      IsFactorMap f ((1 : ℕ) +ᵥ ·) ((1 : ℕ) +ᵥ ·) μ ν ∧
        IsFactorMap g ((1 : ℕ) +ᵥ ·) ((1 : ℕ) +ᵥ ·) ν μ ∧ g ∘ f =ᵐ[μ] id ∧ f ∘ g =ᵐ[ν] id := by
  refine ⟨fun h ↦ ⟨h.isFactorMapVAdd.toIsFactorMap 1, h.isFactorMapVAdd_symm.toIsFactorMap 1,
      h.left_inv, h.right_inv⟩, fun ⟨hf, hg, hl, hr⟩ ↦ ?_⟩
  have hiff := hf.quasiMeasurePreserving_iff hg hl hr
  exact ⟨(isFactorMapVAdd_nat_iff (h1.elim id hiff.2)).2 hf,
    (isFactorMapVAdd_nat_iff (h1.elim hiff.1 id)).2 hg, hl, hr⟩

/-- **`ℕ`-actions are isomorphic mod 0 exactly when their generators are.** For additive actions
of `ℕ` where at least one generator `1 +ᵥ ·` is quasi-measure-preserving, the actions are
isomorphic mod 0 exactly when the single systems `1 +ᵥ ·` are isomorphic mod 0 through conull
invariant sets. -/
theorem isIsomorphicModNullVAdd_nat_iff
    (h1 : QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : X → X) μ μ ∨
      QuasiMeasurePreserving ((1 : ℕ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphicModNullVAdd ℕ μ ν ↔
      IsIsomorphicModNull ((1 : ℕ) +ᵥ · : X → X) μ ((1 : ℕ) +ᵥ · : Y → Y) ν :=
  isIsomorphicModNullVAdd_iff_of_fixed 1 h1 fun _ _ hf hg hl hr ↦
    (isIsomorphismModNullVAdd_nat_iff h1).2 ⟨hf, hg, hl, hr⟩

end Nat

section Int

variable [AddAction ℤ X] [AddAction ℤ Y]

/-- **Isomorphisms mod 0 of `ℤ`-actions.** For additive actions of `ℤ` where `1 +ᵥ ·` is
quasi-measure-preserving on at least one side and `-1 +ᵥ ·` is quasi-measure-preserving on at
least one side, two maps are an isomorphism mod 0 of the actions exactly when they are
almost-everywhere inverse factor maps of the single systems `1 +ᵥ ·`. -/
theorem isIsomorphismModNullVAdd_int_iff
    (h1 : QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : X → X) μ μ ∨
      QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : Y → Y) ν ν)
    (hneg1 : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : X → X) μ μ ∨
      QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphismModNullVAdd ℤ f g μ ν ↔
      IsFactorMap f ((1 : ℤ) +ᵥ ·) ((1 : ℤ) +ᵥ ·) μ ν ∧
        IsFactorMap g ((1 : ℤ) +ᵥ ·) ((1 : ℤ) +ᵥ ·) ν μ ∧ g ∘ f =ᵐ[μ] id ∧ f ∘ g =ᵐ[ν] id := by
  refine ⟨fun h ↦ ⟨h.isFactorMapVAdd.toIsFactorMap 1, h.isFactorMapVAdd_symm.toIsFactorMap 1,
      h.left_inv, h.right_inv⟩, fun ⟨hf, hg, hl, hr⟩ ↦ ?_⟩
  have hiff := hf.quasiMeasurePreserving_iff hg hl hr
  have hX' : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : X → X) μ μ :=
    hneg1.elim id fun hY' ↦ hY'.of_comp_ae_eq hg.measurePreserving.quasiMeasurePreserving
      hf.measurePreserving.quasiMeasurePreserving hl (hY'.comp_neg_vadd_ae_eq hg.comp_ae_eq)
  have hY' : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : Y → Y) ν ν :=
    hX'.of_comp_ae_eq hf.measurePreserving.quasiMeasurePreserving
      hg.measurePreserving.quasiMeasurePreserving hr (hX'.comp_neg_vadd_ae_eq hf.comp_ae_eq)
  exact ⟨(isFactorMapVAdd_int_iff (h1.elim id hiff.2) hX').2 hf,
    (isFactorMapVAdd_int_iff (h1.elim hiff.1 id) hY').2 hg, hl, hr⟩

/-- **Invertible systems are isomorphic mod 0 exactly when their `ℤ`-actions are.** For additive
actions of `ℤ` where `1 +ᵥ ·` is quasi-measure-preserving on at least one side and `-1 +ᵥ ·` is
quasi-measure-preserving on at least one side, the actions are isomorphic mod 0 exactly when the
single systems `1 +ᵥ ·` are isomorphic mod 0 through conull invariant sets. -/
theorem isIsomorphicModNullVAdd_int_iff
    (h1 : QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : X → X) μ μ ∨
      QuasiMeasurePreserving ((1 : ℤ) +ᵥ · : Y → Y) ν ν)
    (hneg1 : QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : X → X) μ μ ∨
      QuasiMeasurePreserving ((-1 : ℤ) +ᵥ · : Y → Y) ν ν) :
    IsIsomorphicModNullVAdd ℤ μ ν ↔
      IsIsomorphicModNull ((1 : ℤ) +ᵥ · : X → X) μ ((1 : ℤ) +ᵥ · : Y → Y) ν :=
  isIsomorphicModNullVAdd_iff_of_fixed 1 h1 fun _ _ hf hg hl hr ↦
    (isIsomorphismModNullVAdd_int_iff h1 hneg1).2 ⟨hf, hg, hl, hr⟩

end Int

end TauCeti
