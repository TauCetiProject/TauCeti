/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Solution maps of a compact form pair on closed subspaces

Let `P` be a real compact form pair: an inclusion `j : V → H` and a bounded symmetric form `a` on
`V`. For a subspace `L` of `V`, a continuous linear map `S : H → V` is a **solution map of `P` on
`L`** (`TauCeti.CompactFormPair.IsSolutionMap`) when `S f ∈ L` and `a(S f, v) = ⟪f, j v⟫` for
every `v ∈ L`: it solves the variational problem with right-hand side `f`, posed on `L`. With
`L = V` this is the continuous solution map, with `L` a finite element space `V_h` the discrete
(Galerkin) one, and `j ∘ S` is the solution operator `T`, respectively `T_h`, on `H`.

When `a` is coercive on a closed subspace `L` of the Hilbert space `V`, the solution map on `L`
exists and is unique (`TauCeti.CompactFormPair.existsUnique_isSolutionMap`). If solution maps
`S₀` on `V` and `S` on `L` are given, they satisfy **Galerkin orthogonality**
`a(S₀ f - S f, v) = 0` for `v ∈ L`
(`TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`): the error `S₀ f - S f` is
`a`-orthogonal to `L`.

Over `ℝ` the conjugation `starRingEnd ℝ` is definitionally `RingHom.id ℝ`, so the form
`P.form : V →L⋆[ℝ] V →L[ℝ] ℝ` is also a real bilinear form `V →L[ℝ] V →L[ℝ] ℝ`; this is how it is
passed to `IsCoercive` and `IsCoercive.formSolutionMap` below.

## Main definitions

* `TauCeti.CompactFormPair.IsSolutionMap P L S`: `S` is the solution map of `P` on `L`, with
  constructor `TauCeti.CompactFormPair.IsSolutionMap.intro` and elimination lemmas
  `TauCeti.CompactFormPair.IsSolutionMap.apply_mem` and
  `TauCeti.CompactFormPair.IsSolutionMap.form_apply`.

## Main results

* `TauCeti.CompactFormPair.existsUnique_isSolutionMap`: on a closed subspace of a Hilbert space
  `V` on which the energy is coercive, the solution map exists and is unique.
* `TauCeti.CompactFormPair.IsSolutionMap.unique`: coercivity on `L` gives uniqueness of solution
  maps without completeness or closedness assumptions.
* `TauCeti.CompactFormPair.isSolutionMap_top_formSolutionMap`: for complete `V` and coercive
  `P.form`, the Lax–Milgram map `IsCoercive.formSolutionMap` along `P.inclusion` satisfies
  `P.IsSolutionMap ⊤`.
* `TauCeti.CompactFormPair.isSolutionMap_bot_iff`: on `L = ⊥` the solution map is `0`.
* `TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`: Galerkin orthogonality.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, (7.1)–(7.4), pp. 46–47, and p. 50.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- `S` is the **solution map** of the pair `P` on the subspace `L`: `S f ∈ L` and
`a(S f, v) = ⟪f, j v⟫` for every `v ∈ L`. With `L = ⊤` this is the continuous solution map; with
`L = V_h` the discrete one, and `j ∘ S` is the solution operator `T` or `T_h` on `H`. -/
def IsSolutionMap (P : CompactFormPair ℝ V H) (L : Submodule ℝ V) (S : H →L[ℝ] V) : Prop :=
  ∀ f, S f ∈ L ∧ ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ

/-- Unfolding `TauCeti.CompactFormPair.IsSolutionMap`. -/
theorem isSolutionMap_def (P : CompactFormPair ℝ V H) (L : Submodule ℝ V) (S : H →L[ℝ] V) :
    P.IsSolutionMap L S ↔ ∀ f, S f ∈ L ∧ ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ :=
  Iff.rfl

/-- A map with values in `L` satisfying the variational equation on `L` is a solution map. -/
theorem IsSolutionMap.intro {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (hmem : ∀ f, S f ∈ L)
    (hform : ∀ f, ∀ v ∈ L, P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ) :
    P.IsSolutionMap L S :=
  fun f ↦ ⟨hmem f, hform f⟩

/-- A solution map on `L` takes values in `L`. -/
theorem IsSolutionMap.apply_mem {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f : H) : S f ∈ L :=
  (h f).1

grind_pattern IsSolutionMap.apply_mem => P.IsSolutionMap L S, S f

/-- A solution map on `L` solves the variational equation `a(S f, v) = ⟪f, j v⟫` for `v ∈ L`. -/
theorem IsSolutionMap.form_apply {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S : H →L[ℝ] V} (h : P.IsSolutionMap L S) (f : H) {v : V} (hv : v ∈ L) :
    P.form (S f) v = ⟪f, P.inclusion v⟫_ℝ :=
  (h f).2 v hv

grind_pattern IsSolutionMap.form_apply => P.IsSolutionMap L S, P.form (S f) v

/-- Coercivity on `L` makes two solution maps on `L` equal, without requiring completeness of
`V` or closedness of `L`. -/
theorem IsSolutionMap.unique {P : CompactFormPair ℝ V H} {L : Submodule ℝ V}
    {S₁ S₂ : H →L[ℝ] V} (h₁ : P.IsSolutionMap L S₁) (h₂ : P.IsSolutionMap L S₂)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u) : S₁ = S₂ := by
  ext f
  apply ContinuousLinearMap.eq_of_forall_apply_eq_of_coercive (a := P.form)
    (ℓ := (innerSL ℝ f).comp P.inclusion) hα
    (by simpa only [energy_def] using hcoer)
  · intro v hv
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h₂.form_apply f hv
  · intro v hv
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h₁.form_apply f hv
  · exact L.sub_mem (h₁.apply_mem f) (h₂.apply_mem f)

/-- On the zero subspace, the only solution map is `0`. -/
@[simp]
theorem isSolutionMap_bot_iff (P : CompactFormPair ℝ V H) (S : H →L[ℝ] V) :
    P.IsSolutionMap ⊥ S ↔ S = 0 := by
  simp [isSolutionMap_def, ContinuousLinearMap.ext_iff]

/-- **Galerkin orthogonality**: if `S₀` is the solution map on `V` and `S` the solution map on
`L`, then `a(S₀ f - S f, v) = 0` for every `v ∈ L`: the error `S₀ f - S f` is `a`-orthogonal to
`L`. -/
theorem form_solutionMap_sub_eq_zero (P : CompactFormPair ℝ V H) {L : Submodule ℝ V}
    {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) {v : V}
    (hv : v ∈ L) : P.form (S₀ f - S f) v = 0 := by
  simp [map_sub, sub_apply, h₀.form_apply f Submodule.mem_top, h.form_apply f hv]

variable [CompleteSpace V]

/-- For complete `V` and coercive `P.form`, the Lax–Milgram map `IsCoercive.formSolutionMap` along
`P.inclusion` is a solution map on `L = ⊤`. Over `ℝ`, `P.form` is a real bilinear form
(`starRingEnd ℝ` is definitionally `RingHom.id ℝ`), so it is a valid argument of `IsCoercive`. -/
@[simp]
theorem isSolutionMap_top_formSolutionMap (P : CompactFormPair ℝ V H) (hB : IsCoercive P.form) :
    P.IsSolutionMap ⊤ (hB.formSolutionMap P.inclusion) := fun f ↦
  ⟨Submodule.mem_top, fun v _ ↦ hB.apply_formSolutionMap P.inclusion f v⟩

/-- **Solution maps exist and are unique** (Boffi, (7.1)–(7.4)). If the energy of the pair is
coercive on a closed subspace `L` of a Hilbert space `V`, `α ‖u‖² ≤ a(u, u)` for `u ∈ L` with
`α > 0`, then there is exactly one continuous linear `S : H → V` with `S f ∈ L` and
`a(S f, v) = ⟪f, j v⟫` for all `v ∈ L`. -/
theorem existsUnique_isSolutionMap (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    {L : Submodule ℝ V} (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u)
    (hL : IsClosed (L : Set V)) : ∃! S : H →L[ℝ] V, P.IsSolutionMap L S := by
  have : CompleteSpace L := hL.completeSpace_coe
  -- Over `ℝ`, `starRingEnd ℝ` is definitionally `RingHom.id ℝ`, so the conjugate-linear
  -- `P.form` is a real bilinear form.
  let B : V →L[ℝ] V →L[ℝ] ℝ := P.form
  have hB : IsCoercive (B.bilinearComp L.subtypeL L.subtypeL) := ⟨α, hα, fun u ↦ by
    simpa [B, pow_two, mul_assoc, energy_def] using hcoer u u.property⟩
  let J := P.inclusion.comp L.subtypeL
  have hsol : P.IsSolutionMap L (L.subtypeL.comp (hB.formSolutionMap J)) := by
    apply IsSolutionMap.intro
    · intro f
      simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using
        (hB.formSolutionMap J f).property
    · intro f v hv
      simpa [B, J] using hB.apply_formSolutionMap J f ⟨v, hv⟩
  exact ⟨_, hsol, fun S hS ↦ hS.unique hsol hα hcoer⟩

end CompactFormPair

end TauCeti
