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
exists and is unique (`TauCeti.CompactFormPair.existsUnique_isSolutionMap`): it is the
Lax–Milgram solution map `IsCoercive.formSolutionMap` of the form restricted to `L` along the
inclusion `j` restricted to `L`, followed by the inclusion of `L` into `V`. The solution maps on
`V` and on `L` satisfy **Galerkin orthogonality** `a(S₀ f - S f, v) = 0` for `v ∈ L`
(`TauCeti.CompactFormPair.form_solutionMap_sub_eq_zero`): `S f` is the energy projection of
`S₀ f` onto `L`.

## Main definitions

* `TauCeti.CompactFormPair.IsSolutionMap P L S`: `S` is the solution map of `P` on `L`.

## Main results

* `TauCeti.CompactFormPair.existsUnique_isSolutionMap`: on a closed subspace on which the energy
  is coercive, the solution map exists and is unique.
* `TauCeti.CompactFormPair.isSolutionMap_top_formSolutionMap`: on `L = ⊤` the solution map is
  `IsCoercive.formSolutionMap`.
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

/-- On the zero subspace, the only solution map is `0`. -/
@[simp]
theorem isSolutionMap_bot_iff (P : CompactFormPair ℝ V H) (S : H →L[ℝ] V) :
    P.IsSolutionMap ⊥ S ↔ S = 0 := by
  simp [isSolutionMap_def, ContinuousLinearMap.ext_iff]

/-- **Galerkin orthogonality**: if `S₀` is the solution map on `V` and `S` the solution map on
`L`, then `a(S₀ f - S f, v) = 0` for every `v ∈ L`; so `S f` is the energy projection of `S₀ f`
onto `L`. -/
theorem form_solutionMap_sub_eq_zero (P : CompactFormPair ℝ V H) {L : Submodule ℝ V}
    {S₀ S : H →L[ℝ] V} (h₀ : P.IsSolutionMap ⊤ S₀) (h : P.IsSolutionMap L S) (f : H) {v : V}
    (hv : v ∈ L) : P.form (S₀ f - S f) v = 0 := by
  rw [map_sub, sub_apply, (h₀ f).2 v Submodule.mem_top, (h f).2 v hv,
    sub_self]

variable [CompleteSpace V]

/-- On `L = ⊤`, the Lax–Milgram solution map `IsCoercive.formSolutionMap` of a coercive form is a
solution map. -/
theorem isSolutionMap_top_formSolutionMap (P : CompactFormPair ℝ V H) (hB : IsCoercive P.form) :
    P.IsSolutionMap ⊤ (hB.formSolutionMap P.inclusion) := fun f ↦
  ⟨Submodule.mem_top, fun v _ ↦ hB.apply_formSolutionMap P.inclusion f v⟩

/-- **Solution maps exist and are unique** (Boffi, (7.1)–(7.4)). If the energy of the pair is
coercive on a closed subspace `L` of `V`, `α ‖u‖² ≤ a(u, u)` for `u ∈ L` with `α > 0`, then there
is exactly one continuous linear `S : H → V` with `S f ∈ L` and `a(S f, v) = ⟪f, j v⟫` for all
`v ∈ L`. It is `IsCoercive.formSolutionMap` of the form restricted to `L`. -/
theorem existsUnique_isSolutionMap (P : CompactFormPair ℝ V H) {α : ℝ} (hα : 0 < α)
    {L : Submodule ℝ V} (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u)
    (hL : IsClosed (L : Set V)) : ∃! S : H →L[ℝ] V, P.IsSolutionMap L S := by
  have : CompleteSpace L := hL.completeSpace_coe
  let B : V →L[ℝ] V →L[ℝ] ℝ := P.form
  have hB : IsCoercive (B.bilinearComp L.subtypeL L.subtypeL) := ⟨α, hα, fun u ↦ by
    simpa [B, pow_two, mul_assoc, energy_def] using hcoer u u.property⟩
  let J := P.inclusion.comp L.subtypeL
  refine ⟨L.subtypeL.comp (hB.formSolutionMap J), fun f ↦ ⟨(hB.formSolutionMap J f).property,
    fun v hv ↦ by simpa [B, J] using hB.apply_formSolutionMap J f ⟨v, hv⟩⟩, ?_⟩
  intro S hS
  ext f
  have hu := hB.eq_formSolutionMap J (u := ⟨S f, (hS f).1⟩) fun v ↦ by
    simpa [B, J] using (hS f).2 v v.property
  simpa using congrArg Subtype.val hu

end CompactFormPair

end TauCeti
