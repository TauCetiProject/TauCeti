/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# The maximal real subfield in the self-adjoint adeles of a CM field

Let `E` be a CM field with maximal real subfield `E⁺`. The self-adjoint adeles of `E` play the
part of the adeles of `E⁺`; in coordinates they are `ℝ^f × 𝔸_f⁺`, with one real coordinate at
each of the `f` infinite places of `E` and `𝔸_f⁺ = selfAdjoint 𝔸ᶠ[E]`. The field `E⁺` embeds in
them diagonally by `a ↦ ((Re Φ_v(a))_v, a)`, with `Φ_v` the embedding at the infinite place `v`.

## Main declarations

* `TauCeti.selfAdjointAdeleEmbedding`: the embedding `E⁺ → ℝ^f × 𝔸_f⁺`.
* `TauCeti.selfAdjointAdeleEmbedding_injective`: it is injective.

## Provenance

Ported from `New.realAdele` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean), restated on Tau Ceti's self-adjoint finite adeles.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- The embedding of the maximal real subfield `E⁺` of a CM field `E` in its self-adjoint adeles,
written as `ℝ^f × 𝔸_f⁺`: `a ↦ ((Re Φ_v(a))_v, a)`, with `Φ_v` the embedding at the infinite
place `v` of `E`. -/
def selfAdjointAdeleEmbedding : E⁺ →+ (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E] :=
  AddMonoidHom.prod
    { toFun a v := (v.embedding (a : E)).re
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }
    { toFun a := ⟨algebraMap E 𝔸ᶠ[E] a, by
        rw [selfAdjoint.mem_iff, ← algebraMap_complexConj, complexConj_apply_eq_self]⟩
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp }

variable {E}

/-- The real coordinate of `a ∈ E⁺` at the infinite place `v` is `Re Φ_v(a)`. -/
@[simp]
theorem selfAdjointAdeleEmbedding_fst (a : E⁺) (v : InfinitePlace E) :
    (selfAdjointAdeleEmbedding E a).1 v = (v.embedding (a : E)).re :=
  (rfl)

/-- The finite coordinate of `a ∈ E⁺` is its image in the finite adeles of `E`. -/
@[simp]
theorem coe_selfAdjointAdeleEmbedding_snd (a : E⁺) :
    ((selfAdjointAdeleEmbedding E a).2 : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] a :=
  (rfl)

/-- The embedding of `E⁺` in its self-adjoint adeles is injective. -/
theorem selfAdjointAdeleEmbedding_injective :
    Function.Injective (selfAdjointAdeleEmbedding E) := fun a b h ↦ by
  have h2 := congrArg (fun z ↦ (z.2 : 𝔸ᶠ[E])) h
  simp only [coe_selfAdjointAdeleEmbedding_snd] at h2
  exact Subtype.ext (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E) h2)

/-- The image of `E⁺` in its self-adjoint adeles is countable. -/
instance countable_range_selfAdjointAdeleEmbedding :
    Countable (selfAdjointAdeleEmbedding E).range :=
  (selfAdjointAdeleEmbedding E).rangeRestrict_surjective.countable

end TauCeti
