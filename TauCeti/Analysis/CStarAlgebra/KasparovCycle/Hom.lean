/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KasparovCycle.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self

/-!
# The Kasparov cycle of a graded homomorphism

A graded `⋆`-homomorphism `ψ : A → B` into a σ-unital graded C⋆-algebra `B` gives the Kasparov
cycle `(B, ψ, 0)`: the module is `B` as a right Hilbert module over itself, `a` acts by left
multiplication by `ψ a`, and the operator is zero. It is a cycle because left multiplications are
module-compact operators of `B`, so that `(0² - 1) ψ(a) = -ψ(a)` is module-compact. For `ψ = id`
it is the identity cycle `(A, id, 0)`.

## Main declarations

* `TauCeti.KasparovCycle.ofGradedHom ψ`: the cycle `(B, ψ, 0)`.
* `TauCeti.KasparovCycle.isDegenerate_ofGradedHom_iff`: it is degenerate if and only if `ψ = 0`.
* `TauCeti.KasparovCycle.comap_ofGradedHom`: its restriction along `f` is the cycle of `ψ ∘ f`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 17.1.1.
-/

public section

open CStarModule

namespace TauCeti.KasparovCycle

open AdjointableMap

variable {A A' B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing A'] [StarRing A'] [Module ℂ A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {α : StarGrading A} {α' : StarGrading A'} {β : StarGrading B}

/-- The Kasparov cycle `(B, ψ, 0)` of a graded `⋆`-homomorphism `ψ : A → B`. The right Hilbert
module `B` over itself has to be countably generated, that is, `B` has to be σ-unital
(`CStarModule.isCountablyGenerated_self_iff`). -/
noncomputable def ofGradedHom (ψ : A →⋆ₙₐ[ℂ] B) (hψ : α.IsGradedHom β ψ)
    (hB : IsCountablyGenerated Bᵐᵒᵖ B) : KasparovCycle α β.op B :=
  ofCompact (.self β) ((mulLeftStarHom B).comp ψ) hB
    (StarGrading.isGradedHom_iff.2 fun a ↦ AdjointableMap.ext fun b ↦ by
      rw [CStarModuleGrading.operatorGrading_apply,
        CStarModuleGrading.self_mulLeftStarHom_comp_apply hψ, CStarModuleGrading.apply_apply])
    (mulLeftStarHom_comp_apply_mem_compactOperator ψ)

variable (ψ : A →⋆ₙₐ[ℂ] B) (hψ : α.IsGradedHom β ψ) (hB : IsCountablyGenerated Bᵐᵒᵖ B)

@[simp]
theorem grading_ofGradedHom : (ofGradedHom ψ hψ hB).grading = .self β :=
  grading_ofCompact ..

@[simp]
theorem rep_ofGradedHom_apply (a : A) : (ofGradedHom ψ hψ hB).rep a = mulLeft B (ψ a) := by
  simp [ofGradedHom]

@[simp]
theorem op_ofGradedHom : (ofGradedHom ψ hψ hB).op = 0 :=
  op_ofCompact ..

/-- The cycle of a graded homomorphism is degenerate if and only if the homomorphism is zero. In
particular the identity cycle of a nonzero algebra is not degenerate. -/
@[simp]
theorem isDegenerate_ofGradedHom_iff : (ofGradedHom ψ hψ hB).IsDegenerate ↔ ψ = 0 := by
  rw [ofGradedHom, isDegenerate_ofCompact_iff]
  refine ⟨fun h ↦ NonUnitalStarAlgHom.ext fun a ↦ mulLeft_injective ?_, fun h ↦ ?_⟩
  · simpa using DFunLike.congr_fun h a
  · exact NonUnitalStarAlgHom.ext fun a ↦ by simp [h]

/-- The restriction of the cycle of `ψ` along `f` is the cycle of `ψ ∘ f`. -/
theorem comap_ofGradedHom (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (ofGradedHom ψ hψ hB).comap f hf = ofGradedHom (ψ.comp f) (hψ.comp hf) hB :=
  KasparovCycle.ext (by simp) (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)

end TauCeti.KasparovCycle
