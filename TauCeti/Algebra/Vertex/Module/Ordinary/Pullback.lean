/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic

/-!
# Restriction of ordinary modules along conformal morphisms

Let `f : V → W` be a morphism of vertex operator algebras which carries the conformal vector
of `V` to that of `W`. A weak `W`-module `M` pulls back to a weak `V`-module on the same
underlying space (`TauCeti.FormalVertexAxioms.WeakModule.pullback`). Since `L(n) = ω_(n+1)`,
the Virasoro operators of the pullback are those of `M`. Hence the weight spaces are the same
subspaces, and the pullback is ordinary exactly when `M` is.

The conformal hypothesis cannot be omitted. The vacuum gives a morphism to any vertex operator
algebra from the one-dimensional one, whose conformal vector is zero. Along this morphism every
module pulls back to one on which `L(0) = 0`, so all of it has weight zero.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.L_pullback` and
  `TauCeti.FormalVertexAxioms.WeakModule.weightSpace_pullback`: conformal pullback preserves the
  Virasoro operators and the weight spaces.
* `TauCeti.FormalVertexAxioms.WeakModule.isOrdinary_pullback_iff` and
  `TauCeti.FormalVertexAxioms.WeakModule.IsOrdinary.pullback`: conformal pullback preserves and
  reflects ordinary modules.

## References

* J. Lepowsky, H. Li, *Introduction to Vertex Operator Algebras and Their Representations*,
  Section 4.1 (modules for a vertex operator algebra).
* The conformal pullback preservation results (`L_pullback`, `weightSpace_pullback`, and
  `IsOrdinary.pullback`) follow `FusionImpliesPivotal/ConformalRestriction.lean` in the local
  Lean project `fusion-implies-pivotal` (developed with GPT-6 Codex).
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V W M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup M] [Module K M]
  {A : VertexOperatorAlgebraAxioms K V} {C : VertexOperatorAlgebraAxioms K W}

/-- Pullback along a morphism preserving the conformal vector leaves every Virasoro operator
unchanged. -/
theorem L_pullback (B : C.WeakModule M) {f : A.Hom C.toFormalVertexAxioms}
    (hf : f A.conformalVector = C.conformalVector) (n : ℤ) : (B.pullback f).L n = B.L n := by
  rw [L_def, L_def, pullback_field, LinearMap.comp_apply,
    FormalVertexAxioms.Hom.coe_toLinearMap, hf]

/-- Pullback along a morphism preserving the conformal vector leaves every weight space
unchanged. -/
theorem weightSpace_pullback (B : C.WeakModule M) {f : A.Hom C.toFormalVertexAxioms}
    (hf : f A.conformalVector = C.conformalVector) (α : K) :
    (B.pullback f).weightSpace α = B.weightSpace α := by
  rw [weightSpace_def, weightSpace_def, B.L_pullback hf]

/-- **Conformal pullback preserves and reflects ordinary modules.** -/
theorem isOrdinary_pullback_iff {B : C.WeakModule M} {f : A.Hom C.toFormalVertexAxioms}
    (hf : f A.conformalVector = C.conformalVector) :
    (B.pullback f).IsOrdinary ↔ B.IsOrdinary := by
  have h (α : K) := B.weightSpace_pullback hf α
  constructor <;> rintro ⟨h₁, h₂, h₃⟩
  · exact ⟨by simpa only [h] using h₁, fun α ↦ h α ▸ h₂ α, by simpa only [h] using h₃⟩
  · exact ⟨by simpa only [h] using h₁, fun α ↦ (h α).symm ▸ h₂ α, by simpa only [h] using h₃⟩

/-- The pullback of an ordinary module along a morphism preserving the conformal vector is
ordinary. -/
theorem IsOrdinary.pullback {B : C.WeakModule M} (hB : B.IsOrdinary)
    {f : A.Hom C.toFormalVertexAxioms} (hf : f A.conformalVector = C.conformalVector) :
    (B.pullback f).IsOrdinary :=
  (isOrdinary_pullback_iff hf).2 hB

end TauCeti.FormalVertexAxioms.WeakModule
