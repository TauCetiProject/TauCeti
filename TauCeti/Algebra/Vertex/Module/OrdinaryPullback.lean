/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary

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

The pullback usually has more stable subspaces and more morphisms than `M`: they need only be
compatible with the modes of the states `f v`. We show that these still respect the weights of
`M` as a `W`-module.

* A `V`-stable subspace `P` of an ordinary `W`-module `M` is homogeneous: `P = ⨆ α, P ⊓ M_α`.
  Both `P` and `M ⧸ P` are ordinary `V`-modules, with weight spaces `P ⊓ M_α` and the images
  of the `M_α`.
* A `V`-morphism between `W`-modules maps weight spaces to weight spaces of the same weight.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.L_pullback` and
  `TauCeti.FormalVertexAxioms.WeakModule.weightSpace_pullback`: conformal pullback preserves the
  Virasoro operators and the weight spaces.
* `TauCeti.FormalVertexAxioms.WeakModule.isOrdinary_pullback_iff`: conformal pullback preserves
  and reflects ordinary modules.
* `TauCeti.FormalVertexAxioms.WeakModule.IsOrdinary.iSup_inf_weightSpace_eq_of_pullback`:
  subspaces stable under the smaller algebra are homogeneous.
* `TauCeti.FormalVertexAxioms.WeakModule.IsOrdinary.weightSpace_quotient_pullback`: the weight
  spaces of the quotient by such a subspace.

## References

* J. Lepowsky, H. Li, *Introduction to Vertex Operator Algebras and Their Representations*,
  Section 4.1 (modules for a vertex operator algebra).
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V W M N : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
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

/-! ### Subspaces stable under the smaller algebra -/

/-- A subspace of an ordinary module which is stable only under the modes of a conformally
embedded algebra is still the sum of its intersections with the weight spaces. -/
theorem IsOrdinary.iSup_inf_weightSpace_eq_of_pullback {B : C.WeakModule M} (hB : B.IsOrdinary)
    {f : A.Hom C.toFormalVertexAxioms} (hf : f A.conformalVector = C.conformalVector)
    {P : Submodule K M} (hP : (B.pullback f).IsStable P) :
    ⨆ α, P ⊓ B.weightSpace α = P := by
  simpa only [B.weightSpace_pullback hf] using (hB.pullback hf).iSup_inf_weightSpace_eq hP

/-- The weight spaces of a stable subspace of a conformal pullback are its intersections with
the weight spaces of the original module. -/
theorem map_subtype_weightSpace_restrict_pullback (B : C.WeakModule M)
    {f : A.Hom C.toFormalVertexAxioms} (hf : f A.conformalVector = C.conformalVector)
    (P : Submodule K M) (hP : (B.pullback f).IsStable P) (α : K) :
    (((B.pullback f).restrict P hP).weightSpace α).map P.subtype = P ⊓ B.weightSpace α := by
  rw [map_subtype_weightSpace_restrict, B.weightSpace_pullback hf]

/-- The weight spaces of the quotient of a conformal pullback of an ordinary module are the
images of the weight spaces of the original module. -/
theorem IsOrdinary.weightSpace_quotient_pullback {B : C.WeakModule M} (hB : B.IsOrdinary)
    {f : A.Hom C.toFormalVertexAxioms} (hf : f A.conformalVector = C.conformalVector)
    {P : Submodule K M} (hP : (B.pullback f).IsStable P) (α : K) :
    ((B.pullback f).quotient P hP).weightSpace α = (B.weightSpace α).map P.mkQ := by
  rw [(hB.pullback hf).weightSpace_quotient hP, B.weightSpace_pullback hf]

/-! ### Morphisms over the smaller algebra -/

/-- A morphism between conformal pullbacks, which need only intertwine the modes of the smaller
algebra, maps each weight space of the original module into the weight space of the same
weight. -/
theorem Hom.mapsTo_weightSpace_of_pullback {B : C.WeakModule M} {E : C.WeakModule N}
    {f : A.Hom C.toFormalVertexAxioms} (hf : f A.conformalVector = C.conformalVector)
    (g : Hom (B.pullback f) (E.pullback f)) (α : K) :
    Set.MapsTo g (B.weightSpace α) (E.weightSpace α) := by
  simpa only [weightSpace_pullback _ hf] using g.mapsTo_weightSpace α

end TauCeti.FormalVertexAxioms.WeakModule
