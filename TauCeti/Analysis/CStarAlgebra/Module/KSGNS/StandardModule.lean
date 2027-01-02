/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Standard
public import TauCeti.Analysis.CStarAlgebra.Module.KSGNS.Dilation
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Unitization
import TauCeti.Analysis.CStarAlgebra.Module.Stabilization
import TauCeti.Analysis.Normed.Algebra.Unitization.Separable
import TauCeti.Topology.Algebra.Module.Span

/-!
# Dilating completely positive contractions on countably generated modules

The KSGNS module of a completely positive map `φ : A →CP AdjointableMap C E E` is countably
generated when `A` is separable and `E` is countably generated. Combined with Kasparov's
stabilization theorem this dilates an arbitrary completely positive contraction, strict or not, on a
countably generated right Hilbert `B`-module `F` to a representation of `A` on `F ⊕ H_B`, where
`H_B = ℓ²(ℕ, B)` is the standard module.

A contraction that is not strict has no dilation through a nondegenerate representation. Instead
one dilates its unital extension to the unitization of `A`, which is strict because its domain is
unital and for which the dilating operator is an isometry, and then restricts the representation
to `A`.

## Main declarations

* `CompletelyPositiveMap.isCountablyGenerated_ksgns`: countable generation of the KSGNS module.
* `CompletelyPositiveMap.exists_dilation_prod_standardModule`: a completely positive contraction
  `φ : A → L_B(F)` is the 11-corner of a representation on `F ⊕ H_B`. For σ-unital `B` this applies
  to `F = H_B` by `TauCeti.standardModule.isCountablyGenerated_iff`, and gives a representation on
  `H_B ⊕ H_B`.

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Theorem 13.7.2.
-/

public section

open Filter TauCeti TensorProduct Topology
open scoped CStarAlgebra ComplexOrder WithCStarModule

namespace CompletelyPositiveMap

variable {A C E : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul C E] [CStarModule C E] [CompleteSpace E]

/-- The KSGNS module of a completely positive map is countably generated when the domain is
separable and the module acted on is countably generated. Strictness is not needed. -/
theorem isCountablyGenerated_ksgns [TopologicalSpace.SeparableSpace A]
    (φ : A →CP AdjointableMap C E E) (hE : CStarModule.IsCountablyGenerated C E) :
    CStarModule.IsCountablyGenerated C φ.KSGNS := by
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense A
  obtain ⟨t, ht, htd⟩ := CStarModule.isCountablyGenerated_iff.1 hE
  let g : Set φ.KSGNS := Set.image2 (fun a x ↦ φ.toKSGNS a x) s t
  refine CStarModule.isCountablyGenerated_of_topologicalClosure_eq_top (s := g)
    (hs.image2 ht _) (eq_top_iff.2 ?_)
  set P := (Submodule.span ℂ {z | ∃ c : C, ∃ x ∈ g, c • x = z}).topologicalClosure
  have hPc : IsClosed (P : Set φ.KSGNS) := Submodule.isClosed_topologicalClosure _
  -- first `a ⊗ x ∈ P` for `a ∈ s` and every `x`, then for every `a`
  have h₁ (a : A) (ha : a ∈ s) (x : E) : φ.toKSGNS a x ∈ P :=
    CStarModule.apply_mem_topologicalClosure_span_smul (t := g) (φ.toKSGNS a)
      (fun c x ↦ (φ.smul_toKSGNS c a x).symm) htd
      (fun x hx ↦ ⟨a, ha, x, hx, rfl⟩) x
  have h₂ (a : A) (x : E) : φ.toKSGNS a x ∈ P :=
    closure_minimal (s := s) (t := (φ.toKSGNS.flip x) ⁻¹' P) (fun a ha ↦ h₁ a ha x)
      (hPc.preimage (φ.toKSGNS.flip x).continuous) (hsd a)
  rw [← Submodule.dense_iff_topologicalClosure_eq_top.mp φ.dense_span_range_toKSGNS]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hPc
  rintro _ ⟨⟨a, x⟩, rfl⟩
  exact h₂ a x

/-- **The stabilized Kasparov–Stinespring dilation.** Every completely positive contraction from a
separable C⋆-algebra `A` into the adjointable operators of a countably generated right Hilbert
`B`-module `F` is the 11-corner of a representation of `A` by adjointable operators on `F ⊕ H_B`.
Neither strictness of `φ` nor σ-unitality of `B` is assumed. -/
theorem exists_dilation_prod_standardModule {B F : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F]
    [CStarModule Bᵐᵒᵖ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace A]
    (φ : A →CP AdjointableMap Bᵐᵒᵖ F F) (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (hF : CStarModule.IsCountablyGenerated Bᵐᵒᵖ F) :
    ∃ ρ : A →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, F × standardModule B)
        C⋆ᵐᵒᵈ(Bᵐᵒᵖ, F × standardModule B),
      ∀ a, (AdjointableMap.inl Bᵐᵒᵖ F (standardModule B)).adjoint.comp
        ((ρ a).comp (AdjointableMap.inl Bᵐᵒᵖ F (standardModule B))) = φ a := by
  let ψ := φ.unitalExtension hφ
  let V := ψ.isStrict.ksgnsOp
  have hV : V.adjoint.comp V = .id Bᵐᵒᵖ F := by
    simp [V, ψ, AdjointableMap.one_def]
  obtain ⟨S, hS, hSV⟩ :=
    (ψ.isCountablyGenerated_ksgns hF).exists_adjoint_comp_self_eq_id_comp_eq_inl hV
  refine ⟨(AdjointableMap.conjIsometry hS).comp
    (ψ.ksgnsHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)), fun a ↦ ?_⟩
  have hVa : V.adjoint.comp ((ψ.ksgnsHom a).comp V) = φ a := by
    simpa [ψ] using ψ.isStrict.ksgns_eq a
  rw [← hSV, ← hVa]
  ext x
  simp [AdjointableMap.adjoint_apply_apply_of_adjoint_comp_self_eq_id hS]

end CompletelyPositiveMap
