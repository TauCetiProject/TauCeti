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
import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Complemented
import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.KSGNS
import TauCeti.Analysis.CStarAlgebra.Module.Stabilization
import TauCeti.Analysis.Normed.Algebra.Unitization.Separable

/-!
# Dilating completely positive contractions on countably generated modules

The KSGNS module of a completely positive map `φ : A →CP AdjointableMap C E E` is countably
generated when `A` is separable and `E` is countably generated
(`CompletelyPositiveMap.isCountablyGenerated_ksgns`). Combined with Kasparov's
stabilization theorem this dilates an arbitrary completely positive contraction, strict or not, on a
countably generated right Hilbert `B`-module `F` to a representation of `A` on `F ⊕ H_B`, where
`H_B = ℓ²(ℕ, B)` is the standard module.

A contraction that is not strict has no dilation through a nondegenerate representation. Instead
one dilates its unital extension to the unitization of `A`, which is strict because its domain is
unital and for which the dilating operator is an isometry, and then restricts the representation
to `A`.

## Main declarations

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

/-- **The stabilized Kasparov–Stinespring dilation.** Every completely positive contraction from a
separable C⋆-algebra `A` into the adjointable operators of a countably generated right Hilbert
`B`-module `F` is the 11-corner of a representation of `A` by adjointable operators on `F ⊕ H_B`.
Neither strictness of `φ` nor σ-unitality of `B` is assumed. -/
theorem exists_dilation_prod_standardModule {A B F : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NonUnitalCStarAlgebra B]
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
  have hVc := (AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id
    hV).orthogonal
  obtain ⟨S, hS, hSV⟩ := ((ψ.isCountablyGenerated_ksgns
    hF).of_isOrthogonallyComplemented hVc).exists_adjoint_comp_self_eq_id_comp_eq_inl hV
  refine ⟨(AdjointableMap.corner S hS).comp
    (ψ.ksgnsHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)), fun a ↦ ?_⟩
  have hVa : V.adjoint.comp ((ψ.ksgnsHom a).comp V) = φ a :=
    (ψ.isStrict.ksgns_eq a).trans (by simp [ψ])
  rw [← hSV, ← hVa]
  ext x
  simp [AdjointableMap.corner_apply,
    AdjointableMap.adjoint_apply_apply_of_adjoint_comp_self_eq_id hS]

end CompletelyPositiveMap
