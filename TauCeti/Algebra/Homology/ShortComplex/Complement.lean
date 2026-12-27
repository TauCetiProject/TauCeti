/-
Copyright (c) 2026 Fei Ren. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fei Ren
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Complements of the first term of a short exact sequence

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in a balanced preadditive category, for
instance an abelian category, with maps `f` and `g`, and let `c : G ⟶ X₂` be a morphism. We compare
the composite `c ≫ g : G ⟶ X₃` with the sum map `X₁ ⊞ G ⟶ X₂`: one is a monomorphism, an
epimorphism or an isomorphism if and only if the other is. If `c` is a monomorphism, this says that
`G` meets `X₁` in zero, that `G` and `X₁` generate `X₂`, or that `G` is a complement of `X₁`, if and
only if `c ≫ g` has the corresponding property.

For a proper smooth morphism `π : X ⟶ S` in characteristic `p` satisfying Katz's hypotheses (the
Hodge-to-de Rham spectral sequence degenerates at `E₁` and the Hodge cohomology sheaves commute with
base change), taking `X₁ = F¹_Hdg`, `X₂ = ℋ^m_dR(X/S)`, `c` the inclusion of `F^m_conj`, and `g` the
projection modulo `F¹_Hdg` followed by the identification with `R^m π_* 𝒪_X`, the composite `c ≫ g`
is the Hasse–Witt map up to an isomorphism of its source.

## Main results

* `CategoryTheory.ShortComplex.Exact.mono_biprodDesc_iff`,
  `CategoryTheory.ShortComplex.Exact.epi_biprodDesc_iff`,
  `CategoryTheory.ShortComplex.Exact.isIso_biprodDesc_iff`: the sum map is a monomorphism, an
  epimorphism or an isomorphism if and only if `c ≫ g` is.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, §2.3.4.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C] {S : ShortComplex C} {G : C}

private noncomputable def biprodComparison (S : ShortComplex C) [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) :
    ShortComplex.mk (biprod.inl : S.X₁ ⟶ S.X₁ ⊞ G) biprod.snd (by simp) ⟶ S :=
  ShortComplex.homMk (𝟙 S.X₁) (biprod.desc S.f c) (c ≫ S.g) (by simp) (by ext <;> simp)

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` be exact and `c : G ⟶ X₂`. The sum map `X₁ ⊞ G ⟶ X₂` is a
monomorphism if and only if the composite `G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.mono_biprodDesc_iff (hS : S.Exact) [Mono S.f] [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) : Mono (biprod.desc S.f c) ↔ Mono (c ≫ S.g) := by
  refine ⟨fun _ ↦ Preadditive.mono_of_cancel_zero _ fun z hz ↦ ?_, fun _ ↦ ?_⟩
  · have h : biprod.lift (hS.lift (z ≫ c) (by simpa using hz)) (-z) = 0 := by
      rw [← cancel_mono (biprod.desc S.f c)]
      simp
    simpa using h =≫ biprod.snd
  · let φ := biprodComparison S c
    have := hS.hasZeroObject
    have : Mono φ.τ₁ := inferInstanceAs (Mono (𝟙 S.X₁))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (c ≫ S.g))
    exact mono_τ₂_of_exact_of_mono φ (Splitting.ofHasBinaryBiproduct S.X₁ G).exact

/-- Let `X₁ ⟶ X₂ ⟶ X₃` be exact with `X₂ ⟶ X₃` an epimorphism, and `c : G ⟶ X₂`. The sum map
`X₁ ⊞ G ⟶ X₂` is an epimorphism if and only if the composite `G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.epi_biprodDesc_iff (hS : S.Exact) [Epi S.g] [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) : Epi (biprod.desc S.f c) ↔ Epi (c ≫ S.g) := by
  let φ := biprodComparison S c
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Epi φ.τ₂ := inferInstanceAs (Epi (biprod.desc S.f c))
    exact epi_of_epi_fac φ.comm₂₃.symm
  · have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 S.X₁))
    have : Epi φ.τ₃ := inferInstanceAs (Epi (c ≫ S.g))
    exact epi_τ₂_of_exact_of_epi φ hS

/-- **Complements in a short exact sequence.** Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be exact and
`c : G ⟶ X₂`. The sum map `X₁ ⊞ G ⟶ X₂` is an isomorphism if and only if the composite
`G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.isIso_biprodDesc_iff (hS : S.Exact) [Mono S.f] [Epi S.g]
    [HasBinaryBiproduct S.X₁ G] (c : G ⟶ S.X₂) :
    IsIso (biprod.desc S.f c) ↔ IsIso (c ≫ S.g) := by
  rw [isIso_iff_mono_and_epi, isIso_iff_mono_and_epi, hS.mono_biprodDesc_iff,
    hS.epi_biprodDesc_iff]

end CategoryTheory.ShortComplex
