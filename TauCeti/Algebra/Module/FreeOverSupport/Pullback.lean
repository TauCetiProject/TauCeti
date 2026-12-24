/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.Module.FreeOverSupport.Superfluous
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Freeness of fibre products over their supports

For surjections `M₁ → M ← M₂` of modules free of the same rank over their scheme-theoretic
supports, the fibre product is free of that rank over its support if and only if
`Ann M = Ann M₁ + Ann M₂`, provided the target annihilator lies in the Jacobson radical.
Over a local ring the criterion also holds when the common target is zero.
The proof composes a presentation of the first factor with its surjection to the common target.
It lifts this composite to the second factor and uses the superfluous kernel of the second
surjection to show that the lift is surjective.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod p
  cohomology for GL2*, Invent. Math. 234 (2023), 1–128, Lemma 8.3.8.
-/

public section

open Submodule LinearMap

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] {f : M₁ →ₗ[R] M} {g : M₂ →ₗ[R] M}

/-- The pullback freeness criterion of Breuil–Herzig–Hu–Morra–Schraen, Lemma 8.3.8.
For surjections between modules free of the same rank over their supports, with common
target annihilator contained in the Jacobson radical, the fibre product is free of the same rank
over its support exactly when that annihilator is contained in the sum of the factor
annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_le_of_le_jacobson
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hI : annihilator R M ≤ Ring.jacobson R) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M ≤ annihilator R M₁ ⊔ annihilator R M₂ := by
  constructor
  · intro hP
    obtain ⟨p, hp⟩ := hP.exists_span_eq_top
    exact annihilator_le_sup_of_span_pullback_eq_top h₁ h₂ hf hp
  · intro hann
    obtain ⟨a, ha⟩ := h₁.exists_surjective
    obtain ⟨b, hb⟩ := Module.projective_lifting_property g (f.comp a) hg
    obtain ⟨w, hw⟩ := h₂.exists_span_eq_top
    have hb' : Function.Surjective b :=
      (hM.isSuperfluous_ker hw hg hI).surjective_of_surjective_comp (by rw [hb]; exact hf.comp ha)
    refine isFreeOverSupport_pullback_of_span_eq_top h₁ h₂ hM hf
      (u := a ∘ Pi.basisFun R (Fin r)) (w := b ∘ Pi.basisFun R (Fin r)) ?_ ?_ ?_ hann
    · rw [Set.range_comp]
      exact span_image_eq_top_of_surjective (Pi.basisFun R (Fin r)).span_eq ha
    · rw [Set.range_comp]
      exact span_image_eq_top_of_surjective (Pi.basisFun R (Fin r)).span_eq hb'
    · exact funext fun i ↦ (DFunLike.congr_fun hb (Pi.basisFun R (Fin r) i)).symm

/-- Under the same Jacobson radical hypothesis, freeness over the support of
the pullback is characterized by equality of the target annihilator and the sum of the two
factor annihilators. -/
theorem IsFreeOverSupport.pullback_iff_annihilator_eq_of_le_jacobson
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r)
    (hM : IsFreeOverSupport R M r) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hI : annihilator R M ≤ Ring.jacobson R) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M = annihilator R M₁ ⊔ annihilator R M₂ := by
  rw [h₁.pullback_iff_annihilator_le_of_le_jacobson h₂ hM hf hg hI]
  exact ⟨fun h ↦ le_antisymm h (sup_le (f.annihilator_le_of_surjective hf)
    (g.annihilator_le_of_surjective hg)), fun h ↦ h.le⟩

/-- **Freeness of fibre products over their supports** (Breuil–Herzig–Hu–Morra–Schraen,
Lemma 8.3.8). Over a local ring, let `M₁`, `M₂`, `M` be free of rank `r` over their supports and
`f : M₁ ↠ M`, `g : M₂ ↠ M` surjective. Then the fibre product `M₁ ×_M M₂` is free of rank `r` over
its support if and only if `Ann(M) ⊆ Ann(M₁) + Ann(M₂)`. -/
theorem isFreeOverSupport_pullback_iff_annihilator_le [IsLocalRing R]
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r) (h : IsFreeOverSupport R M r)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M ≤ annihilator R M₁ ⊔ annihilator R M₂ := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · constructor
    · intro hP
      obtain ⟨p, hp⟩ := hP.exists_span_eq_top
      exact annihilator_le_sup_of_span_pullback_eq_top h₁ h₂ hf hp
    · intro hle
      obtain ⟨u, hu⟩ := h₁.exists_span_eq_top
      obtain ⟨w, hw⟩ := h₂.exists_span_eq_top
      exact isFreeOverSupport_pullback_of_span_eq_top h₁ h₂ h hf hu hw (Subsingleton.elim _ _) hle
  · have hann : annihilator R M ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal fun h' ↦ not_subsingleton M (annihilator_eq_top_iff.mp h')
    exact h₁.pullback_iff_annihilator_le_of_le_jacobson h₂ h hf hg
      (hann.trans (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge)

/-- **Freeness of fibre products over their supports** (Breuil–Herzig–Hu–Morra–Schraen,
Lemma 8.3.8), with the annihilator condition as an equality. Over a local ring, let `M₁`, `M₂`, `M`
be free of rank `r` over their supports and `f : M₁ ↠ M`, `g : M₂ ↠ M` surjective. Then the fibre
product `M₁ ×_M M₂` is free of rank `r` over its support if and only if
`Ann(M) = Ann(M₁) + Ann(M₂)`. -/
theorem isFreeOverSupport_pullback_iff_annihilator_eq [IsLocalRing R]
    (h₁ : IsFreeOverSupport R M₁ r) (h₂ : IsFreeOverSupport R M₂ r) (h : IsFreeOverSupport R M r)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsFreeOverSupport R (f.pullback g) r ↔
      annihilator R M = annihilator R M₁ ⊔ annihilator R M₂ := by
  rw [isFreeOverSupport_pullback_iff_annihilator_le h₁ h₂ h hf hg]
  exact ⟨fun hle ↦ le_antisymm hle (sup_le (f.annihilator_le_of_surjective hf)
    (g.annihilator_le_of_surjective hg)), le_of_eq⟩

end Module
