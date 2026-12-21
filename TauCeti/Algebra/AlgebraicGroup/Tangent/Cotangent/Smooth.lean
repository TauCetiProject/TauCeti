/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import Mathlib.RingTheory.RingHom.Smooth
import TauCeti.RingTheory.Ideal.Cotangent.Smooth

/-!
# Formally smooth morphisms are injective on cotangent spaces at the identity

Let `f : A →ₐc[R] A'` be a morphism of commutative bialgebras, the coordinate map of a morphism
of affine monoids `Spec A' → Spec A` over `Spec R`. If `A'` is formally smooth over `A`, then the
induced map `ω_A → ω_{A'}` of cotangent spaces at the identity, `ω = (ker ε) ⧸ (ker ε) ^ 2`, is
injective. Over a field this is the familiar surjectivity of the differential of a smooth
morphism; over a general base ring the cotangent statement is the stronger one, since it also
sees torsion in `ω`.

For a short exact sequence `1 → N → G → Q → 1` of affine groups the quotient map `G → Q` is
formally smooth when the kernel `N` is smooth, for instance étale. Together with the right
exactness of the conormal sequence (`TauCeti.Bialgebra.exact_cotangentSpaceMap`) this makes
`0 → ω_Q → ω_G → ω_N → 0` exact.

## Main results

* `BialgHom.cotangentSpaceMap_injective_of_formallySmooth`: a formally smooth bialgebra morphism
  is injective on cotangent spaces at the identity.

The proof applies `Ideal.mapCotangent_injective_of_formallySmooth` to the augmentation ideals,
lifting the identity point of `Spec A` through `Spec A'` by the counit of `A'`.
-/

public section

namespace BialgHom

open TauCeti.Bialgebra

variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A'] [Bialgebra R A]
  [Bialgebra R A']

/-- **A formally smooth morphism is injective on cotangent spaces.** If the bialgebra morphism
`f : A →ₐc[R] A'` makes `A'` formally smooth over `A`, then the cotangent map `ω_A → ω_{A'}` at
the identity is injective. -/
theorem cotangentSpaceMap_injective_of_formallySmooth (f : A →ₐc[R] A')
    (hf : (f : A →ₐ[R] A').toRingHom.FormallySmooth) :
    Function.Injective (cotangentSpaceMap f) := by
  have hle : AugmentationIdeal R A ≤ (AugmentationIdeal R A').comap (f : A →ₐ[R] A') :=
    f.comap_augmentationIdeal.ge
  -- `cotangentSpaceMap f` is this `Ideal.mapCotangent`, but its body is not exposed to other
  -- modules, so the identification goes through the generators `toCotangent x`.
  have he : cotangentSpaceMap f = Ideal.mapCotangent _ _ (f : A →ₐ[R] A') hle :=
    LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := (AugmentationIdeal R A).toCotangent_surjective x
      simp
  rw [he]
  -- The counit of `A'` followed by `R → A ⧸ ker ε` lifts the identity point of `Spec A`
  -- through `Spec A'`, landing in the identity point.
  refine Ideal.mapCotangent_injective_of_formallySmooth (f : A →ₐ[R] A') hf hle
    ((algebraMap R (A ⧸ AugmentationIdeal R A)).comp
      (_root_.Bialgebra.counitAlgHom R A' : A' →+* R)) ?_ fun x hx ↦ ?_
  · refine RingHom.ext fun a ↦ (Ideal.Quotient.eq.mpr ?_).symm
    simp [RingHom.mem_ker, CoalgHomClass.counit_comp_apply]
  · simp_all [RingHom.mem_ker]

end BialgHom
