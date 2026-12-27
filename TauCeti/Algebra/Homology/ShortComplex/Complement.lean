/-
Copyright (c) 2026 Fei Ren. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fei Ren
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Complements of the first term of a short exact sequence

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence in a balanced preadditive category, for
instance an abelian category, with maps `f` and `g`, and let `c : G ⟶ X₂` be a morphism. We compare
the composite `c ≫ g : G ⟶ X₃` with the sum map `X₁ ⊞ G ⟶ X₂`: one is a monomorphism, an
epimorphism or an isomorphism if and only if the other is. If `c` is a monomorphism, this says that
`G` meets `X₁` in zero, that `G` and `X₁` generate `X₂`, or that `G` is a complement of `X₁`, if and
only if `c ≫ g` has the corresponding property. The kernel of `c ≫ g` is the pullback of `c` and
`f`.

For the Hodge filtration and the conjugate filtration on de Rham cohomology, `c ≫ g` is the
Hasse–Witt map up to an isomorphism of its source.

## Main results

* `CategoryTheory.ShortComplex.Exact.mono_biprodDesc_iff`,
  `CategoryTheory.ShortComplex.Exact.epi_biprodDesc_iff`,
  `CategoryTheory.ShortComplex.Exact.isIso_biprodDesc_iff`: the sum map is a monomorphism, an
  epimorphism or an isomorphism if and only if `c ≫ g` is.
* `CategoryTheory.ShortComplex.Exact.isLimitKernelForkOfIsPullback`: the pullback of `c` and `f` is
  the kernel of `c ≫ g`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, §2.3.4.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C] {S : ShortComplex C} {G : C}

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` be exact and `c : G ⟶ X₂`. The sum map `X₁ ⊞ G ⟶ X₂` is a
monomorphism if and only if the composite `G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.mono_biprodDesc_iff (hS : S.Exact) [Mono S.f] [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) : Mono (biprod.desc S.f c) ↔ Mono (c ≫ S.g) := by
  refine ⟨fun _ ↦ Preadditive.mono_of_cancel_zero _ fun z hz ↦ ?_,
    fun _ ↦ Preadditive.mono_of_cancel_zero _ fun z hz ↦ ?_⟩
  · have h : biprod.lift (hS.lift (z ≫ c) (by simpa using hz)) (-z) = 0 := by
      rw [← cancel_mono (biprod.desc S.f c)]
      simp
    simpa using h =≫ biprod.snd
  · rw [biprod.desc_eq, Preadditive.comp_add] at hz
    have h₂ : z ≫ biprod.snd = 0 := by
      rw [← cancel_mono (c ≫ S.g)]
      simpa using hz =≫ S.g
    have h₁ : z ≫ biprod.fst = 0 := by
      rw [← cancel_mono S.f]
      simpa [reassoc_of% h₂] using hz
    ext <;> simp [h₁, h₂]

/-- Let `X₁ ⟶ X₂ ⟶ X₃` be exact with `X₂ ⟶ X₃` an epimorphism, and `c : G ⟶ X₂`. The sum map
`X₁ ⊞ G ⟶ X₂` is an epimorphism if and only if the composite `G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.epi_biprodDesc_iff (hS : S.Exact) [Epi S.g] [HasBinaryBiproduct S.X₁ G]
    (c : G ⟶ S.X₂) : Epi (biprod.desc S.f c) ↔ Epi (c ≫ S.g) := by
  refine ⟨fun _ ↦ Preadditive.epi_of_cancel_zero _ fun z hz ↦ ?_,
    fun _ ↦ Preadditive.epi_of_cancel_zero _ fun z hz ↦ ?_⟩
  · rw [← cancel_epi S.g, ← cancel_epi (biprod.desc S.f c)]
    ext
    · simp
    · simpa using hz
  · have h₁ : S.f ≫ z = 0 := by simpa using biprod.inl ≫= hz
    have h₂ : c ≫ z = 0 := by simpa using biprod.inr ≫= hz
    have h : hS.desc z h₁ = 0 := by
      rw [← cancel_epi (c ≫ S.g)]
      simpa using h₂
    rw [← hS.g_desc z h₁, h, comp_zero]

/-- **Complements in a short exact sequence.** Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be exact and
`c : G ⟶ X₂`. The sum map `X₁ ⊞ G ⟶ X₂` is an isomorphism if and only if the composite
`G ⟶ X₂ ⟶ X₃` is. -/
theorem Exact.isIso_biprodDesc_iff (hS : S.Exact) [Mono S.f] [Epi S.g]
    [HasBinaryBiproduct S.X₁ G] (c : G ⟶ S.X₂) :
    IsIso (biprod.desc S.f c) ↔ IsIso (c ≫ S.g) := by
  rw [isIso_iff_mono_and_epi, isIso_iff_mono_and_epi, hS.mono_biprodDesc_iff,
    hS.epi_biprodDesc_iff]

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` be exact and `c : G ⟶ X₂`. The pullback of `c` and `X₁ ⟶ X₂` is the
kernel of the composite `G ⟶ X₂ ⟶ X₃`. -/
noncomputable def Exact.isLimitKernelForkOfIsPullback (hS : S.Exact) [Mono S.f] {P : C}
    {a : P ⟶ G} {b : P ⟶ S.X₁} {c : G ⟶ S.X₂} (h : IsPullback a b c S.f) :
    IsLimit (KernelFork.ofι a (show a ≫ c ≫ S.g = 0 by simp [reassoc_of% h.w])) :=
  KernelFork.IsLimit.ofι _ _
    (fun z hz ↦ h.lift z (hS.lift (z ≫ c) (by simpa using hz)) (by simp))
    (fun _ _ ↦ h.lift_fst _ _ _)
    fun z hz m hm ↦ h.hom_ext (by simpa using hm) (by
      rw [← cancel_mono S.f]
      simp [← h.w, reassoc_of% hm])

end CategoryTheory.ShortComplex
