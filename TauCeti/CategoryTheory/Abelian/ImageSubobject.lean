/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Exact.Abelian
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Image subobjects in abelian categories

In an abelian category, a morphism `a : A ⟶ Y` factors through the image subobject of
`f : X ⟶ Y` exactly when, after precomposition with an epimorphism, it lifts along `f`
(`imageSubobject_factors_iff_up_to_refinements`). This is the subobject form of the
characterization of epimorphisms in `Mathlib.CategoryTheory.Abelian.Refinements`. As a
consequence, the restriction of `f` to the preimage of a subobject of its image is an
epimorphism onto that subobject (`Subobject.epi_pullbackπ_of_le_imageSubobject`). Factorizations
through image subobjects lift along a commutative square whose map on the sources is an epimorphism,
provided the kernel of the target map lies in the image of the source map
(`imageSubobject_factors_of_comm`).

## Main results

* `CategoryTheory.imageSubobject_factors_iff_up_to_refinements`: a morphism factors through the
  image subobject of `f` exactly when it lifts along `f` up to refinements.
* `CategoryTheory.Subobject.epi_pullbackπ_of_le_imageSubobject`: the restriction of `f` to the
  preimage of a subobject of its image is an epimorphism onto that subobject.
* `CategoryTheory.imageSubobject_factors_of_comm`: lifting factorizations through image
  subobjects along a commutative square.
* `CategoryTheory.exists_isPushout_kernel_ι_of_mono`: pushing out the source of a morphism along a
  monomorphism from its kernel replaces the kernel and keeps the image.
-/

public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

/-- A morphism factors through the image subobject of `f` if and only if it lifts along `f`
up to refinements. -/
lemma imageSubobject_factors_iff_up_to_refinements (f : X ⟶ Y) {A : C} (a : A ⟶ Y) :
    (imageSubobject f).Factors a ↔
      ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (x : A' ⟶ X), π ≫ a = x ≫ f := by
  constructor
  · intro h
    obtain ⟨A', π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi
      (factorThruImageSubobject f) ((imageSubobject f).factorThru a h)
    exact ⟨A', π, hπ, x, by
      rw [← Subobject.factorThru_arrow _ a h, reassoc_of% hx, imageSubobject_arrow_comp]⟩
  · rintro ⟨A', π, hπ, x, hx⟩
    have hf : f ≫ cokernel.π (imageSubobject f).arrow = 0 := by
      calc f ≫ cokernel.π (imageSubobject f).arrow =
          factorThruImageSubobject f ≫ (imageSubobject f).arrow ≫
            cokernel.π (imageSubobject f).arrow := by rw [imageSubobject_arrow_comp_assoc]
        _ = 0 := by rw [cokernel.condition, comp_zero]
    have ha : a ≫ cokernel.π (imageSubobject f).arrow = 0 := by
      rw [← cancel_epi π, reassoc_of% hx, hf, comp_zero, comp_zero]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift'
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (imageSubobject f).arrow)) a ha
    exact hl ▸ Subobject.factors_comp_arrow (P := imageSubobject f) l

/-- The restriction of `f : X ⟶ Y` to the preimage of a subobject `y` of the image of `f` is an
epimorphism onto `y`. -/
lemma Subobject.epi_pullbackπ_of_le_imageSubobject (f : X ⟶ Y) {y : Subobject Y}
    (hy : y ≤ imageSubobject f) : Epi (Subobject.pullbackπ f y) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro A b
  obtain ⟨A', π, hπ, x, hx⟩ := (imageSubobject_factors_iff_up_to_refinements f (b ≫ y.arrow)).1
    (Subobject.factors_of_le _ hy (Subobject.factors_comp_arrow b))
  exact ⟨A', π, hπ, (Subobject.isPullback f y).lift (π ≫ b) x (by simpa using hx),
    by simp⟩

/-- **Lifting factorizations along a commutative square.** Let `α ≫ p = p' ≫ α'` with `p'` an
epimorphism, and suppose that the kernel of `p` lies in the image of `α`. If `y ≫ p` factors
through the image of `α'`, then `y` factors through the image of `α`. -/
lemma imageSubobject_factors_of_comm {E F E' F' W : C} (p : E ⟶ F)
    (α : E' ⟶ E) (α' : F' ⟶ F) (p' : E' ⟶ F') [Epi p'] (w : α ≫ p = p' ≫ α')
    (h : kernelSubobject p ≤ imageSubobject α) (y : W ⟶ E)
    (hy : (imageSubobject α').Factors (y ≫ p)) : (imageSubobject α).Factors y := by
  obtain ⟨A₁, π₁, _, x, hx⟩ := (imageSubobject_factors_iff_up_to_refinements α' _).1 hy
  obtain ⟨A₂, π₂, _, z, hz⟩ := surjective_up_to_refinements_of_epi p' x
  rw [← Subobject.factors_comp_iff_of_epi _ (π₂ ≫ π₁)]
  have hk : (kernelSubobject p).Factors ((π₂ ≫ π₁) ≫ y - z ≫ α) :=
    kernelSubobject_factors _ _ (by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hx, Category.assoc, w,
        ← Category.assoc z, ← hz, Category.assoc, sub_self])
  have := Subobject.factors_add _ _ (Subobject.factors_of_le _ h hk)
    (imageSubobject_factors_comp_self α z)
  rwa [sub_add_cancel] at this

/-- Let `h : X ⟶ Y` be a morphism with a monomorphism `i : kernel h ⟶ S`. Pushing out `X` along `i`
gives a morphism with kernel `S` and the same image. -/
lemma exists_isPushout_kernel_ι_of_mono {S : C} (h : X ⟶ Y) (i : kernel h ⟶ S) [Mono i] :
    ∃ (M : C) (h' : M ⟶ Y) (ι : X ⟶ M) (_ : Mono ι) (e : S ≅ kernel h'), ι ≫ h' = h ∧
      imageSubobject h' = imageSubobject h ∧
        IsPushout (kernel.ι h) (i ≫ e.hom) ι (kernel.ι h') := by
  let E : ShortComplex C := .mk (kernel.ι h) (factorThruImage h)
    (comp_factorThruImage_eq_zero (kernel.condition h))
  have hE : E.ShortExact := (ShortComplex.exact_kernel h).shortExact_factorThruImage
  have sq : IsPushout E.f i _ _ := IsPushout.of_hasPushout (kernel.ι h) i
  have hS' := TauCeti.shortExact_cobaseChange hE sq
  obtain ⟨π, hπ, hπ₁, hπ₂, hk⟩ : ∃ (π : pushout (kernel.ι h) i ⟶ image h) (_ : Epi π),
      pushout.inl _ _ ≫ π = factorThruImage h ∧ ∃ w : pushout.inr (kernel.ι h) i ≫ π = 0,
        Nonempty (IsLimit (KernelFork.ofι _ w)) :=
    ⟨_, hS'.epi_g, TauCeti.inl_cobaseChangeπ E sq, TauCeti.inr_cobaseChangeπ E sq, ⟨hS'.fIsKernel⟩⟩
  obtain ⟨hk⟩ := hk
  let e := (isKernelCompMono hk (image.ι h) rfl).conePointUniqueUpToIso
    (kernelIsKernel (π ≫ image.ι h))
  have he : e.hom ≫ kernel.ι (π ≫ image.ι h) = pushout.inr _ _ :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine ⟨_, π ≫ image.ι h, pushout.inl _ _, inferInstance, e, ?_, ?_, ?_⟩
  · rw [reassoc_of% hπ₁, image.fac]
  · rw [imageSubobject_comp_eq_of_epi, ← imageSubobject_comp_eq_of_epi (factorThruImage h)]
    simp only [image.fac]
  · exact sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp [E]) (by simp) (by simp)
      (by simp [he])

end CategoryTheory
