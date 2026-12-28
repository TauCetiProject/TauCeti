/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.ReflectsIso.Faithful
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Faithfulness of additive functors that reflect isomorphisms

For each pair of morphisms identified by an additive functor, the functor kills their difference.
If the functor preserves a kernel of this difference, the image of the kernel arrow is
an isomorphism. The dual argument uses a cokernel. These criteria only require kernels
or cokernels of morphisms killed by the functor.

For a family of functors the same criteria give joint faithfulness. Reflection of
isomorphisms is needed only on monomorphisms for the limit criterion and on
epimorphisms for the colimit criterion.

## Main results

* `CategoryTheory.JointlyFaithful.of_hasCokernel_of_map_eq_zero`: the joint cokernel criterion.

* `CategoryTheory.JointlyFaithful.of_hasKernel_of_map_eq_zero`: the joint kernel criterion.

* `CategoryTheory.Functor.faithful_of_hasKernel_of_map_eq_zero`: an additive functor that reflects
  isomorphisms is faithful if each morphism that it kills has a kernel and it preserves this kernel.
* `CategoryTheory.Functor.faithful_of_hasCokernel_of_map_eq_zero`: the same with cokernels.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VI.7.
-/

public section

namespace CategoryTheory.JointlyFaithful

open Limits

variable {C : Type*} [Category* C] {I : Type*} {D : I → Type*} [∀ i, Category* (D i)]
  (F : ∀ i, C ⥤ D i)

variable [Preadditive C] [∀ i, Preadditive (D i)] [∀ i, (F i).Additive]

/-- The family is jointly faithful if it reflects isomorphisms on monos and every
morphism killed by all functors has a kernel preserved by each functor. -/
theorem of_hasKernel_of_map_eq_zero
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f], (∀ i, IsIso ((F i).map f)) → IsIso f)
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (∀ i, (F i).map f = 0) →
      HasKernel f ∧ ∀ i, PreservesLimit (parallelPair f 0) (F i)) :
    JointlyFaithful F := by
  constructor
  intro X Y f g hfg
  have h0 i : (F i).map (f - g) = 0 := by rw [(F i).map_sub, hfg i, sub_self]
  obtain ⟨_, hp⟩ := h (f - g) h0
  have := hF (kernel.ι (f - g)) fun i ↦ by
    have := hp i
    exact KernelFork.IsLimit.isIso_ι _
      (KernelFork.mapIsLimit _ (kernelIsKernel (f - g)) (F i)) (h0 i)
  exact sub_eq_zero.mp (eq_zero_of_epi_kernel (f - g))

/-- The family is jointly faithful if it reflects isomorphisms on epis and every
morphism killed by all functors has a cokernel preserved by each functor. -/
theorem of_hasCokernel_of_map_eq_zero
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Epi f], (∀ i, IsIso ((F i).map f)) → IsIso f)
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (∀ i, (F i).map f = 0) →
      HasCokernel f ∧ ∀ i, PreservesColimit (parallelPair f 0) (F i)) :
    JointlyFaithful F := by
  constructor
  intro X Y f g hfg
  have h0 i : (F i).map (f - g) = 0 := by rw [(F i).map_sub, hfg i, sub_self]
  obtain ⟨_, hp⟩ := h (f - g) h0
  have := hF (cokernel.π (f - g)) fun i ↦ by
    have := hp i
    exact CokernelCofork.IsColimit.isIso_π _
      (CokernelCofork.mapIsColimit _ (cokernelIsCokernel (f - g)) (F i)) (h0 i)
  exact sub_eq_zero.mp (eq_zero_of_mono_cokernel (f - g))

end CategoryTheory.JointlyFaithful

namespace CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.ReflectsIsomorphisms]

variable [Preadditive C] [Preadditive D] [F.Additive]

/-- An additive functor that reflects isomorphisms is faithful if each morphism that it kills has a
kernel and the functor preserves this kernel. -/
theorem faithful_of_hasKernel_of_map_eq_zero
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f = 0 →
      HasKernel f ∧ PreservesLimit (parallelPair f 0) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    let G : Unit → C ⥤ D := fun _ ↦ F
    have : ∀ i, (G i).Additive := fun _ ↦ inferInstanceAs F.Additive
    have hG : JointlyFaithful G := by
      apply JointlyFaithful.of_hasKernel_of_map_eq_zero G
      · intro X Y a _ ha
        have : IsIso (F.map a) := ha ()
        exact isIso_of_reflects_iso a F
      · intro X Y f ha
        obtain ⟨e, p⟩ := h f (ha ())
        exact ⟨e, fun _ ↦ p⟩
    exact hG.map_injective fun _ ↦ hfg

/-- An additive functor that reflects isomorphisms is faithful if each morphism that it kills has a
cokernel and the functor preserves this cokernel. -/
theorem faithful_of_hasCokernel_of_map_eq_zero
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f = 0 →
      HasCokernel f ∧ PreservesColimit (parallelPair f 0) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    let G : Unit → C ⥤ D := fun _ ↦ F
    have : ∀ i, (G i).Additive := fun _ ↦ inferInstanceAs F.Additive
    have hG : JointlyFaithful G := by
      apply JointlyFaithful.of_hasCokernel_of_map_eq_zero G
      · intro X Y a _ ha
        have : IsIso (F.map a) := ha ()
        exact isIso_of_reflects_iso a F
      · intro X Y f ha
        obtain ⟨e, p⟩ := h f (ha ())
        exact ⟨e, fun _ ↦ p⟩
    exact hG.map_injective fun _ ↦ hfg

end CategoryTheory.Functor
