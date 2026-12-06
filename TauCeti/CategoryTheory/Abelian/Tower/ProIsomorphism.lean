/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Abelian.Tower.SixTerm
public import TauCeti.CategoryTheory.Functor.ProZero

/-!
# Pro-isomorphisms of towers induce isomorphisms on `lim` and `lim¹`

Let `C` be an abelian category with countable products in which countable products are exact
(`CountableAB4Star`). A *pro-isomorphism* of towers `f : F ⟶ G` is a morphism whose kernel and
cokernel are pro-zero (`CategoryTheory.Functor.proIsomorphisms`). We show that `f` induces
isomorphisms on `lim` and `lim¹`, the kernel and cokernel of the product–difference maps
(`CategoryTheory.Functor.towerLim`, `CategoryTheory.Functor.towerLimOne`).

The proof factors `f` through its image `I` and applies the six-term exact sequence
(`CategoryTheory.ShortComplex.ShortExact.towerLim_sixTerm_exact`) to the short exact sequences
`0 ⟶ ker f ⟶ F ⟶ I ⟶ 0` and `0 ⟶ I ⟶ G ⟶ coker f ⟶ 0`
(`CategoryTheory.ShortComplex.Exact.shortExact_factorThruImage`,
`CategoryTheory.ShortComplex.shortExact_image_ι_cokernel_π`), whose outer terms are pro-zero and
so have `lim = lim¹ = 0` (`CategoryTheory.Functor.IsProZero.isZero_towerLim`,
`CategoryTheory.Functor.IsProZero.isZero_towerLimOne`).

## Main declarations

* `CategoryTheory.Functor.isIso_towerLimMap_of_proIsomorphisms`,
  `CategoryTheory.Functor.isIso_towerLimOneMap_of_proIsomorphisms`: a pro-isomorphism of towers
  induces isomorphisms on `lim` and on `lim¹`.
* `CategoryTheory.Functor.isIso_towerLimMap_factorThruImage`,
  `CategoryTheory.Functor.isIso_towerLimOneMap_factorThruImage`,
  `CategoryTheory.Functor.isIso_towerLimMap_image_ι`,
  `CategoryTheory.Functor.isIso_towerLimOneMap_image_ι`: the two halves, for a morphism with
  pro-zero kernel onto its image and for the inclusion of the image with pro-zero cokernel.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open Limits

variable {C : Type*} [Category* C] [Abelian C] [HasCountableProducts C] [CountableAB4Star C]
  {F G : ℕᵒᵖ ⥤ C} (f : F ⟶ G)

/-- If the kernel of `f` is pro-zero, `f` induces an isomorphism from `lim F` to the `lim` of its
image. -/
theorem isIso_towerLimMap_factorThruImage (hK : (Limits.kernel f).IsProZero) :
    IsIso (towerLimMap (factorThruImage f)) := by
  have hS := (ShortComplex.exact_kernel f).shortExact_factorThruImage
  have : Mono (towerLimMap (factorThruImage f)) :=
    hS.towerLim_exact.mono_g (hK.isZero_towerLim.eq_of_src _ _)
  have : Epi (towerLimMap (factorThruImage f)) :=
    hS.epi_towerLimMap_of_isZero_towerLimOne hK.isZero_towerLimOne
  exact isIso_of_mono_of_epi _

/-- If the kernel of `f` is pro-zero, `f` induces an isomorphism from `lim¹ F` to the `lim¹` of its
image. -/
theorem isIso_towerLimOneMap_factorThruImage (hK : (Limits.kernel f).IsProZero) :
    IsIso (towerLimOneMap (factorThruImage f)) := by
  have hS := (ShortComplex.exact_kernel f).shortExact_factorThruImage
  have : Mono (towerLimOneMap (factorThruImage f)) :=
    hS.towerLimOne_exact.mono_g (hK.isZero_towerLimOne.eq_of_src _ _)
  have : Epi (towerLimOneMap (factorThruImage f)) := hS.epi_towerLimOneMap
  exact isIso_of_mono_of_epi _

/-- If the cokernel of `f` is pro-zero, the inclusion of the image of `f` induces an isomorphism
on `lim`. -/
theorem isIso_towerLimMap_image_ι (hQ : (cokernel f).IsProZero) :
    IsIso (towerLimMap (image.ι f)) := by
  have hS := ShortComplex.shortExact_image_ι_cokernel_π f
  have : Mono (towerLimMap (image.ι f)) := hS.mono_towerLimMap
  have : Epi (towerLimMap (image.ι f)) :=
    hS.towerLim_exact.epi_f (hQ.isZero_towerLim.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If the cokernel of `f` is pro-zero, the inclusion of the image of `f` induces an isomorphism
on `lim¹`. -/
theorem isIso_towerLimOneMap_image_ι (hQ : (cokernel f).IsProZero) :
    IsIso (towerLimOneMap (image.ι f)) := by
  have hS := ShortComplex.shortExact_image_ι_cokernel_π f
  have : Mono (towerLimOneMap (image.ι f)) :=
    hS.mono_towerLimOneMap_of_isZero_towerLim hQ.isZero_towerLim
  have : Epi (towerLimOneMap (image.ι f)) :=
    hS.towerLimOne_exact.epi_f (hQ.isZero_towerLimOne.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **Pro-isomorphisms induce isomorphisms on `lim`.** A morphism of towers with pro-zero kernel
and cokernel induces an isomorphism `lim F ≅ lim G`, when countable products are exact. -/
theorem isIso_towerLimMap_of_proIsomorphisms (hf : proIsomorphisms ℕᵒᵖ C f) :
    IsIso (towerLimMap f) := by
  rw [proIsomorphisms_iff] at hf
  have := isIso_towerLimMap_factorThruImage f hf.1
  have := isIso_towerLimMap_image_ι f hf.2
  rw [← image.fac f, towerLimMap_comp]
  infer_instance

/-- **Pro-isomorphisms induce isomorphisms on `lim¹`.** A morphism of towers with pro-zero kernel
and cokernel induces an isomorphism `lim¹ F ≅ lim¹ G`, when countable products are exact. -/
theorem isIso_towerLimOneMap_of_proIsomorphisms (hf : proIsomorphisms ℕᵒᵖ C f) :
    IsIso (towerLimOneMap f) := by
  rw [proIsomorphisms_iff] at hf
  have := isIso_towerLimOneMap_factorThruImage f hf.1
  have := isIso_towerLimOneMap_image_ι f hf.2
  rw [← image.fac f, towerLimOneMap_comp]
  infer_instance

end CategoryTheory.Functor
