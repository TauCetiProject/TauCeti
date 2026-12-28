/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction

import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Short complexes in abelian categories

For a short complex `S = (X₁ ⟶ X₂ ⟶ X₃)` in an abelian category, the cokernel of the canonical
inclusion `S.abelianImageToKernel : Abelian.image S.f ⟶ kernel S.g` identifies with `S.homology`
(`CategoryTheory.ShortComplex.cokernelAbelianImageToKernelIsoHomology`).

Combining the two resulting short exact sequences `0 ⟶ ker g ⟶ X₂ ⟶ coim g ⟶ 0` and
`0 ⟶ im f ⟶ ker g ⟶ coker (im f ⟶ ker g) ⟶ 0`, any function `v : C → G` into an abelian group
that is additive on short exact sequences in a class `P` containing zero and closed under kernels
and cokernels satisfies the short-complex rank--nullity identity
`v S.X₂ = v S.homology + v (Abelian.image S.f) + v (Abelian.image S.g)`
(`CategoryTheory.ShortComplex.additive_X₂_eq_homology_add_image_add_image`). If `S` is exact, the
homology term vanishes (`CategoryTheory.ShortComplex.Exact.additive_X₂_eq_image_add_image`).

The kernel of a morphism `v : L₁ ⟶ L₂` from a short exact sequence to a left exact one, computed
componentwise, is short exact if `v` is an epimorphism on first terms
(`CategoryTheory.ShortComplex.ShortExact.of_isLimit_kernelFork`). This is the dual of
`CategoryTheory.ShortComplex.ShortExact.of_isColimit_cokernelCofork`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cokernel of the canonical monomorphism `S.abelianImageToKernel : Abelian.image S.f ⟶
kernel S.g` is isomorphic to `S.homology`. -/
noncomputable def cokernelAbelianImageToKernelIsoHomology (S : ShortComplex C) :
    cokernel S.abelianImageToKernel ≅ S.homology := by
  have hfac :
      kernel.lift S.g S.f S.zero = Abelian.factorThruImage S.f ≫ S.abelianImageToKernel := by
    rw [← cancel_mono (kernel.ι S.g), kernel.lift_ι, Category.assoc,
      S.abelianImageToKernel_comp_kernel_ι, Abelian.image.fac]
  exact (cokernelEpiComp S.abelianImageToKernel (Abelian.factorThruImage S.f)).symm ≪≫
    cokernelIsoOfEq hfac.symm ≪≫ S.homologyIsoCokernelLift.symm

/-- The canonical projection `kernel S.g ⟶ cokernel S.abelianImageToKernel` followed by
`S.cokernelAbelianImageToKernelIsoHomology.hom` is the projection `kernel S.g ⟶ S.homology`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_comp_cokernelAbelianImageToKernelIsoHomology_hom (S : ShortComplex C) :
    cokernel.π S.abelianImageToKernel ≫ S.cokernelAbelianImageToKernelIsoHomology.hom =
      S.liftCycles (kernel.ι S.g) (kernel.condition S.g) ≫ S.homologyπ := by
  dsimp [cokernelAbelianImageToKernelIsoHomology]
  simp only [cokernelEpiComp_inv, cokernel.π_desc_assoc, π_comp_cokernelIsoOfEq_hom_assoc]
  let h := LeftHomologyData.ofHasKernelOfHasCokernel S
  have h₁ : h.π ≫ h.homologyIso.inv = h.cyclesIso.inv ≫ S.homologyπ := h.π_comp_homologyIso_inv
  have h₂ : h.cyclesIso.inv = S.liftCycles h.i h.wi := by
    rw [← cancel_mono S.iCycles, h.cyclesIso_inv_comp_iCycles, S.liftCycles_i]
  rw [h₂] at h₁
  exact h₁

/-- The homology projection `S.homologyπ` followed by
`S.cokernelAbelianImageToKernelIsoHomology.inv` factors through the cokernel projection
`kernel S.g ⟶ cokernel S.abelianImageToKernel`. -/
@[reassoc (attr := simp)]
lemma homologyπ_comp_cokernelAbelianImageToKernelIsoHomology_inv (S : ShortComplex C) :
    S.homologyπ ≫ S.cokernelAbelianImageToKernelIsoHomology.inv =
      kernel.lift S.g S.iCycles S.iCycles_g ≫ cokernel.π S.abelianImageToKernel := by
  rw [Iso.comp_inv_eq, Category.assoc,
    cokernel_π_comp_cokernelAbelianImageToKernelIsoHomology_hom,
    ← S.cyclesIsoKernel_hom, ← S.cyclesIsoKernel_inv,
    S.cyclesIsoKernel.hom_inv_id_assoc]

/-- **Short-complex rank--nullity identity for an additive function on a kernel/cokernel-closed
class.** For a short complex `S = (X₁ ⟶ X₂ ⟶ X₃)` whose terms lie in a class `P` containing zero
and closed under kernels and cokernels, any function `v` additive on short exact sequences in `P`
satisfies `v X₂ = v (H S) + v (im f) + v (im g)`. -/
theorem additive_X₂_eq_homology_add_image_add_image (S : ShortComplex C) (P : ObjectProperty C)
    [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {G : Type*} [AddCommGroup G] (v : C → G) (hv : P.IsAdditiveOn v)
    (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) :
    v S.X₂ = v S.homology + v (Abelian.image S.f) + v (Abelian.image S.g) := by
  have hK : P (kernel S.g) := P.prop_kernel S.g h₂ h₃
  have hImF : P (Abelian.image S.f) :=
    P.prop_kernel (cokernel.π S.f) h₂ (P.prop_cokernel S.f h₁ h₂)
  have hCoimG : P (Abelian.coimage S.g) := P.prop_cokernel (kernel.ι S.g) hK h₂
  have hCok : P (cokernel S.abelianImageToKernel) :=
    P.prop_cokernel S.abelianImageToKernel hImF hK
  -- Short exact sequence `0 ⟶ ker g ⟶ X₂ ⟶ coim g ⟶ 0`.
  have h₁' : v S.X₂ = v (kernel S.g) + v (Abelian.coimage S.g) :=
    hv.map_shortExact (TauCeti.cokernelSequence_shortExact (kernel.ι S.g)) hK h₂ hCoimG
  -- Short exact sequence `0 ⟶ im f ⟶ ker g ⟶ coker(im f ⟶ ker g) ⟶ 0`.
  have h₂' : v (kernel S.g) = v (Abelian.image S.f) + v (cokernel S.abelianImageToKernel) :=
    hv.map_shortExact (TauCeti.cokernelSequence_shortExact S.abelianImageToKernel) hImF hK hCok
  rw [h₁', h₂', hv.eq_of_iso (Abelian.coimageIsoImage S.g) hCoimG,
    hv.eq_of_iso S.cokernelAbelianImageToKernelIsoHomology hCok]
  abel

/-- For an exact short complex `X₁ ⟶ X₂ ⟶ X₃` whose terms lie in a class `P` containing zero and
closed under kernels and cokernels, any function `v` additive on short exact sequences in `P`
satisfies `v X₂ = v (im f) + v (im g)`. -/
theorem Exact.additive_X₂_eq_image_add_image {S : ShortComplex C} (hS : S.Exact)
    {P : ObjectProperty C} [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
    {G : Type*} [AddCommGroup G] {v : C → G} (hv : P.IsAdditiveOn v)
    (h₁ : P S.X₁) (h₂ : P S.X₂) (h₃ : P S.X₃) :
    v S.X₂ = v (Abelian.image S.f) + v (Abelian.image S.g) := by
  rw [S.additive_X₂_eq_homology_add_image_add_image P v hv h₁ h₂ h₃,
    hv.eq_zero_of_isZero (S.exact_iff_isZero_homology.mp hS), zero_add]

/-- **The kernel of a morphism from a short exact sequence.** Let `v : L₁ ⟶ L₂` be a morphism from a
short exact sequence `L₁` to an exact sequence `L₂` whose first map is a monomorphism, and suppose
that the first component of `v` is an epimorphism. If the components of `i : L₀ ⟶ L₁` are kernels
of the components of `v`, then `L₀` is short exact. This is the snake lemma in the case where the
cokernel of the first component, and hence the connecting morphism, vanishes. -/
lemma ShortExact.of_isLimit_kernelFork {L₀ L₁ L₂ : ShortComplex C} (h₁ : L₁.ShortExact)
    (h₂ : L₂.Exact) [Mono L₂.f] (v : L₁ ⟶ L₂) [Epi v.τ₁] (i : L₀ ⟶ L₁)
    {w₁ : i.τ₁ ≫ v.τ₁ = 0} {w₂ : i.τ₂ ≫ v.τ₂ = 0} {w₃ : i.τ₃ ≫ v.τ₃ = 0}
    (hi₁ : IsLimit (KernelFork.ofι _ w₁)) (hi₂ : IsLimit (KernelFork.ofι _ w₂))
    (hi₃ : IsLimit (KernelFork.ofι _ w₃)) : L₀.ShortExact := by
  have := h₁.mono_f
  have w : i ≫ v = 0 := hom_ext _ _ w₁ w₂ w₃
  let S : SnakeInput C :=
    { L₀ := L₀
      L₁ := L₁
      L₂ := L₂
      L₃ := cokernel v
      v₀₁ := i
      v₁₂ := v
      v₂₃ := cokernel.π v
      h₀ := isLimitOfIsLimitπ _ ((KernelFork.isLimitMapConeEquiv _ π₁).symm hi₁)
        ((KernelFork.isLimitMapConeEquiv _ π₂).symm hi₂)
        ((KernelFork.isLimitMapConeEquiv _ π₃).symm hi₃)
      h₃ := cokernelIsCokernel v
      L₁_exact := h₁.exact
      epi_L₁_g := h₁.epi_g
      L₂_exact := h₂
      mono_L₂_f := inferInstance }
  have hδ : S.δ = 0 := (CokernelCofork.IsColimit.isZero_of_epi S.h₃τ₁).eq_of_tgt _ _
  exact ShortExact.mk' S.L₀_exact S.mono_L₀_f (S.L₁'_exact.epi_f hδ)

end CategoryTheory.ShortComplex
