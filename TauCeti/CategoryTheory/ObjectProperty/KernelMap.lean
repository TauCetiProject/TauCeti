/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# Morphisms of kernels in a full subcategory

Let `P` be a property of objects. We consider morphisms whose kernels satisfy `P`, and the morphisms
which are induced between these kernels, as morphisms of the full subcategory on `P`.

## Main definitions

* `CategoryTheory.ObjectProperty.kernelMap`: the morphism of kernels induced by a morphism between
  the sources.

## Main results

* `CategoryTheory.ObjectProperty.prop_kernel_of_mono_comp`: if `P` is closed under subobjects and
  holds for the kernel of `k`, then it holds for the kernel of `i ≫ k`, for `i` a monomorphism.
* `CategoryTheory.ObjectProperty.mono_kernelMap`, `CategoryTheory.ObjectProperty.epi_kernelMap`:
  monomorphisms, and epimorphisms over a fixed target, induce such morphisms of kernels.
* `CategoryTheory.ObjectProperty.isPullback_kernelMap`: a pullback square of kernels.
* `CategoryTheory.ObjectProperty.isIso_kernelMap_pullback`: the restriction of `h` to the preimage
  of a subobject has the same kernel as `h`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] {P : ObjectProperty C}

section HasZeroMorphisms

variable [HasZeroMorphisms C]

variable (P) in
/-- If `P` is closed under subobjects and holds for the kernel of `k`, then it holds for the kernel
of the restriction `z = i ≫ k` of `k` along a monomorphism `i`. -/
theorem prop_kernel_of_mono_comp [P.IsClosedUnderSubobjects] {M Y N : C} {k : Y ⟶ N} [HasKernel k]
    (hk : P (kernel k)) (i : M ⟶ Y) [Mono i] {z : M ⟶ N} [HasKernel z] (w : i ≫ k = z) :
    P (kernel z) :=
  P.prop_of_mono (kernel.map z k i (𝟙 N) (by simp [w])) hk

variable {X Y Z N₁ N₂ N₃ : C} {h : X ⟶ N₁} {k : Y ⟶ N₂} {l : Z ⟶ N₃} [HasKernel h] [HasKernel k]
  [HasKernel l]

/-- Let `h : X ⟶ N₁` and `k : Y ⟶ N₂` have kernels in `P`. A morphism `f : X ⟶ Y` which carries the
kernel of `h` into that of `k` induces a morphism of the full subcategory on `P`. -/
noncomputable def kernelMap (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) :
    (⟨kernel h, hh⟩ : P.FullSubcategory) ⟶ ⟨kernel k, hk⟩ :=
  P.homMk (kernel.lift k (kernel.ι h ≫ f) (by rw [Category.assoc, w]))

/-- The morphism of kernels is the restriction of the given morphism. -/
@[reassoc (attr := simp)]
theorem kernelMap_hom_ι (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) :
    (kernelMap hh hk f w).hom ≫ kernel.ι k = kernel.ι h ≫ f :=
  kernel.lift_ι _ _ _

/-- Morphisms to a kernel, in the full subcategory on `P`, agree when they do so after the inclusion
of the kernel. -/
theorem hom_kernel_ext {K : P.FullSubcategory} {hk : P (kernel k)}
    {a b : K ⟶ ⟨kernel k, hk⟩} (h : a.hom ≫ kernel.ι k = b.hom ≫ kernel.ι k) : a = b :=
  ObjectProperty.hom_ext _ ((cancel_mono (kernel.ι k)).1 h)

/-- The identity induces the identity of the kernel. -/
@[simp]
theorem kernelMap_id (hh : P (kernel h)) :
    kernelMap hh hh (𝟙 X) (by simp) = 𝟙 _ :=
  hom_kernel_ext (by simp)

/-- Morphisms of kernels compose. -/
@[reassoc (attr := simp)]
theorem kernelMap_comp (hh : P (kernel h)) (hk : P (kernel k)) (hl : P (kernel l)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) (g : Y ⟶ Z) (w' : kernel.ι k ≫ g ≫ l = 0) :
    kernelMap hh hk f w ≫ kernelMap hk hl g w' = kernelMap hh hl (f ≫ g)
      (by rw [Category.assoc, ← kernelMap_hom_ι_assoc hh hk f w, w', comp_zero]) :=
  hom_kernel_ext (by simp)

/-- A monomorphism induces a monomorphism of kernels. -/
instance mono_kernelMap (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    (w : kernel.ι h ≫ f ≫ k = 0) [Mono f] : Mono (kernelMap hh hk f w) where
  right_cancellation a b hab := hom_kernel_ext <| (cancel_mono f).1 <| by
    simpa using congr($(hab).hom ≫ kernel.ι k)

/-- The kernels of the morphisms out of the corners of a pullback square form a pullback square, if
the kernel at the upper left corner consists of what the two projections carry to the other
kernels. -/
theorem isPullback_kernelMap {Q N₄ : C} {q : Q ⟶ N₄} [HasKernel q] {a : Q ⟶ X} {b : Q ⟶ Y}
    {i : X ⟶ Z} {p : Y ⟶ Z} (sq : IsPullback a b i p) (hq : P (kernel q)) (hh : P (kernel h))
    (hk : P (kernel k)) (hl : P (kernel l)) (wa : kernel.ι q ≫ a ≫ h = 0)
    (wb : kernel.ι q ≫ b ≫ k = 0) (wi : kernel.ι h ≫ i ≫ l = 0) (wp : kernel.ι k ≫ p ≫ l = 0)
    (H : ∀ ⦃T : C⦄ (t : T ⟶ Q), t ≫ a ≫ h = 0 → t ≫ b ≫ k = 0 → t ≫ q = 0) :
    IsPullback (kernelMap hq hh a wa) (kernelMap hq hk b wb) (kernelMap hh hl i wi)
      (kernelMap hk hl p wp) := by
  have w {T : P.FullSubcategory} {s : T ⟶ ⟨kernel h, hh⟩} {t : T ⟶ ⟨kernel k, hk⟩}
      (hst : s ≫ kernelMap hh hl i wi = t ≫ kernelMap hk hl p wp) :
      (s.hom ≫ kernel.ι h) ≫ i = (t.hom ≫ kernel.ι k) ≫ p := by
    simpa using congr($(hst).hom ≫ kernel.ι l)
  refine ⟨⟨by simp [sq.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ P.homMk (kernel.lift q (sq.lift _ _ (w s.condition)) (H _ (by simp) (by simp))))
    (fun s ↦ hom_kernel_ext (by simp)) (fun s ↦ hom_kernel_ext (by simp))
    fun s m h₁ h₂ ↦ hom_kernel_ext (sq.hom_ext ?_ ?_)⟩⟩
  · simpa using congr($(h₁).hom ≫ kernel.ι h)
  · simpa using congr($(h₂).hom ≫ kernel.ι k)

/-- Let `L` be the preimage in `X` of a subobject `J` of `N₁`. The kernel of `L ⟶ N₁` is that of
`X ⟶ N₁`. -/
theorem isIso_kernelMap_pullback [HasPullbacks C] (hh : P (kernel h)) (J : Subobject N₁)
    [HasKernel (((Subobject.pullback h).obj J).arrow ≫ h)]
    (hL : P (kernel (((Subobject.pullback h).obj J).arrow ≫ h))) :
    IsIso (kernelMap hL hh ((Subobject.pullback h).obj J).arrow (kernel.condition _)) := by
  have w : (0 : kernel h ⟶ J) ≫ J.arrow = kernel.ι h ≫ h := by simp
  let s : (⟨kernel h, hh⟩ : P.FullSubcategory) ⟶ ⟨_, hL⟩ :=
    P.homMk (kernel.lift _ ((Subobject.isPullback h J).lift 0 (kernel.ι h) w) (by simp))
  have : IsSplitEpi (kernelMap hL hh ((Subobject.pullback h).obj J).arrow (kernel.condition _)) :=
    ⟨⟨s, hom_kernel_ext (by simp [s])⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end HasZeroMorphisms

section Abelian

variable [Abelian C] {X Y N : C} {h : X ⟶ N} {k : Y ⟶ N}

/-- The kernel of `f ≫ k` is the preimage of the kernel of `k`, so an epimorphism `f` induces an
epimorphism from the first kernel to the second. -/
theorem epi_kernelMap (hh : P (kernel h)) (hk : P (kernel k)) (f : X ⟶ Y)
    [Epi f] (w : f ≫ k = h) : Epi (kernelMap hh hk f (by rw [w, kernel.condition])) := by
  subst w
  have sq := IsPullback.of_isLimit_kernelFork_comp (hig := kernel.condition k)
    (hk := kernel.condition (f ≫ k)) (kernelIsKernel k) (kernelIsKernel (f ≫ k))
    (kernelMap_hom_ι hh hk f (kernel.condition _))
  exact P.ι.epi_of_epi_map (Abelian.epi_fst_of_isLimit _ _ sq.isLimit)

end Abelian

end CategoryTheory.ObjectProperty
