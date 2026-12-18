/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Kernels commute with products

In a category with zero morphisms, let `f i : X i ⟶ Y i` be a family of morphisms with kernels
`c i`, and let `g : ∏ X ⟶ ∏ Y` be the morphism between products induced by the `f i`. A kernel of
`g` is then a product of the kernels `c i`, with projections induced by the product projections
(`TauCeti.isLimitFanMkKernelFork`). No product or kernel is assumed to exist in the category: all
the relevant fans and forks are given, and the products may be indexed by a type of any size.

The relative cochains of a pair are the kernel of the restriction from the cochains of the ambient
space to those of the subspace, so this is how additivity passes from absolute to relative
cochains. It is dual to `TauCeti.isColimitCofanMkCokernelCofork`, by which cokernels commute with
coproducts.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {X Y : ι → C}
  {f : ∀ i, X i ⟶ Y i} {c : ∀ i, KernelFork (f i)} (hc : ∀ i, IsLimit (c i))
  {cX : Fan X} (hX : IsLimit cX) {cY : Fan Y} (hY : IsLimit cY) {g : cX.pt ⟶ cY.pt}
  (hg : ∀ i, g ≫ cY.proj i = cX.proj i ≫ f i) {c' : KernelFork g} (hc' : IsLimit c')
  (φ : ∀ i, c'.pt ⟶ (c i).pt) (hφ : ∀ i, φ i ≫ (c i).ι = c'.ι ≫ cX.proj i)

include hY hg in
private lemma fanLift_comp_eq_zero (s : Fan fun i ↦ (c i).pt) :
    Fan.IsLimit.lift hX (fun i ↦ s.proj i ≫ (c i).ι) ≫ g = 0 :=
  Fan.IsLimit.hom_ext hY _ _ fun i ↦ by
    rw [Category.assoc, hg i, Fan.IsLimit.fac_assoc, Category.assoc, KernelFork.condition,
      comp_zero, zero_comp]

include hX hg hφ in
/-- **Kernels commute with products.**  Let `f i : X i ⟶ Y i` be a family of morphisms with
kernels `c i`, and let `g : ∏ X ⟶ ∏ Y` be the morphism between products induced by the `f i`.
Then a kernel `c'` of `g` is the product of the kernels `c i`, with projections the maps
`φ i : c'.pt ⟶ (c i).pt` induced by the product projections `∏ X ⟶ X i`. -/
def isLimitFanMkKernelFork : IsLimit (Fan.mk c'.pt φ) :=
  Fan.IsLimit.mk _
    (fun s ↦ hc'.lift (KernelFork.ofι _ (fanLift_comp_eq_zero hX hY hg s)))
    (fun s i ↦ Fork.IsLimit.hom_ext (hc i) <| by
      rw [fan_mk_proj, Category.assoc, hφ i, Fork.IsLimit.lift_ι_assoc, Fork.ι_ofι,
        Fan.IsLimit.fac])
    (fun s m hm ↦ Fork.IsLimit.hom_ext hc' <| Fan.IsLimit.hom_ext hX _ _ fun i ↦ by
      rw [Category.assoc, Category.assoc, Fork.IsLimit.lift_ι_assoc, Fork.ι_ofι, Fan.IsLimit.fac,
        ← hφ i, ← hm, fan_mk_proj, Category.assoc])

end TauCeti
