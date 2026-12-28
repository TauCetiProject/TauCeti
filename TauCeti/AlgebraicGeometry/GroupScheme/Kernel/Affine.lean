/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Affine

/-!
# The coordinate ring of the kernel of an affine homomorphism

Let `f : G ⟶ H` be a homomorphism of group schemes over `Spec R` whose kernel is affine. This
holds when `f` is affine, for instance finite, or any homomorphism between affine group schemes:
the kernel of an affine homomorphism over any affine base is affine
(`TauCeti.GroupScheme.isAffine_kernel_left`). The coordinate ring `Γ(ker f, ⊤)` represents the
kernel of `f` on points with values in `R`-algebras: for every `R`-algebra `C`, the `R`-algebra
homomorphisms `Γ(ker f, ⊤) →ₐ[R] C` are the points of `G` with values in `Spec C` killed by `f`,
naturally in `C`. When `f` is finite, resp. flat, the coordinate ring is a finite, resp. flat,
`R`-module: `(kernel f).X.hom.moduleFinite_appTop hf`, resp.
`(kernel f).X.hom.moduleFlat_appTop hf`.

The `R`-algebra structure on `Γ(ker f, ⊤)` is an instance argument together with the hypothesis
`hf` that it is the map of global sections of the structure morphism, as in
`AlgebraicGeometry.Scheme.Hom.moduleFinite_appTop`.

## Main declarations

* `TauCeti.GroupScheme.isAffine_kernel_left`: the kernel of an affine homomorphism over an affine
  base is affine.
* `TauCeti.GroupScheme.kernelAlgHomEquiv`: the `R`-algebra homomorphisms from the coordinate ring
  of the kernel to `C` are the points of `G` with values in `Spec C` killed by `f`.
* `TauCeti.GroupScheme.coe_kernelAlgHomEquiv_apply`,
  `TauCeti.GroupScheme.kernelAlgHomEquiv_symm_apply` and
  `TauCeti.GroupScheme.coe_kernelAlgHomEquiv_comp_left`: the two directions of
  `kernelAlgHomEquiv`, and its naturality in `C`.

## References

* The representability of the kernel by a finite `R`-algebra follows `exists_finite_kernel_ring`
  in `grh-compact/src/Lib/Shimura/AbelianScheme/KernelRing.lean` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.GroupScheme

open _root_.AlgebraicGeometry Limits MonObj

/-- The kernel of an affine homomorphism of group schemes over an affine base is affine. -/
instance isAffine_kernel_left {S : Scheme.{u}} [IsAffine S] {G H : Grp (Over S)} (f : G ⟶ H)
    [IsAffineHom f.hom.hom.left] : IsAffine (kernel f).X.left :=
  isAffine_of_isAffineHom (kernel f).X.hom

variable {R : Type u} [CommRing R] {G H : Grp (Over (Spec (.of R)))} (f : G ⟶ H)
  [IsAffine (kernel f).X.left] [Algebra R Γ((kernel f).X.left, ⊤)]
  (hf : algebraMap R Γ((kernel f).X.left, ⊤) =
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (kernel f).X.hom.appTop).hom)
include hf

/-- **An affine kernel over `Spec R` represents the kernel on points.** For an
`R`-algebra `C`, the `R`-algebra homomorphisms from the coordinate ring of the kernel of `f` to
`C` are the points of `G` with values in `Spec C` killed by `f`. -/
noncomputable def kernelAlgHomEquiv (C : Type u) [CommRing C] [Algebra R C] :
    (Γ((kernel f).X.left, ⊤) →ₐ[R] C) ≃
      (IsMonHom.monoidHom f.hom.hom (Over.mk (Spec.algebraMap R C))).ker :=
  ((kernel f).X.hom.specPointsEquivAlgHom hf C).symm.trans
    (kernelPointsMulEquiv f (Over.mk (Spec.algebraMap R C))).toEquiv

/-- The point of `G` attached to an `R`-algebra homomorphism `φ` from the coordinate ring of the
kernel to `C` is the point `Spec φ` of the kernel followed by the kernel inclusion. -/
@[simp]
theorem coe_kernelAlgHomEquiv_apply (C : Type u) [CommRing C] [Algebra R C]
    (φ : Γ((kernel f).X.left, ⊤) →ₐ[R] C) :
    (kernelAlgHomEquiv f hf C φ : Over.mk (Spec.algebraMap R C) ⟶ G.X) =
      ((kernel f).X.hom.specPointsEquivAlgHom hf C).symm φ ≫ (kernel.ι f).hom.hom := by
  rw [kernelAlgHomEquiv, Equiv.trans_apply]
  -- `e.toEquiv y` is `e y`, and `kernelPointsMulEquiv` composes with the kernel inclusion
  exact coe_kernelPointsMulEquiv_apply f _ _

/-- The `R`-algebra homomorphism attached to a point `x` of `G` killed by `f` is the one attached
to the corresponding point of the kernel. -/
theorem kernelAlgHomEquiv_symm_apply (C : Type u) [CommRing C] [Algebra R C]
    (x : (IsMonHom.monoidHom f.hom.hom (Over.mk (Spec.algebraMap R C))).ker) :
    (kernelAlgHomEquiv f hf C).symm x =
      (kernel f).X.hom.specPointsEquivAlgHom hf C ((kernelPointsMulEquiv f _).symm x) := by
  rw [kernelAlgHomEquiv, Equiv.symm_trans_apply, Equiv.symm_symm]
  -- `e.toEquiv.symm y` is `e.symm y` by definition of `MulEquiv.toEquiv`
  rfl

/-- **Naturality in the test algebra.** For `g : C →ₐ[R] D`, the point of `G` attached to `g ∘ φ`
is `Spec g` followed by the point attached to `φ`. -/
theorem coe_kernelAlgHomEquiv_comp_left {C D : Type u} [CommRing C] [Algebra R C] [CommRing D]
    [Algebra R D] (g : C →ₐ[R] D) (φ : Γ((kernel f).X.left, ⊤) →ₐ[R] C) :
    (kernelAlgHomEquiv f hf D (g.comp φ) : Over.mk (Spec.algebraMap R D) ⟶ G.X).left =
      Spec.map (CommRingCat.ofHom (g : C →+* D)) ≫
        (kernelAlgHomEquiv f hf C φ : Over.mk (Spec.algebraMap R C) ⟶ G.X).left := by
  rw [coe_kernelAlgHomEquiv_apply, coe_kernelAlgHomEquiv_apply, Over.comp_left, Over.comp_left,
    Scheme.Hom.specPointsEquivAlgHom_symm_comp_left, Category.assoc]

end TauCeti.GroupScheme
