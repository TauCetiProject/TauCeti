/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Affine

/-!
# The coordinate ring of the kernel of a finite homomorphism

Let `f : G ⟶ H` be a finite homomorphism of group schemes over `Spec R`. Its kernel is finite over
`Spec R` (`TauCeti.GroupScheme.isFinite_kernel_hom`), hence affine, and its coordinate ring
`Γ(ker f, ⊤)` is a finite `R`-algebra, flat when `f` is flat. This ring represents the kernel of
`f` on points with values in `R`-algebras: for every `R`-algebra `C`, the `R`-algebra
homomorphisms `Γ(ker f, ⊤) →ₐ[R] C` are the points of `G` with values in `Spec C` killed by `f`.

The `R`-algebra structure on `Γ(ker f, ⊤)` is an instance argument together with the hypothesis
`hf` that it is the map of global sections of the structure morphism, as in
`AlgebraicGeometry.Scheme.Hom.moduleFinite_appTop`.

## Main declarations

* `TauCeti.GroupScheme.isAffine_kernel_left`: the kernel of a finite homomorphism over an affine
  base is affine.
* `TauCeti.GroupScheme.moduleFinite_kernel` and `TauCeti.GroupScheme.moduleFlat_kernel`: its
  coordinate ring is a finite `R`-algebra, flat when the homomorphism is flat.
* `TauCeti.GroupScheme.kernelAlgHomEquiv`: the `R`-algebra homomorphisms from the coordinate ring
  of the kernel to `C` are the points of `G` with values in `Spec C` killed by `f`.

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

variable {R : Type u} [CommRing R] {G H : Grp (Over (Spec (.of R)))} (f : G ⟶ H)
  [IsFinite f.hom.hom.left]

/-- The kernel of a finite homomorphism of group schemes over an affine base is affine. -/
instance isAffine_kernel_left : IsAffine (kernel f).X.left :=
  isAffine_of_isAffineHom (kernel f).X.hom

variable [Algebra R Γ((kernel f).X.left, ⊤)]
  (hf : algebraMap R Γ((kernel f).X.left, ⊤) =
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (kernel f).X.hom.appTop).hom)
include hf

/-- The coordinate ring of the kernel of a finite homomorphism of group schemes over `Spec R` is
a finite `R`-algebra. -/
theorem moduleFinite_kernel : Module.Finite R Γ((kernel f).X.left, ⊤) :=
  (kernel f).X.hom.moduleFinite_appTop hf

/-- The coordinate ring of the kernel of a finite flat homomorphism of group schemes over
`Spec R` is a flat `R`-algebra. -/
theorem moduleFlat_kernel [Flat f.hom.hom.left] : Module.Flat R Γ((kernel f).X.left, ⊤) :=
  (kernel f).X.hom.moduleFlat_appTop hf

/-- **The kernel of a finite homomorphism over `Spec R` represents the kernel on points.** For an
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
      ((kernel f).X.hom.specPointsEquivAlgHom hf C).symm φ ≫ (kernel.ι f).hom.hom :=
  -- `kernelPointsMulEquiv` sends a point of the kernel to its composite with the inclusion
  coe_kernelPointsMulEquiv_apply f _ _

end TauCeti.GroupScheme
