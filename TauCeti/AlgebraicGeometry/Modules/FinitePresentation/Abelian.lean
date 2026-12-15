/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.Subcategory
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images

/-!
# Finite presentation and ambient closure properties

On a locally Noetherian scheme, the kernel of a morphism from a quasi-coherent sheaf of finite
type to a quasi-coherent sheaf is finitely presented. No quasi-compactness or separation
assumption is needed.

This follows from `Scheme.Modules.isFinitePresentation_kernel_spec` by restriction to affine
opens and descent of finite presentation. It applies to ambient scheme modules independently
of the bundled category of finitely presented sheaves. This file proves
`Scheme.Modules.isFinitePresentation_kernel` and
`Scheme.Modules.isClosedUnderKernels_isFinitePresentation`. As a consequence, a property of
finitely presented modules satisfying two-out-of-three in short exact sequences, and holding for
the kernel and the cokernel of a morphism, holds for its source exactly when it holds for its
target (`Scheme.Modules.Hom.iff_of_kernel_of_cokernel`).

The public import `TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation` supplies
cokernel closure and, transitively through `Modules.Biprod`, zero and finite-product closure
on every scheme. Together with kernel closure on locally Noetherian schemes, the public imports
`TauCeti.CategoryTheory.ObjectProperty.Kernels` and `Mathlib.CategoryTheory.Abelian.Subcategory`
supply the generic instances for an abelian full subcategory whose inclusion preserves finite
limits and finite colimits.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.7.
* The Stacks Project, Section 30.9 (Tag 01XY), coherent sheaves on locally Noetherian schemes.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- On a locally Noetherian scheme the ambient kernel of a morphism from a quasi-coherent
sheaf of finite type to a quasi-coherent sheaf is finitely presented. -/
instance isFinitePresentation_kernel [IsLocallyNoetherian X] (f : M ⟶ N)
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] :
    (kernel f).IsFinitePresentation := by
  refine isFinitePresentation_of_isFinitePresentation_restrict (kernel f)
    (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X) fun U ↦ ?_
  let F := restrictFunctor U.val.ι
  let G := restrictFunctor U.property.isoSpec.inv
  have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  apply (isFinitePresentation_restrict_iff_of_isIso _ U.property.isoSpec.inv).mp
  exact (SheafOfModules.isFinitePresentation (Spec Γ(X, U.val)).ringCatSheaf).prop_of_iso
    (G.mapIso (PreservesKernel.iso F f) ≪≫ PreservesKernel.iso G (F.map f)).symm
    (isFinitePresentation_kernel_spec (G.map (F.map f)))

/-- Coherent sheaves on a locally Noetherian scheme are closed under ambient kernels. -/
instance isClosedUnderKernels_isFinitePresentation (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    have := hM
    have := hN
    exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      (limit.isoLimitCone ⟨k, hk⟩) (isFinitePresentation_kernel f)

/-- On a locally Noetherian scheme, let `P` be a property of `𝒪_X`-modules that passes from any
two terms of a short exact sequence of finitely presented modules to the third. If `P` holds for
the kernel and the cokernel of a morphism `φ : M ⟶ N` of finitely presented modules, then `P`
holds for `M` exactly when it holds for `N`. -/
theorem Hom.iff_of_kernel_of_cokernel [IsLocallyNoetherian X] (P : X.Modules → Prop)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsFinitePresentation → S.X₂.IsFinitePresentation → S.X₃.IsFinitePresentation →
        (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₁ → P S.X₃ → P S.X₂) ∧
          (P S.X₂ → P S.X₃ → P S.X₁))
    [M.IsFinitePresentation] [N.IsFinitePresentation] (φ : M ⟶ N)
    (hK : P (kernel φ)) (hC : P (cokernel φ)) : P M ↔ P N := by
  have : (image φ).IsFinitePresentation :=
    (isPseudoCoherent_of_isLocallyNoetherian (image φ)).isFinitePresentation
  -- `0 → ker φ → M → im φ → 0` and `0 → im φ → N → coker φ → 0` are short exact.
  have h₁ := hexact _ ((ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι φ) φ
    (kernel.condition φ)) (kernelIsKernel φ)).shortExact_factorThruImage) inferInstance
    inferInstance inferInstance
  have h₂ := hexact _ (ShortComplex.shortExact_image_ι_cokernel_π φ) inferInstance inferInstance
    inferInstance
  exact ⟨fun hM ↦ h₂.2.1 (h₁.1 hK hM) hC, fun hN ↦ h₁.2.1 hK (h₂.2.2 hN hC)⟩

end AlgebraicGeometry.Scheme.Modules
