/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.TensorKer

/-!
# Kernels under extension of scalars

A linear map into a projective module with projective cokernel has a complemented kernel.
Combined with the kernel equality for a map with flat cokernel, this shows that arbitrary
extension of scalars preserves its kernel
(`ModuleCat.isIso_kernelComparison_extendScalars_of_projective_quotient`).

Up to isomorphism, the comparison map of extension of scalars along `R → S` on the kernel of
`d : M ⟶ N` is the base change map on kernels `S ⊗[R] ker d → ker (S ⊗ d)`
(`LinearMap.tensorKer`), so it is an epimorphism exactly when that map is surjective
(`ModuleCat.epi_kernelComparison_extendScalars_iff`).

The identification of the extension of scalars of `M` with `S ⊗[R] M` carries the kernel of the
extension of scalars of `d` onto the kernel of `S ⊗ d` (`ModuleCat.map_ker_extendScalars_map`), and
exactness of a sequence of extensions of scalars is exactness of the sequence of base changes
(`ModuleCat.exact_extendScalars_map_iff`).
-/

public section

open CategoryTheory Limits TensorProduct

universe u v w

namespace ModuleCat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {M N : ModuleCat.{w} R}

/-- `ModuleCat.extendScalarsAlgebraMapIso` carries the kernel of the extension of scalars of `d`
onto the kernel of the base change `S ⊗[R] d`. -/
theorem map_ker_extendScalars_map (d : M ⟶ N) :
    (LinearMap.ker ((extendScalars (algebraMap R S)).map d).hom).map
      ((extendScalarsAlgebraMapIso (S := S) M).toLinearEquiv : _ →ₗ[S] S ⊗[R] M) =
        LinearMap.ker (d.hom.baseChange S) :=
  LinearMap.map_ker_eq_ker_of_comp_eq _
    (extendScalarsAlgebraMapIso (S := S) M).toLinearEquiv.surjective
    (extendScalarsAlgebraMapIso (S := S) N).toLinearEquiv.injective
    (LinearMap.ext (baseChange_extendScalarsAlgebraMapIso_hom_apply d))

/-- The extensions of scalars of two morphisms form an exact sequence if and only if their base
changes to `S` do. -/
theorem exact_extendScalars_map_iff {P : ModuleCat.{w} R} (f : M ⟶ N) (g : N ⟶ P) :
    Function.Exact ((extendScalars (algebraMap R S)).map f).hom
        ((extendScalars (algebraMap R S)).map g).hom ↔
      Function.Exact (f.hom.baseChange S) (g.hom.baseChange S) :=
  (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := (extendScalarsAlgebraMapIso (S := S) M).toLinearEquiv)
    (e₂ := (extendScalarsAlgebraMapIso (S := S) N).toLinearEquiv)
    (e₃ := (extendScalarsAlgebraMapIso (S := S) P).toLinearEquiv)
    (LinearMap.ext (baseChange_extendScalarsAlgebraMapIso_hom_apply f))
    (LinearMap.ext (baseChange_extendScalarsAlgebraMapIso_hom_apply g))).symm

/-- The comparison map of extension of scalars along `R → S` on the kernel of `d` is, as an arrow,
the base change map on kernels `S ⊗[R] ker d → ker (S ⊗ d)` (`LinearMap.tensorKer`). Its source
component is `ModuleCat.kernelIsoKer` followed by `ModuleCat.extendScalarsAlgebraMapIso`
(`ModuleCat.kernelComparisonExtendScalarsArrowIso_hom_left`), and its target component is
compatible with the inclusions of the kernels
(`ModuleCat.kernelComparisonExtendScalarsArrowIso_hom_right_comp_subtype`). -/
noncomputable def kernelComparisonExtendScalarsArrowIso (d : M ⟶ N) :
    Arrow.mk (kernelComparison d (extendScalars (algebraMap R S))) ≅
      Arrow.mk (ofHom (X := S ⊗[R] LinearMap.ker d.hom)
        (Y := LinearMap.ker (AlgebraTensorModule.lTensor S S d.hom)) (d.hom.tensorKer S S)) := by
  let F := extendScalars (algebraMap R S)
  let eM := extendScalarsAlgebraMapIso (S := S) M
  let d' := ofHom (AlgebraTensorModule.lTensor S S d.hom)
  let eK := F.mapIso (kernelIsoKer d) ≪≫ extendScalarsAlgebraMapIso (of R (LinearMap.ker d.hom))
  -- `S ⊗ d` is `LinearMap.baseChange`, so this is the naturality of `extendScalarsAlgebraMapIso`.
  have hcomm : F.map d ≫ (extendScalarsAlgebraMapIso N).hom = eM.hom ≫ d' :=
    extendScalarsAlgebraMapIso_hom_naturality d
  let eK' := kernel.mapIso (F.map d) d' eM (extendScalarsAlgebraMapIso N) hcomm ≪≫ kernelIsoKer d'
  have h' : eK'.hom ≫ ofHom d'.hom.ker.subtype = kernel.ι (F.map d) ≫ eM.hom := by
    rw [Iso.trans_hom, Category.assoc, kernelIsoKer_hom_ker_subtype, kernel.mapIso_hom]
    exact kernel.lift_ι _ _ _
  have : Mono (ofHom d'.hom.ker.subtype) := (mono_iff_injective _).2 Subtype.val_injective
  -- Both sides agree after the inclusion of `ker (S ⊗ d)` into `S ⊗[R] M`, where each is the base
  -- change of the inclusion of `ker d`.
  have hsq : kernelComparison d F ≫ eK'.hom = eK.hom ≫ ofHom (d.hom.tensorKer S S) := by
    rw [← Iso.inv_comp_eq]
    refine (cancel_mono (ofHom d'.hom.ker.subtype)).1 ?_
    simp only [eK, eM, Category.assoc, h', kernelComparison_comp_ι_assoc, Iso.trans_inv,
      Functor.mapIso_inv, ← F.map_comp_assoc, kernelIsoKer_inv_kernel_ι]
    rw [extendScalarsAlgebraMapIso_hom_naturality, Iso.inv_hom_id_assoc]
    exact hom_ext (LinearMap.ext fun x ↦ (LinearMap.tensorKer_coe S S d.hom x).symm)
  exact Arrow.isoMk eK eK' hsq.symm

@[simp]
lemma kernelComparisonExtendScalarsArrowIso_hom_left (d : M ⟶ N) :
    (kernelComparisonExtendScalarsArrowIso (S := S) d).hom.left =
      (extendScalars (algebraMap R S)).map (kernelIsoKer d).hom ≫
        (extendScalarsAlgebraMapIso (of R (LinearMap.ker d.hom))).hom := by
  simp [kernelComparisonExtendScalarsArrowIso]

@[simp]
lemma kernelComparisonExtendScalarsArrowIso_inv_left (d : M ⟶ N) :
    (kernelComparisonExtendScalarsArrowIso (S := S) d).inv.left =
      (extendScalarsAlgebraMapIso (of R (LinearMap.ker d.hom))).inv ≫
        (extendScalars (algebraMap R S)).map (kernelIsoKer d).inv := by
  simp [kernelComparisonExtendScalarsArrowIso]

/-- The target component of `ModuleCat.kernelComparisonExtendScalarsArrowIso`, followed by the
inclusion of `ker (S ⊗ d)` into `S ⊗[R] M`, is the inclusion of the kernel of the extension of
scalars of `d` followed by `ModuleCat.extendScalarsAlgebraMapIso`. -/
@[reassoc (attr := simp)]
lemma kernelComparisonExtendScalarsArrowIso_hom_right_comp_subtype (d : M ⟶ N) :
    (kernelComparisonExtendScalarsArrowIso (S := S) d).hom.right ≫
        ofHom (LinearMap.ker (AlgebraTensorModule.lTensor S S d.hom)).subtype =
      kernel.ι ((extendScalars (algebraMap R S)).map d) ≫ (extendScalarsAlgebraMapIso M).hom := by
  simp only [kernelComparisonExtendScalarsArrowIso, Arrow.isoMk_hom_right, Iso.trans_hom,
    Category.assoc]
  rw [kernelIsoKer_hom_ker_subtype]
  exact kernel.lift_ι _ _ _

/-- The inverse of the target component of `ModuleCat.kernelComparisonExtendScalarsArrowIso`,
followed by the inclusion of the kernel of the extension of scalars of `d`, is the inclusion of
`ker (S ⊗ d)` into `S ⊗[R] M` followed by the inverse of `ModuleCat.extendScalarsAlgebraMapIso`. -/
@[reassoc (attr := simp)]
lemma kernelComparisonExtendScalarsArrowIso_inv_right_comp_ι (d : M ⟶ N) :
    (kernelComparisonExtendScalarsArrowIso (S := S) d).inv.right ≫
        kernel.ι ((extendScalars (algebraMap R S)).map d) =
      ofHom (LinearMap.ker (AlgebraTensorModule.lTensor S S d.hom)).subtype ≫
        (extendScalarsAlgebraMapIso M).inv := by
  rw [← cancel_epi (kernelComparisonExtendScalarsArrowIso (S := S) d).hom.right]
  simp [← Arrow.comp_right_assoc]

/-- Extension of scalars along `R → S` preserves the kernel of `d` up to an epimorphism exactly
when the base change map on kernels `S ⊗[R] ker d → ker (S ⊗ d)` is surjective. -/
lemma epi_kernelComparison_extendScalars_iff (d : M ⟶ N) :
    Epi (kernelComparison d (extendScalars (algebraMap R S))) ↔
      Function.Surjective (d.hom.tensorKer S S) := by
  rw [← MorphismProperty.epimorphisms.iff, (MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      (kernelComparisonExtendScalarsArrowIso d),
    MorphismProperty.epimorphisms.iff, epi_iff_surjective]
  -- The underlying function of `ofHom f` is that of `f`.
  simp only [hom_ofHom]

/-- Extension of scalars preserves the kernel of a linear map into a projective module with
projective cokernel. -/
lemma isIso_kernelComparison_extendScalars_of_projective_quotient (d : M ⟶ N)
    [Module.Projective R N] [Module.Projective R (N ⧸ d.hom.range)] :
    IsIso (kernelComparison d (extendScalars (algebraMap R S))) := by
  have hk : Function.Injective (d.hom.ker.subtype.lTensor S) := by
    rw [← LinearMap.baseChange_eq_lTensor]
    exact d.hom.ker.baseChange_subtype_injective_of_isComplemented
      d.hom.isComplemented_ker_of_projective_quotient
  have hc : Function.Bijective (d.hom.tensorKer S S) :=
    ⟨(LinearMap.injective_tensorKer_iff S S d.hom).2 hk,
      LinearMap.surjective_tensorKer_of_flat S S d.hom⟩
  rw [← MorphismProperty.isomorphisms.iff, (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (kernelComparisonExtendScalarsArrowIso d),
    MorphismProperty.isomorphisms.iff, ConcreteCategory.isIso_iff_bijective]
  -- The underlying function of `ofHom f` is that of `f`.
  simpa only [hom_ofHom] using hc

end ModuleCat
