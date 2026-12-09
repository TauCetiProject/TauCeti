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
-/

public section

open CategoryTheory Limits TensorProduct

universe u v w

namespace ModuleCat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {M N : ModuleCat.{w} R}

/-- Up to isomorphisms of its source and target, the comparison map of extension of scalars
along `R → S` on the kernel of `d` is the base change map on kernels
`S ⊗[R] ker d → ker (S ⊗ d)` (`LinearMap.tensorKer`). -/
private lemma exists_kernelComparison_extendScalars_eq (d : M ⟶ N) :
    ∃ (e₁ : (ModuleCat.extendScalars (algebraMap R S)).obj (kernel d) ≅
        ModuleCat.of S (S ⊗[R] d.hom.ker))
      (e₂ : kernel ((ModuleCat.extendScalars (algebraMap R S)).map d) ≅
        ModuleCat.of S (LinearMap.ker (AlgebraTensorModule.lTensor S S d.hom)))
      (c : ModuleCat.of S (S ⊗[R] d.hom.ker) ⟶
        ModuleCat.of S (LinearMap.ker (AlgebraTensorModule.lTensor S S d.hom))),
      c.hom = d.hom.tensorKer S S ∧
        kernelComparison d (ModuleCat.extendScalars (algebraMap R S)) = e₁.hom ≫ c ≫ e₂.inv := by
  let F := ModuleCat.extendScalars (algebraMap R S)
  let eM := ModuleCat.extendScalarsAlgebraMapIso (S := S) M
  let eN := ModuleCat.extendScalarsAlgebraMapIso (S := S) N
  let d' := ModuleCat.ofHom (AlgebraTensorModule.lTensor S S d.hom)
  let eK := F.mapIso (ModuleCat.kernelIsoKer d) ≪≫
    ModuleCat.extendScalarsAlgebraMapIso (S := S) (ModuleCat.of R d.hom.ker)
  have hcomm : F.map d ≫ eN.hom = eM.hom ≫ d' :=
    ModuleCat.extendScalarsAlgebraMapIso_hom_naturality d
  let eK' := kernel.mapIso (F.map d) d' eM eN hcomm ≪≫ ModuleCat.kernelIsoKer d'
  refine ⟨eK, eK', ModuleCat.ofHom (d.hom.tensorKer S S), rfl, ?_⟩
  have h' : eK'.hom ≫ ModuleCat.ofHom d'.hom.ker.subtype = kernel.ι (F.map d) ≫ eM.hom := by
    dsimp only [eK', Iso.trans_hom]
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.mapIso_hom]
    exact kernel.lift_ι _ _ _
  -- Both sides agree after the inclusion of `ker (S ⊗ d)` into `S ⊗[R] M`, where each is the base
  -- change of the inclusion of `ker d`.
  have hc : ((eK.inv ≫ kernelComparison d F) ≫ eK'.hom) ≫ ModuleCat.ofHom d'.hom.ker.subtype =
      ModuleCat.ofHom (d.hom.tensorKer S S) ≫ ModuleCat.ofHom d'.hom.ker.subtype := by
    simp only [eK, eM, Category.assoc, h', kernelComparison_comp_ι_assoc, Iso.trans_inv,
      Functor.mapIso_inv, ← F.map_comp_assoc, ModuleCat.kernelIsoKer_inv_kernel_ι]
    rw [ModuleCat.extendScalarsAlgebraMapIso_hom_naturality, Iso.inv_hom_id_assoc]
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (LinearMap.tensorKer_coe S S d.hom x).symm)
  have : Mono (ModuleCat.ofHom d'.hom.ker.subtype) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv]
  exact (cancel_mono _).1 hc

/-- Extension of scalars along `R → S` preserves the kernel of `d` up to an epimorphism exactly
when the base change map on kernels `S ⊗[R] ker d → ker (S ⊗ d)` is surjective. -/
lemma epi_kernelComparison_extendScalars_iff (d : M ⟶ N) :
    Epi (kernelComparison d (ModuleCat.extendScalars (algebraMap R S))) ↔
      Function.Surjective (d.hom.tensorKer S S) := by
  obtain ⟨e₁, e₂, c, hc, h⟩ := exists_kernelComparison_extendScalars_eq (S := S) d
  rw [h, epi_comp_iff_of_epi, epi_comp_iff_of_isIso, ModuleCat.epi_iff_surjective, ← hc]

/-- Extension of scalars preserves the kernel of a linear map into a projective module with
projective cokernel. -/
lemma isIso_kernelComparison_extendScalars_of_projective_quotient (d : M ⟶ N)
    [Module.Projective R N] [Module.Projective R (N ⧸ d.hom.range)] :
    IsIso (kernelComparison d (ModuleCat.extendScalars (algebraMap R S))) := by
  obtain ⟨e₁, e₂, c, hc, h⟩ := exists_kernelComparison_extendScalars_eq (S := S) d
  have hk : Function.Injective (d.hom.ker.subtype.lTensor S) :=
    d.hom.ker.baseChange_subtype_injective_of_isComplemented
      d.hom.isComplemented_ker_of_projective_quotient
  have : IsIso c := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective c.hom
    exact hc ▸ ⟨(LinearMap.injective_tensorKer_iff S S d.hom).2 hk,
      LinearMap.surjective_tensorKer_of_flat S S d.hom⟩
  rw [h]
  infer_instance

end ModuleCat
