/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Kernels under extension of scalars

A linear map into a projective module with projective cokernel has a complemented kernel.
Combined with the kernel equality for a map with flat cokernel, this shows that arbitrary
extension of scalars preserves its kernel
(`ModuleCat.isIso_kernelComparison_extendScalars_of_projective_quotient`).
-/

public section

open CategoryTheory Limits TensorProduct

universe u v w

namespace ModuleCat

/-- Extension of scalars preserves the kernel of a linear map into a projective module with
projective cokernel. -/
lemma isIso_kernelComparison_extendScalars_of_projective_quotient
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {M N : ModuleCat.{w} R}
    (d : M ⟶ N) [Module.Projective R N] [Module.Projective R (N ⧸ d.hom.range)] :
    IsIso (kernelComparison d (ModuleCat.extendScalars (algebraMap R S))) := by
  let F := ModuleCat.extendScalars (algebraMap R S)
  have hk : Function.Injective (d.hom.ker.subtype.baseChange S) :=
    d.hom.ker.baseChange_subtype_injective_of_isComplemented
      d.hom.isComplemented_ker_of_projective_quotient
  let eM := ModuleCat.extendScalarsAlgebraMapIso (S := S) M
  let eN := ModuleCat.extendScalarsAlgebraMapIso (S := S) N
  let d' := ModuleCat.ofHom (d.hom.baseChange S)
  let eK := F.mapIso (ModuleCat.kernelIsoKer d) ≪≫
    ModuleCat.extendScalarsAlgebraMapIso (S := S) (ModuleCat.of R d.hom.ker)
  have hcomm : F.map d ≫ eN.hom = eM.hom ≫ d' :=
    ModuleCat.extendScalarsAlgebraMapIso_hom_naturality d
  let eK' := kernel.mapIso (F.map d) d' eM eN hcomm ≪≫ ModuleCat.kernelIsoKer d'
  let c := eK.inv ≫ kernelComparison d F ≫ eK'.hom
  have hc : c ≫ ModuleCat.ofHom (d.hom.baseChange S).ker.subtype =
      ModuleCat.ofHom (d.hom.ker.subtype.baseChange S) := by
    -- Identify both kernel inclusions with the underlying linear maps.
    change c ≫ ModuleCat.ofHom d'.hom.ker.subtype = _
    have h' : eK'.hom ≫ ModuleCat.ofHom d'.hom.ker.subtype =
        kernel.ι (F.map d) ≫ eM.hom := by
      dsimp only [eK', Iso.trans_hom]
      rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.mapIso_hom]
      exact kernel.lift_ι _ _ _
    have h'' : F.map (ModuleCat.kernelIsoKer d).inv ≫ F.map (kernel.ι d) =
        F.map (ModuleCat.ofHom d.hom.ker.subtype) := by
      rw [← F.map_comp, ModuleCat.kernelIsoKer_inv_kernel_ι]
    rw [show c ≫ _ = eK.inv ≫ kernelComparison d F ≫
      (eK'.hom ≫ ModuleCat.ofHom d'.hom.ker.subtype) by simp only [c, Category.assoc], h']
    rw [kernelComparison_comp_ι_assoc]
    -- Compute after the canonical comparison of the two tensor-product models.
    change ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (ModuleCat.of R d.hom.ker)).inv ≫
      F.map (ModuleCat.kernelIsoKer d).inv) ≫ F.map (kernel.ι d) ≫ eM.hom = _
    rw [Category.assoc, ← Category.assoc (F.map (ModuleCat.kernelIsoKer d).inv), h'',
      ModuleCat.extendScalarsAlgebraMapIso_hom_naturality, Iso.inv_hom_id_assoc]
  have hbij : Function.Bijective c.hom := by
    have happ (x) : (c.hom x).val = d.hom.ker.subtype.baseChange S x :=
      congrArg (fun f : ModuleCat.of S (S ⊗[R] d.hom.ker) ⟶ ModuleCat.of S (S ⊗[R] M) ↦ f.hom x) hc
    refine ⟨fun x y h ↦ hk ((happ x).symm.trans ((congrArg Subtype.val h).trans (happ y))), ?_⟩
    intro y
    have hy : y.val ∈ d.hom.ker.baseChange S := by
      rw [← LinearMap.ker_baseChange_of_flat_quotient_range S d.hom]
      exact y.property
    obtain ⟨x, hx⟩ := d.hom.ker.toBaseChange_surjective' S hy
    exact ⟨x, Subtype.ext ((happ x).trans hx)⟩
  have : IsIso c := (ConcreteCategory.isIso_iff_bijective c).2 hbij
  have h : kernelComparison d F = eK.hom ≫ c ≫ eK'.inv := by simp [c]
  rw [h]
  infer_instance

end ModuleCat
