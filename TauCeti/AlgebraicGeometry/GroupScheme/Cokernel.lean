/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.CategoryTheory.Monoidal.Grp.Cokernel
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Faithfully flat homomorphisms as cokernels

A quasi-compact faithfully flat homomorphism of group schemes is the categorical
cokernel of its scheme-theoretic kernel. Thus a homomorphism killing that kernel factors
uniquely through the quotient. No smoothness or reducedness is required.

The factorization transfers along any fully faithful functor into group schemes, such as the
inclusions of abelian schemes and of abelian varieties
(`TauCeti.GroupScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero_of_fullyFaithful`).

The proof uses the kernel-pair translation square and Mathlib's effective-epimorphism
theorem for fpqc morphisms, via `Grp.isColimitCokernelCoforkOfTorsor`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
  [QuasiCompact f.hom.hom.left] [Flat f.hom.hom.left]
  [Surjective f.hom.hom.left]

/-- A quasi-compact faithfully flat homomorphism of group schemes is the
cokernel of its kernel inclusion. -/
noncomputable def isColimitKernelCofork :
    IsColimit (CokernelCofork.ofπ f (kernel.condition f)) := by
  have : Epi (f.hom.hom ⊗ₘ f.hom.hom) := by
    have hflat : Flat (f.hom.hom ⊗ₘ f.hom.hom).left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance
        (Over.w f.hom.hom).symm (Over.w f.hom.hom).symm
    have hsurj : Surjective (f.hom.hom ⊗ₘ f.hom.hom).left := by
      have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance
        (Over.w f.hom.hom).symm (Over.w f.hom.hom).symm
    have := Flat.epi_of_flat_of_surjective (f.hom.hom ⊗ₘ f.hom.hom).left
    exact Over.epi_of_epi_left _
  apply Grp.isColimitCokernelCoforkOfTorsor
  have h := (isPullback_mul_of_isPullback_one f.hom.hom (kernel.ι f).hom.hom
    (isPullback_kernel_hom f)).flip
  -- Inverting both coordinates turns left translation into right translation.
  exact h.of_iso ((β_ (kernel f).X G.X) ≪≫ (asIso ι[G.X] ⊗ᵢ asIso ι[(kernel f).X]))
    (asIso ι[G.X]) (asIso ι[G.X]) (asIso ι[H.X])
    (by simp [GrpObj.inv_eq_inv, GrpObj.comp_inv])
    (by simp [MonObj.comp_mul, GrpObj.inv_eq_inv, GrpObj.comp_inv, GrpObj.inv_comp])
    (by simp [GrpObj.inv_eq_inv, GrpObj.comp_inv, GrpObj.inv_comp])
    (by simp [GrpObj.inv_eq_inv, GrpObj.comp_inv, GrpObj.inv_comp])

variable {C : Type*} [Category C] {F : C ⥤ Grp (Over S)} {X Y Z : C}

/-- **Factorization through a faithfully flat homomorphism.** Let `F` be a fully faithful functor
into group schemes over `S`, and let `f : X ⟶ Y` be such that `F.map f` is quasi-compact and
faithfully flat. A morphism `g : X ⟶ Z` factors uniquely through `f` if and only if `F.map g`
vanishes on the scheme-theoretic kernel of `F.map f`. -/
theorem existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero_of_fullyFaithful (hF : F.FullyFaithful)
    (f : X ⟶ Y) (g : X ⟶ Z) [QuasiCompact (F.map f).hom.hom.left]
    [Flat (F.map f).hom.hom.left] [Surjective (F.map f).hom.hom.left] :
    (∃! h : Y ⟶ Z, f ≫ h = g) ↔ kernel.ι (F.map f) ≫ F.map g = 0 := by
  constructor
  · rintro ⟨h, rfl, -⟩
    rw [F.map_comp, kernel.condition_assoc, zero_comp]
  intro hg
  have := hF.faithful
  refine (hF.homEquiv.existsUnique_congr (q := fun h ↦ F.map f ≫ h = F.map g)
    fun h ↦ ?_).mpr ?_
  · rw [Functor.FullyFaithful.homEquiv_apply, ← Functor.map_comp, F.map_injective.eq_iff]
  · exact Cofork.IsColimit.existsUnique (isColimitKernelCofork (F.map f)) (F.map g)
      (by rw [hg, zero_comp])

end TauCeti.GroupScheme
