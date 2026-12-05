/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel

/-!
# Quotients by kernels of homomorphisms of abelian schemes

A homomorphism of abelian schemes factors uniquely through a faithfully flat homomorphism if it
kills the scheme-theoretic kernel. In particular, the target of an isogeny is the quotient of
its source by that kernel. The proof uses the group-scheme cokernel universal property.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A B C : AbelianScheme S}

/-- A homomorphism of abelian schemes factors uniquely through a faithfully flat homomorphism
if and only if it vanishes on the scheme-theoretic kernel. -/
theorem existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero (f : A ⟶ B) (g : A ⟶ C)
    [Flat (toOverHom f).left] [Surjective (toOverHom f).left] :
    (∃! h : B ⟶ C, f ≫ h = g) ↔ kernel.ι (toGrpFunctor.map f) ≫ toGrpFunctor.map g = 0 := by
  constructor
  · rintro ⟨h, rfl, _⟩
    simp
  intro hg
  have : IsProper ((toOverHom f).left ≫ B.toOver.hom) := by
    rw [Over.w]
    exact A.isProper
  have : IsProper (toOverHom f).left := IsProper.of_comp _ B.toOver.hom
  have : QuasiCompact (toGrpFunctor.map f).hom.hom.left := by
    rw [toGrpFunctor_map_hom_hom]
    exact (inferInstance : QuasiCompact (toOverHom f).left)
  have : Flat (toGrpFunctor.map f).hom.hom.left := by
    rw [toGrpFunctor_map_hom_hom]
    exact (inferInstance : Flat (toOverHom f).left)
  have : Surjective (toGrpFunctor.map f).hom.hom.left := by
    rw [toGrpFunctor_map_hom_hom]
    exact (inferInstance : Surjective (toOverHom f).left)
  let hc := GroupScheme.isColimitKernelCofork (toGrpFunctor.map f)
  let hF : (toGrpFunctor (S := S)).FullyFaithful := fullyFaithfulInducedFunctor _
  have := hF.faithful
  refine (hF.homEquiv.existsUnique_congr (q := fun h ↦ toGrpFunctor.map f ≫ h = toGrpFunctor.map g)
    fun h ↦ ?_).mpr ?_
  · simp only [Functor.FullyFaithful.homEquiv_apply, ← Functor.map_comp,
      (toGrpFunctor (S := S)).map_injective.eq_iff]
  · exact Cofork.IsColimit.existsUnique hc (toGrpFunctor.map g) (by simpa using hg)

/-- A homomorphism of abelian schemes factors uniquely through an isogeny if and only if it
vanishes on the scheme-theoretic kernel. -/
theorem IsIsogeny.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero {f : A ⟶ B}
    (hf : IsIsogeny f) (g : A ⟶ C) :
    (∃! h : B ⟶ C, f ≫ h = g) ↔ kernel.ι (toGrpFunctor.map f) ≫ toGrpFunctor.map g = 0 := by
  have := hf.flat
  have := hf.surjective
  exact AbelianScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero f g

end TauCeti.AlgebraicGeometry.AbelianScheme
