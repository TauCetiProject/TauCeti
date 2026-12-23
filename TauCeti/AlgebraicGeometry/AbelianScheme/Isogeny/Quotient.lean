/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.LocalPoints

/-!
# Quotients by kernels of homomorphisms of abelian schemes

A homomorphism of abelian schemes factors uniquely through a faithfully flat homomorphism if it
kills the scheme-theoretic kernel. In particular, the target of an isogeny is the quotient of
its source by that kernel. The proof uses the group-scheme cokernel universal property, through
the fully faithful functor `TauCeti.AlgebraicGeometry.AbelianScheme.toGrpFunctor`.

Over a locally Noetherian base, it is enough to test the condition on the kernel of an isogeny at
points with values in local Noetherian rings.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits MonObj
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A B C : AbelianScheme S}

/-- A homomorphism of abelian schemes factors uniquely through a faithfully flat homomorphism
if and only if it vanishes on the scheme-theoretic kernel. -/
theorem existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero (f : A ⟶ B) (g : A ⟶ C)
    [Flat (toOverHom f).left] [Surjective (toOverHom f).left] :
    (∃! h : B ⟶ C, f ≫ h = g) ↔ kernel.ι (toGrpFunctor.map f) ≫ toGrpFunctor.map g = 0 :=
  GroupScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero_of_fullyFaithful
    (F := toGrpFunctor) (fullyFaithfulInducedFunctor _) f g

/-- A homomorphism of abelian schemes factors uniquely through an isogeny if and only if it
vanishes on the scheme-theoretic kernel. -/
theorem IsIsogeny.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero {f : A ⟶ B}
    (hf : IsIsogeny f) (g : A ⟶ C) :
    (∃! h : B ⟶ C, f ≫ h = g) ↔ kernel.ι (toGrpFunctor.map f) ≫ toGrpFunctor.map g = 0 := by
  have := hf.flat
  have := hf.surjective
  exact AbelianScheme.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero f g

/-- Over a locally Noetherian base, a homomorphism `g` of abelian schemes factors uniquely through
an isogeny `f` if and only if `g` kills every point that is killed by `f` and has values in a local
Noetherian ring over the base. -/
theorem IsIsogeny.existsUnique_comp_eq_iff_forall_isLocalRing [IsLocallyNoetherian S]
    {f : A ⟶ B} (hf : IsIsogeny f) (g : A ⟶ C) :
    (∃! h : B ⟶ C, f ≫ h = g) ↔
      ∀ (R : CommRingCat.{u}) [IsLocalRing R] [IsNoetherianRing R] (s : Spec R ⟶ S)
        (y : Over.mk s ⟶ A.toOver), y ≫ toOverHom f = 1 → y ≫ toOverHom g = 1 :=
  (hf.existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero g).trans
    (GroupScheme.kernel_ι_comp_eq_zero_iff_forall_isLocalRing (toGrpFunctor.map f)
      (toGrpFunctor.map g))

end TauCeti.AlgebraicGeometry.AbelianScheme
