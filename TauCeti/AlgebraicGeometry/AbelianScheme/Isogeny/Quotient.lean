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

It is enough to test the condition on the kernel of a faithfully flat homomorphism, in particular of
an isogeny, at points with values in local rings. Over a locally Noetherian base, points with values
in local Noetherian rings are enough.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
* `existsUnique_comp_eq_iff_forall_isLocalRing`, its version for local Noetherian rings and their
  versions for isogenies are adapted from
  `New.Variety.exists_isAdditive_comp_eq_of_isIsogeny` in
  `src/Lib/Shimura/AbelianScheme/IsogenyFlatness.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  which descends from https://github.com/lsernau/grh-lean. It is stated there for an isogeny
  from a commutative group scheme to an abelian scheme over an Artinian ring, and points with values
  in finite local algebras.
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

/-- A homomorphism `g` of abelian schemes factors uniquely through a faithfully flat homomorphism
`f` if and only if `g` kills every point that is killed by `f` and has values in a local ring over
the base. -/
theorem existsUnique_comp_eq_iff_forall_isLocalRing (f : A ⟶ B) (g : A ⟶ C)
    [Flat (toOverHom f).left] [Surjective (toOverHom f).left] :
    (∃! h : B ⟶ C, f ≫ h = g) ↔
      ∀ (R : CommRingCat.{u}) [IsLocalRing R] (s : Spec R ⟶ S) (y : Over.mk s ⟶ A.toOver),
        y ≫ toOverHom f = 1 → y ≫ toOverHom g = 1 := by
  rw [existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero,
    GroupScheme.kernel_ι_comp_eq_zero_iff_forall_isLocalRing]
  simp only [toGrpFunctor_map_hom_hom]
  -- The points of `(toGrpFunctor.obj A).X` are those of `A.toOver`, by `toGrpFunctor_obj`.
  exact Iff.rfl

/-- A homomorphism `g` of abelian schemes factors uniquely through an isogeny `f` if and only if `g`
kills every point that is killed by `f` and has values in a local ring over the base. -/
theorem IsIsogeny.existsUnique_comp_eq_iff_forall_isLocalRing {f : A ⟶ B} (hf : IsIsogeny f)
    (g : A ⟶ C) :
    (∃! h : B ⟶ C, f ≫ h = g) ↔
      ∀ (R : CommRingCat.{u}) [IsLocalRing R] (s : Spec R ⟶ S) (y : Over.mk s ⟶ A.toOver),
        y ≫ toOverHom f = 1 → y ≫ toOverHom g = 1 := by
  have := hf.flat
  have := hf.surjective
  exact AbelianScheme.existsUnique_comp_eq_iff_forall_isLocalRing f g

/-- Over a locally Noetherian base, a homomorphism `g` of abelian schemes factors uniquely through
a faithfully flat homomorphism `f` if and only if `g` kills every point that is killed by `f` and
has values in a local Noetherian ring over the base. -/
theorem existsUnique_comp_eq_iff_forall_isLocalRing_isNoetherianRing [IsLocallyNoetherian S]
    (f : A ⟶ B) (g : A ⟶ C) [Flat (toOverHom f).left] [Surjective (toOverHom f).left] :
    (∃! h : B ⟶ C, f ≫ h = g) ↔
      ∀ (R : CommRingCat.{u}) [IsLocalRing R] [IsNoetherianRing R] (s : Spec R ⟶ S)
        (y : Over.mk s ⟶ A.toOver), y ≫ toOverHom f = 1 → y ≫ toOverHom g = 1 := by
  rw [existsUnique_comp_eq_iff_kernel_ι_comp_eq_zero,
    GroupScheme.kernel_ι_comp_eq_zero_iff_forall_isLocalRing_isNoetherianRing]
  simp only [toGrpFunctor_map_hom_hom]
  -- The points of `(toGrpFunctor.obj A).X` are those of `A.toOver`, by `toGrpFunctor_obj`.
  exact Iff.rfl

/-- Over a locally Noetherian base, a homomorphism `g` of abelian schemes factors uniquely through
an isogeny `f` if and only if `g` kills every point that is killed by `f` and has values in a local
Noetherian ring over the base. -/
theorem IsIsogeny.existsUnique_comp_eq_iff_forall_isLocalRing_isNoetherianRing
    [IsLocallyNoetherian S] {f : A ⟶ B} (hf : IsIsogeny f) (g : A ⟶ C) :
    (∃! h : B ⟶ C, f ≫ h = g) ↔
      ∀ (R : CommRingCat.{u}) [IsLocalRing R] [IsNoetherianRing R] (s : Spec R ⟶ S)
        (y : Over.mk s ⟶ A.toOver), y ≫ toOverHom f = 1 → y ≫ toOverHom g = 1 := by
  have := hf.flat
  have := hf.surjective
  exact AbelianScheme.existsUnique_comp_eq_iff_forall_isLocalRing_isNoetherianRing f g

end TauCeti.AlgebraicGeometry.AbelianScheme
