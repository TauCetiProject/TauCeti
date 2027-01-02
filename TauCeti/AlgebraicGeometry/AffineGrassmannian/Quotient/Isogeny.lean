/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Unramified
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Loop Grassmannians and prime-to-`p` central isogenies

A finite, formally unramified homomorphism of affine groups `G ⟶ G'` detects positive loops
(`CommHopfAlgCat.Hom.loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app_iff`), so the
induced map of loop Grassmannians `Gr_G ⟶ Gr_G'` is a monomorphism of fpqc sheaves: it is injective
on points over every commutative algebra, nonreduced ones included. Closed immersions of affine
groups are of this kind.

Over a field this applies to a central isogeny whose kernel has rank prime to the characteristic,
and to every isogeny in characteristic zero, because such an isogeny is étale. The hypothesis on the
rank cannot be dropped: for `SLₙ → PGLₙ` and `n ≥ 1` it is also necessary
(`TauCeti.SpecialLinear.mono_loopGrassmannianMap_conjugationMap_iff`).

The groups need not be connected, reductive or of finite type. The image of the monomorphism is not
described here.

## Main results

* `CommHopfAlgCat.Hom.mono_loopGrassmannianMap_of_formallyUnramified`,
  `CommHopfAlgCat.Hom.loopGrassmannianMap_app_injective_of_formallyUnramified`: finite unramified
  homomorphisms induce monomorphisms of loop Grassmannians.
* `CommHopfAlgCat.Hom.mono_loopGrassmannianMap_of_surjective`: so do closed immersions of affine
  groups, and in particular the inclusion of the closed subgroup given by a Hopf ideal
  (`CommHopfAlgCat.mono_loopGrassmannianMap_mkQuotient`).
* `CommHopfAlgCat.Hom.mono_loopGrassmannianMap_of_formallyUnramified_kernel`: so do finite
  homomorphisms with formally unramified kernel.
* `TauCeti.CommHopfAlgCat.IsCentralIsogeny.mono_loopGrassmannianMap_of_isUnit_rankAtStalk` and
  `TauCeti.CommHopfAlgCat.IsCentralIsogeny.mono_loopGrassmannianMap_of_natCast_finrank_ne_zero`:
  so do central isogenies whose kernel has constant rank invertible in the base ring, respectively
  rank prime to the characteristic of the base field.
* `TauCeti.CommHopfAlgCat.IsIsogeny.mono_loopGrassmannianMap_of_charZero`: so do all isogenies in
  characteristic zero.

## References

* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, Adv. Math. 219
  (2008), 118–198, §6.a.
* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, proof of Proposition 5.2.3.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.HopfAlgebra

universe u v

namespace CommHopfAlgCat.Hom

variable {k : Type u} [CommRing k] {H K : CommHopfAlgCat.{v} k} (φ : H ⟶ K)

/-- **Finite unramified homomorphisms induce monomorphisms of loop Grassmannians.** Here the
homomorphism of affine groups is given by a finite, formally unramified morphism `φ` of coordinate
Hopf algebras. -/
theorem mono_loopGrassmannianMap_of_formallyUnramified (hfin : φ.hom.toAlgHom.Finite)
    (hφ : φ.hom.toAlgHom.toRingHom.FormallyUnramified) : Mono (loopGrassmannianMap φ) :=
  φ.mono_loopGrassmannianMap_iff.2 fun R g ↦
    (φ.loopGroupFunctor_map_app_mem_range_positiveLoopToLoop_app_iff hfin hφ R g).1

/-- **Closed immersions of affine groups induce monomorphisms of loop Grassmannians.** Here the
closed immersion is given by a surjective morphism `φ` of coordinate Hopf algebras. -/
theorem mono_loopGrassmannianMap_of_surjective (hφ : Function.Surjective φ.hom) :
    Mono (loopGrassmannianMap φ) :=
  φ.mono_loopGrassmannianMap_of_formallyUnramified (.of_surjective _ hφ) (.of_surjective hφ)

/-- The map of loop Grassmannians induced by a finite unramified homomorphism is injective on
points over every commutative algebra, nonreduced ones included. -/
theorem loopGrassmannianMap_app_injective_of_formallyUnramified (hfin : φ.hom.toAlgHom.Finite)
    (hφ : φ.hom.toAlgHom.toRingHom.FormallyUnramified) (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    Function.Injective ((loopGrassmannianMap φ).hom.app A) :=
  have := φ.mono_loopGrassmannianMap_of_formallyUnramified hfin hφ
  Sheaf.injective_app_of_mono (loopGrassmannianMap φ) A

/-- **Finite homomorphisms with unramified kernel induce monomorphisms of loop Grassmannians.** The
homomorphism need not be flat; for a closed immersion the kernel is trivial. -/
theorem mono_loopGrassmannianMap_of_formallyUnramified_kernel (hfin : φ.hom.toAlgHom.Finite)
    (hker : Algebra.FormallyUnramified k (K ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal φ).toIdeal)) :
    Mono (loopGrassmannianMap φ) :=
  φ.mono_loopGrassmannianMap_of_formallyUnramified hfin
    ((CommHopfAlgCat.formallyUnramified_iff_algebraFormallyUnramified_quotient_kernelHopfIdeal φ).2
      hker)

end CommHopfAlgCat.Hom

namespace CommHopfAlgCat

/-- The inclusion of the closed subgroup given by a Hopf ideal induces a monomorphism of loop
Grassmannians. -/
instance mono_loopGrassmannianMap_mkQuotient {k : Type u} [CommRing k] (H : CommHopfAlgCat.{v} k)
    (I : HopfIdeal k H) :
    Mono (mkQuotient H I).loopGrassmannianMap :=
  (mkQuotient H I).mono_loopGrassmannianMap_of_surjective (mkQuotient_surjective H I)

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

section CommRing

variable {k : Type u} [CommRing k] {H K : _root_.CommHopfAlgCat.{v} k} {φ : H ⟶ K}

/-- A central isogeny whose kernel has constant rank invertible in the base ring induces a
monomorphism of loop Grassmannians. -/
theorem IsCentralIsogeny.mono_loopGrassmannianMap_of_isUnit_rankAtStalk (hφ : IsCentralIsogeny φ)
    {n : ℕ} (hu : IsUnit (n : k))
    (hn : ∀ p, Module.rankAtStalk (R := k) (K ⧸ (kernelHopfIdeal φ).toIdeal) p = n) :
    Mono φ.loopGrassmannianMap :=
  have := hφ.algebraEtale_quotient_kernelHopfIdeal_of_isUnit_rankAtStalk hu hn
  φ.mono_loopGrassmannianMap_of_formallyUnramified_kernel hφ.finite inferInstance

end CommRing

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k} {φ : H ⟶ K}

/-- **Prime-to-`p` central isogenies induce monomorphisms of loop Grassmannians.** Over a field, a
central isogeny whose kernel has rank nonzero in the field induces a monomorphism of loop
Grassmannians, on all commutative algebras. -/
theorem IsCentralIsogeny.mono_loopGrassmannianMap_of_natCast_finrank_ne_zero
    (hφ : IsCentralIsogeny φ)
    (hn : (Module.finrank k (K ⧸ (kernelHopfIdeal φ).toIdeal) : k) ≠ 0) :
    Mono φ.loopGrassmannianMap :=
  have := hφ.algebraEtale_quotient_kernelHopfIdeal_of_natCast_finrank_ne_zero hn
  φ.mono_loopGrassmannianMap_of_formallyUnramified_kernel hφ.finite inferInstance

/-- In characteristic zero every isogeny induces a monomorphism of loop Grassmannians. -/
theorem IsIsogeny.mono_loopGrassmannianMap_of_charZero [CharZero k] (hφ : IsIsogeny φ) :
    Mono φ.loopGrassmannianMap :=
  have := hφ.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  φ.mono_loopGrassmannianMap_of_formallyUnramified_kernel hφ.finite inferInstance

end TauCeti.CommHopfAlgCat
