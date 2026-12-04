/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel

/-!
# Homomorphisms with trivial kernel are monomorphisms

A homomorphism of affine groups with trivial scheme-theoretic kernel is injective on points over
every algebra, so it is a monomorphism of affine schemes: its coordinate map is an epimorphism of
commutative rings. The kernel is tested on all algebras, so this sees infinitesimal kernels. No
finiteness hypothesis and no field base is needed.

Combined with a finiteness or flatness input this gives the trivial-kernel criteria for closed
immersions in `Kernel/Finite.lean` and `Kernel/ClosedImmersion.lean`.

## Main declarations

* `TauCeti.CommHopfAlgCat.mapPointsFunctor_app_injective_of_kernelHopfIdeal_eq_augmentation`:
  trivial kernel gives injectivity on points over every algebra.
* `TauCeti.CommHopfAlgCat.epi_ofHom_of_kernelHopfIdeal_eq_augmentation`: trivial kernel gives an
  epimorphism of coordinate rings.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- A homomorphism of affine groups with trivial scheme-theoretic kernel is injective on points
over every algebra. -/
theorem mapPointsFunctor_app_injective_of_kernelHopfIdeal_eq_augmentation (f : H ⟶ K)
    (hker : kernelHopfIdeal f = HopfIdeal.augmentation R K) (A : CommAlgCat.{v} R) :
    Function.Injective ((CommHopfAlgCat.Hom.mapPointsFunctor f).app A) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hmem := (mapPointsFunctor_app_eq_one_iff f A g).mp
    ((CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f A g).symm.trans hg)
  rw [hker] at hmem
  exact eq_one_of_mem_quotientPointsSubgroup_augmentation K A hmem

/-- A homomorphism of affine groups with trivial scheme-theoretic kernel is a monomorphism of
affine schemes: its coordinate map is an epimorphism of commutative rings. The kernel is tested
on all algebras, so this sees infinitesimal kernels. -/
theorem epi_ofHom_of_kernelHopfIdeal_eq_augmentation (f : H ⟶ K)
    (hker : kernelHopfIdeal f = HopfIdeal.augmentation R K) :
    Epi (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) := by
  have hinj := mapPointsFunctor_app_injective_of_kernelHopfIdeal_eq_augmentation f hker
  refine ⟨fun {A} g h hgh ↦ ?_⟩
  let : Algebra R A := (g.hom.comp (algebraMap R K)).toAlgebra
  let g' : K →ₐ[R] A := { toRingHom := g.hom, commutes' := fun _ ↦ rfl }
  have hcomm (r : R) : h.hom (algebraMap R K r) = algebraMap R A r := by
    have he := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hgh)
      (algebraMap R H r)
    -- The chosen algebra structure on `A` is restriction along `g`.
    change h.hom (algebraMap R K r) = g.hom (algebraMap R K r)
    rw [← f.hom.toAlgHom.commutes r]
    exact he.symm
  let h' : K →ₐ[R] A := { toRingHom := h.hom, commutes' := hcomm }
  have he : (CommHopfAlgCat.Hom.mapPointsFunctor f).app (CommAlgCat.of R A) (toConv g') =
      (CommHopfAlgCat.Hom.mapPointsFunctor f).app (CommAlgCat.of R A) (toConv h') := by
    apply WithConv.ofConv_injective
    ext x
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hgh) x
  have he' := congrArg WithConv.ofConv (hinj (CommAlgCat.of R A) he)
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom he')

end TauCeti.CommHopfAlgCat
