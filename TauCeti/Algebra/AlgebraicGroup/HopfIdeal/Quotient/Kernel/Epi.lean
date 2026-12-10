/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel

/-!
# Homomorphisms with trivial kernel are monomorphisms

A homomorphism of affine groups has trivial scheme-theoretic kernel exactly when it is injective
on points over every algebra, exactly when it is a monomorphism of affine groups, and exactly when
it is a monomorphism of affine schemes. In coordinates, for a morphism `f : H ⟶ K` of commutative
Hopf algebras the following are equivalent:

* the kernel Hopf ideal of `f` is the augmentation ideal of `K`;
* `f` induces an injective map on points over every algebra;
* `f` is an epimorphism of commutative Hopf algebras;
* `f` is an epimorphism of commutative rings.

The kernel is tested on all algebras, so this sees infinitesimal kernels. No finiteness hypothesis
and no field base is needed.

Combined with a finiteness input, or with a field base, this gives the trivial-kernel criteria for
closed immersions in `Kernel/Finite.lean` and `Kernel/ClosedImmersion.lean`.

## Main declarations

In the `TauCeti.CommHopfAlgCat` namespace:

* `mapPointsFunctor_app_injective_of_kernelHopfIdeal_eq_augmentation`: trivial kernel gives
  injectivity on points over every algebra.
* `epi_ofHom_of_mapPointsFunctor_app_injective`: injectivity on points over every algebra gives an
  epimorphism of coordinate rings.
* `epi_of_epi_ofHom`: an epimorphism of coordinate rings is an epimorphism of commutative Hopf
  algebras.
* `kernelHopfIdeal_eq_augmentation_of_epi`: an epimorphism of commutative Hopf algebras has
  trivial kernel Hopf ideal.
* `epi_iff_kernelHopfIdeal_eq_augmentation`, `epi_ofHom_iff_kernelHopfIdeal_eq_augmentation` and
  `forall_mapPointsFunctor_app_injective_iff_kernelHopfIdeal_eq_augmentation`: the three
  characterizations of trivial kernel.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.
-/

public section

open _root_.CommHopfAlgCat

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

/-- A homomorphism of affine groups which is injective on points over every algebra is a
monomorphism of affine schemes: its coordinate map is an epimorphism of commutative rings. -/
theorem epi_ofHom_of_mapPointsFunctor_app_injective (f : H ⟶ K)
    (hinj : ∀ A : CommAlgCat.{v} R,
      Function.Injective ((CommHopfAlgCat.Hom.mapPointsFunctor f).app A)) :
    Epi (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) := by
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

/-- A homomorphism of affine groups with trivial scheme-theoretic kernel is a monomorphism of
affine schemes: its coordinate map is an epimorphism of commutative rings. The kernel is tested
on all algebras, so this sees infinitesimal kernels. -/
theorem epi_ofHom_of_kernelHopfIdeal_eq_augmentation (f : H ⟶ K)
    (hker : kernelHopfIdeal f = HopfIdeal.augmentation R K) :
    Epi (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) :=
  epi_ofHom_of_mapPointsFunctor_app_injective f
    (mapPointsFunctor_app_injective_of_kernelHopfIdeal_eq_augmentation f hker)

/-- A morphism of commutative Hopf algebras which is an epimorphism of commutative rings is an
epimorphism of commutative Hopf algebras: a monomorphism of affine schemes which is a
homomorphism of affine groups is a monomorphism of affine groups. -/
theorem epi_of_epi_ofHom (f : H ⟶ K) [Epi (CommRingCat.ofHom f.hom.toAlgHom.toRingHom)] :
    Epi f := by
  refine ⟨fun {L} g h hgh ↦ ?_⟩
  have he : CommRingCat.ofHom g.hom.toAlgHom.toRingHom =
      CommRingCat.ofHom h.hom.toAlgHom.toRingHom := by
    rw [← cancel_epi (CommRingCat.ofHom f.hom.toAlgHom.toRingHom)]
    ext x
    exact congrArg (fun ψ : H ⟶ L ↦ ψ.hom x) hgh
  ext x
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) x

/-- A monomorphism of affine groups has trivial scheme-theoretic kernel: the kernel Hopf ideal of
an epimorphism of commutative Hopf algebras is the augmentation ideal. Both the quotient by the
kernel Hopf ideal and the trivial morphism restrict along `f` to the trivial morphism. -/
theorem kernelHopfIdeal_eq_augmentation_of_epi (f : H ⟶ K) [Epi f] :
    kernelHopfIdeal f = HopfIdeal.augmentation R K := by
  apply le_antisymm (HopfIdeal.le_augmentation (R := R) K (kernelHopfIdeal f)) fun x hx ↦ ?_
  have htriv : mkQuotient K (kernelHopfIdeal f) =
      _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R (quotient K (kernelHopfIdeal f))).comp
          (Bialgebra.counitBialgHom R K)) := by
    rw [← cancel_epi f, comp_mkQuotient_kernelHopfIdeal]
    ext y
    simp
  rw [← mkQuotient_eq_zero_iff, htriv]
  simp [(HopfIdeal.mem_augmentation R K).mp hx]

/-- A homomorphism of affine groups is a monomorphism of affine groups exactly when its
scheme-theoretic kernel is trivial. -/
theorem epi_iff_kernelHopfIdeal_eq_augmentation (f : H ⟶ K) :
    Epi f ↔ kernelHopfIdeal f = HopfIdeal.augmentation R K :=
  ⟨fun _ ↦ kernelHopfIdeal_eq_augmentation_of_epi f, fun hker ↦
    have := epi_ofHom_of_kernelHopfIdeal_eq_augmentation f hker
    epi_of_epi_ofHom f⟩

/-- A homomorphism of affine groups is a monomorphism of affine schemes exactly when its
scheme-theoretic kernel is trivial. -/
theorem epi_ofHom_iff_kernelHopfIdeal_eq_augmentation (f : H ⟶ K) :
    Epi (CommRingCat.ofHom f.hom.toAlgHom.toRingHom) ↔
      kernelHopfIdeal f = HopfIdeal.augmentation R K :=
  ⟨fun _ ↦
    have := epi_of_epi_ofHom f
    kernelHopfIdeal_eq_augmentation_of_epi f, epi_ofHom_of_kernelHopfIdeal_eq_augmentation f⟩

/-- A homomorphism of affine groups is injective on points over every algebra exactly when its
scheme-theoretic kernel is trivial. -/
theorem forall_mapPointsFunctor_app_injective_iff_kernelHopfIdeal_eq_augmentation (f : H ⟶ K) :
    (∀ A : CommAlgCat.{v} R,
        Function.Injective ((CommHopfAlgCat.Hom.mapPointsFunctor f).app A)) ↔
      kernelHopfIdeal f = HopfIdeal.augmentation R K :=
  ⟨fun hinj ↦ (epi_ofHom_iff_kernelHopfIdeal_eq_augmentation f).mp
      (epi_ofHom_of_mapPointsFunctor_app_injective f hinj),
    mapPointsFunctor_app_injective_of_kernelHopfIdeal_eq_augmentation f⟩

end TauCeti.CommHopfAlgCat
