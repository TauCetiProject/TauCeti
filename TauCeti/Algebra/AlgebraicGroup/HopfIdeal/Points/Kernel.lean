/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Points of the kernel of an affine group-scheme morphism

For a morphism `f : H ⟶ K` of commutative Hopf algebras, the kernel closed subgroup
scheme `TauCeti.CommHopfAlgCat.kernelSpec f` is cut out by the kernel Hopf ideal. This
file records its kernel semantics on functors of points: for every commutative
`R`-algebra `A`, an `A`-point of the source group scheme maps to the unit point exactly
when it lies in the subgroup of points cut out by the kernel Hopf ideal — the `A`-points
of the kernel. Since this holds for all test algebras, by Yoneda the kernel closed
subgroup scheme represents the kernel of the induced morphism of group-valued points
functors.

## Main declarations

* `TauCeti.CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff`: the points-level kernel
  property.
* `TauCeti.CommHopfAlgCat.quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor`: the
  same property as an equality of subgroups of points.
* `TauCeti.CommHopfAlgCat.mapDomain_quotientPointsHom_eq_one`: a morphism kills the points of
  every closed subgroup contained in its kernel.
* `CommHopfAlgCat.Hom.mem_quotientPointsSubgroup_of_mapDomain_eq`: the points of a closed
  subgroup containing the kernel form a union of fibres of the morphism.
* `TauCeti.CommHopfAlgCat.isCentralPoint_of_mapDomain_eq_one`: a point killed by a morphism with
  central kernel is central.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u v w

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- Kernel semantics on functors of points: for every commutative `R`-algebra `A`, an
`A`-point of the source is sent to the unit point exactly when it lies in the subgroup of
points cut out by the kernel Hopf ideal — the `A`-points of `kernelSpec f`. This is the
universal property of the kernel tested against arbitrary algebras; by Yoneda,
`kernelSpec f` represents the kernel of the induced morphism of group-valued points
functors. -/
@[simp]
theorem mapPointsFunctor_app_eq_one_iff (f : H ⟶ K) (A : CommAlgCat.{w} R)
    (g : HopfAlgebra.points (R := R) (H := K) A) :
    toConv (g.ofConv.comp (f.hom : ↥H →ₐ[R] ↥K)) = 1 ↔
      g ∈ quotientPointsSubgroup K (kernelHopfIdeal f) A := by
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    mem_quotientPointsSubgroup_iff_toIdeal_le_ker, kernelHopfIdeal_toIdeal_le_ker_iff]
  constructor
  · intro h1
    ext a
    have hval := congrArg
      (fun ψ : HopfAlgebra.points (R := R) (H := H) A => ψ.ofConv a) h1
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at hval
    simpa [Algebra.ofId_apply] using hval.trans (AlgHom.convOne_apply a)
  · intro heq
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, heq]
    refine ofConv_injective ?_
    ext a
    simp only [AlgHom.comp_apply, Algebra.ofId_apply, Bialgebra.counitAlgHom_apply]
    exact (AlgHom.convOne_apply a).symm

/-- For every commutative `R`-algebra `A`, the subgroup of `A`-points cut out by the kernel Hopf
ideal of `f` is the kernel of the induced map on `A`-points. -/
theorem quotientPointsSubgroup_kernelHopfIdeal_eq_ker_mapPointsFunctor (f : H ⟶ K)
    (A : CommAlgCat.{w} R) :
    quotientPointsSubgroup K (kernelHopfIdeal f) A = ((CommHopfAlgCat.Hom.mapPointsFunctor f).app
      A).hom.ker := by
  ext g
  -- Kernel membership is stated on the functor-object type of points, which is only
  -- definitionally equal to `HopfAlgebra.points`; `MonoidHom.mem_ker` cannot be rewritten here.
  change g ∈ quotientPointsSubgroup K (kernelHopfIdeal f) A ↔
    BialgHom.mapDomain (A := A) f.hom g = 1
  rw [BialgHom.mapDomain_apply]
  exact (mapPointsFunctor_app_eq_one_iff f A g).symm

/-- A morphism `f` kills the points of every closed subgroup contained in its kernel, that is, cut
out by a Hopf ideal `I` containing the kernel Hopf ideal of `f`. -/
theorem mapDomain_quotientPointsHom_eq_one {I : HopfIdeal R K} (f : H ⟶ K)
    (hf : kernelHopfIdeal f ≤ I) (A : CommAlgCat.{w} R)
    (u : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.quotient K I) A) :
    BialgHom.mapDomain (A := A) f.hom (quotientPointsHom K I A u) = 1 := by
  rw [BialgHom.mapDomain_apply]
  refine (mapPointsFunctor_app_eq_one_iff f A _).mpr ?_
  have hu := quotientPointsHom_mem_quotientPointsSubgroup K I A u
  rw [mem_quotientPointsSubgroup_iff] at hu ⊢
  exact fun h hh => hu h (hf hh)

/-- A closed subgroup containing the kernel of a homomorphism is a union of fibres of that
homomorphism on points: if `I` is contained in the kernel Hopf ideal of `f`, a point with the same
image under `f` as a point killing `I` kills `I`. -/
theorem _root_.CommHopfAlgCat.Hom.mem_quotientPointsSubgroup_of_mapDomain_eq {I : HopfIdeal R K}
    (f : H ⟶ K) (hI : I ≤ kernelHopfIdeal f) (A : CommAlgCat.{w} R)
    {g h : HopfAlgebra.points (R := R) (H := K) A}
    (hgh : BialgHom.mapDomain (A := A) f.hom g = BialgHom.mapDomain (A := A) f.hom h)
    (hh : h ∈ quotientPointsSubgroup K I A) : g ∈ quotientPointsSubgroup K I A := by
  have hker : g * h⁻¹ ∈ quotientPointsSubgroup K (kernelHopfIdeal f) A := by
    refine (mapPointsFunctor_app_eq_one_iff f A _).mp ?_
    rw [← BialgHom.mapDomain_apply, map_mul, map_inv, hgh, mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using
    Subgroup.mul_mem _ (quotientPointsSubgroup_le_of_le K hI A hker) hh

/-- A point killed by a homomorphism with central kernel is a central point of the source group. -/
theorem isCentralPoint_of_mapDomain_eq_one {f : H ⟶ K}
    (hker : (kernelHopfIdeal f).IsCentral) {A : Type w} [CommRing A] [Algebra R A]
    {g : WithConv (K →ₐ[R] A)} (hg : BialgHom.mapDomain f.hom g = 1) :
    HopfAlgebra.IsCentralPoint g := by
  apply isCentralPoint_of_mem_quotientPointsSubgroup K _ hker (CommAlgCat.of R A)
  apply (mapPointsFunctor_app_eq_one_iff f (CommAlgCat.of R A) g).mp
  rwa [← BialgHom.mapDomain_apply]

end CommHopfAlgCat

end TauCeti
