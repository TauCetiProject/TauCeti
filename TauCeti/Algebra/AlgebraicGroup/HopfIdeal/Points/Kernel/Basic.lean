/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic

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
* `TauCeti.CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff`: two points have
  the same image exactly when they agree modulo the kernel.
* `TauCeti.CommHopfAlgCat.mapDomain_eq_of_comp_eq`: two homomorphisms with the same composite with
  a homomorphism `f` have the same image under `f`, as points.
* `TauCeti.CommHopfAlgCat.mapDomain_quotientPointsHom_eq_one`: a morphism kills the points of
  every closed subgroup contained in its kernel.
* `TauCeti.CommHopfAlgCat.mapDomain_mapDomain_mkQuotient_kernelHopfIdeal_eq_one`: the points of the
  kernel map to the identity.
* `TauCeti.CommHopfAlgCat.mapDomain_eq_one_iff_of_mkQuotient_comp_eq`: a homomorphism which factors
  through a closed subgroup kills the same points as its factorization.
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

/-- **Two points have the same image exactly when they agree modulo the kernel.** -/
theorem mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff (f : H ⟶ K)
    {A : Type w} [CommRing A] [Algebra R A] {x y : WithConv (K →ₐ[R] A)} :
    x * y⁻¹ ∈ quotientPointsSubgroup K (kernelHopfIdeal f) (CommAlgCat.of R A) ↔
      BialgHom.mapDomain f.hom x = BialgHom.mapDomain f.hom y := by
  refine (mapPointsFunctor_app_eq_one_iff f (CommAlgCat.of R A) (x * y⁻¹)).symm.trans ?_
  rw [← BialgHom.mapDomain_apply, map_mul, map_inv, mul_inv_eq_one]

/-- Two homomorphisms with the same composite with a homomorphism `f` have the same image under the
map on points given by `f`. -/
theorem mapDomain_eq_of_comp_eq {B : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) {u s : K ⟶ B}
    (h : f ≫ u = f ≫ s) :
    BialgHom.mapDomain f.hom (toConv u.hom.toAlgHom) =
      BialgHom.mapDomain f.hom (toConv s.hom.toAlgHom) := by
  rw [BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv_toAlgHom,
    ← _root_.CommHopfAlgCat.hom_comp, ← _root_.CommHopfAlgCat.hom_comp, h]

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

/-- The points of the kernel of `f` map to the identity. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_mapDomain_mkQuotient_kernelHopfIdeal_eq_one (f : H ⟶ K) {A : Type w} [CommRing A]
    [Algebra R A] (y : WithConv (_root_.CommHopfAlgCat.quotient K (kernelHopfIdeal f) →ₐ[R] A)) :
    BialgHom.mapDomain f.hom
      (BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient K (kernelHopfIdeal f)).hom y) = 1 :=
  congrFun (coe_quotientPointsHom K (kernelHopfIdeal f) (CommAlgCat.of R A)) y ▸
    mapDomain_quotientPointsHom_eq_one f le_rfl (CommAlgCat.of R A) y

/-- A homomorphism which factors through a closed subgroup kills the same points as its
factorization. -/
theorem mapDomain_eq_one_iff_of_mkQuotient_comp_eq {I : HopfIdeal R H}
    {f : _root_.CommHopfAlgCat.quotient H I ⟶ K} {g : H ⟶ K}
    (hfg : _root_.CommHopfAlgCat.mkQuotient H I ≫ f = g) {A : Type w} [CommRing A] [Algebra R A]
    (y : WithConv (K →ₐ[R] A)) :
    BialgHom.mapDomain f.hom y = 1 ↔ BialgHom.mapDomain g.hom y = 1 := by
  rw [← hfg, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    map_eq_one_iff _ (BialgHom.mapDomain_injective_of_surjective _
      (_root_.CommHopfAlgCat.mkQuotient_surjective H I))]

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
