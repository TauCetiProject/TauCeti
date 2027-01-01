/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality

/-!
# Points of homomorphisms from a closed subgroup

Let `I` be a Hopf ideal of a commutative Hopf algebra `H` over `R`. It cuts out a closed subgroup
`P` of the affine group `G = Spec H`. A homomorphism `P → M` of affine groups with coordinate map
`p : K ⟶ H ⧸ I` induces a homomorphism `P(A) → M(A)` for every commutative `R`-algebra `A`, with
`P(A)` realised as a subgroup of `G(A)`. For a parabolic subgroup `P`, the main case is the
projection onto its Levi quotient.

For a topology on `A`, `TauCeti.PointTopology.quotientPointsMap` is the same map as a continuous
homomorphism.

## Main declarations

* `TauCeti.CommHopfAlgCat.quotientPointsMap`: the homomorphism `P(A) → M(A)`.
* `TauCeti.CommHopfAlgCat.quotientPointsMap_comp`: composition with a homomorphism `M → M'`.
* `TauCeti.CommHopfAlgCat.quotientPointsMap_mem_quotientPointsSubgroup_iff`: inverse images of
  closed subgroups.
* `TauCeti.CommHopfAlgCat.ker_quotientPointsMap`: the kernel.
* `TauCeti.CommHopfAlgCat.quotientPointsMap_surjective_iff`,
  `TauCeti.CommHopfAlgCat.quotientPointsMap_surjective_of_comp_eq_id`: surjectivity.
-/

public section

open _root_.CommHopfAlgCat
open CategoryTheory WithConv

universe u v

namespace TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
  {H K : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H}

/-- Let `I` cut out a closed subgroup `P` of an affine group `G`, and let `p` be the coordinate map
of a homomorphism `P → M`. This is the homomorphism `P(A) → M(A)` that it induces, with `P(A)`
realised as a subgroup of `G(A)`. -/
noncomputable def quotientPointsMap (p : K ⟶ quotient H I) :
    quotientPointsSubgroup H I (CommAlgCat.of R A) →* WithConv (K →ₐ[R] A) :=
  (BialgHom.mapDomain p.hom).comp
    (quotientPointsSubgroupIso H I (CommAlgCat.of R A)).groupIsoToMulEquiv.symm.toMonoidHom

variable {A}

/-- The map on points is composition with `p`, after a point of `P(A)` in `G(A)` is regarded as a
point of the coordinate algebra of `P`. -/
theorem quotientPointsMap_apply (p : K ⟶ quotient H I)
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) :
    quotientPointsMap A p g = BialgHom.mapDomain p.hom (liftQuotientPoint H I (CommAlgCat.of R A) g
      ((mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) g).mp g.property)) :=
  -- The inverse of `groupIsoToMulEquiv` is the inverse of the isomorphism by definition.
  congrArg (BialgHom.mapDomain p.hom) (quotientPointsSubgroupIso_inv_apply H I _ g)

/-- To evaluate the image of a point `g` at a function `a` on `M`, evaluate `g`, as a point of the
coordinate algebra of `P`, at the pullback of `a`. -/
@[simp]
theorem quotientPointsMap_apply_apply (p : K ⟶ quotient H I)
    (g : quotientPointsSubgroup H I (CommAlgCat.of R A)) (a : K) :
    (quotientPointsMap A p g).ofConv a = (liftQuotientPoint H I (CommAlgCat.of R A) g
      ((mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) g).mp g.property)).ofConv
        (p.hom a) := by
  rw [quotientPointsMap_apply, BialgHom.mapDomain_apply]
  -- Both sides evaluate the composite of `p` and the point at `a`.
  exact AlgHom.comp_apply _ _ a

/-- The map `P(A) → M(A)` takes the point of `P` with coordinates `x` to the composite of `p` and
`x`. -/
@[simp]
theorem quotientPointsMap_quotientPointsHom (p : K ⟶ quotient H I)
    (x : WithConv (quotient H I →ₐ[R] A)) :
    quotientPointsMap A p ⟨quotientPointsHom H I (CommAlgCat.of R A) x,
      quotientPointsHom_mem_quotientPointsSubgroup H I (CommAlgCat.of R A) x⟩ =
      BialgHom.mapDomain p.hom x := by
  rw [quotientPointsMap_apply]
  exact congrArg _
    (quotientPointsHom_injective H I _ (quotientPointsHom_liftQuotientPoint H I _ _ _))

/-- The map on points of a composite `P → M → M'` is the composite of the maps on points. -/
theorem quotientPointsMap_comp {K' : _root_.CommHopfAlgCat.{v} R} (f : K' ⟶ K)
    (p : K ⟶ quotient H I) : quotientPointsMap A (f ≫ p) =
      (BialgHom.mapDomain f.hom).comp (quotientPointsMap A p) := by
  rw [quotientPointsMap, quotientPointsMap, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_assoc]

/-- The map `P(A) → M(A)` is surjective exactly when composition with `p` is, on the points of the
coordinate algebra of `P`. -/
theorem quotientPointsMap_surjective_iff (p : K ⟶ quotient H I) :
    Function.Surjective (quotientPointsMap A p) ↔
      Function.Surjective (BialgHom.mapDomain (A := A) p.hom) := by
  rw [quotientPointsMap, MonoidHom.coe_comp, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  exact (MulEquiv.surjective _).of_comp_iff _

/-- **Inverse images of closed subgroups.** Let `J` cut out a closed subgroup `Q` of `M`. The map
`P(A) → M(A)` takes a point `g` into `Q(A)` exactly when `g` is a point of the inverse image of `Q`
in `P`, viewed as a closed subgroup of `G`. -/
theorem quotientPointsMap_mem_quotientPointsSubgroup_iff (p : K ⟶ quotient H I)
    {J : HopfIdeal R K} {g : quotientPointsSubgroup H I (CommAlgCat.of R A)} :
    quotientPointsMap A p g ∈ quotientPointsSubgroup K J (CommAlgCat.of R A) ↔
      g.val ∈ quotientPointsSubgroup H ((J.map p.hom).comapOfSurjective (mkQuotient H I).hom
        (mkQuotient_surjective H I)) (CommAlgCat.of R A) := by
  have h := BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff
    (mkQuotient H I).hom (mkQuotient_surjective H I) (J.map p.hom) (CommAlgCat.of R A)
    (liftQuotientPoint H I (CommAlgCat.of R A) g
      ((mem_quotientPointsSubgroup_iff H I (CommAlgCat.of R A) g).mp g.property))
  rw [← coe_quotientPointsHom, quotientPointsHom_liftQuotientPoint] at h
  -- In `h` the Hopf algebras are rebundled, `.of R H` for `H`, which is `H` by definition.
  refine Iff.trans ?_ ((mem_quotientPointsSubgroup_map_iff p J _ _).symm.trans h.symm)
  rw [Hom.mapPointsFunctor_app_apply, quotientPointsMap_apply, BialgHom.mapDomain_apply]

/-- The kernel of `P(A) → M(A)` consists of the points of the kernel of `P → M`. -/
theorem ker_quotientPointsMap (p : K ⟶ quotient H I) :
    (quotientPointsMap A p).ker = (quotientPointsSubgroup H
      ((kernelHopfIdeal p).comapOfSurjective (mkQuotient H I).hom (mkQuotient_surjective H I))
        (CommAlgCat.of R A)).subgroupOf _ := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, kernelHopfIdeal_def]
  exact (mem_quotientPointsSubgroup_augmentation_iff K (CommAlgCat.of R A) _).symm.trans
    (quotientPointsMap_mem_quotientPointsSubgroup_iff p)

/-- If `P → M` has a section `M → P`, with coordinate map `q`, then `P(A) → M(A)` is surjective.
This applies to the projection of a parabolic subgroup onto a Levi factor. -/
theorem quotientPointsMap_surjective_of_comp_eq_id (p : K ⟶ quotient H I)
    {q : quotient H I ⟶ K} (hpq : p ≫ q = 𝟙 K) : Function.Surjective (quotientPointsMap A p) :=
  (quotientPointsMap_surjective_iff p).mpr fun y ↦ ⟨BialgHom.mapDomain q.hom y, by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hpq,
      hom_id_eq_bialgHom_id, BialgHom.mapDomain_id, MonoidHom.id_apply]⟩

end TauCeti.CommHopfAlgCat
