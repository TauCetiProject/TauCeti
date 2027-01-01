/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Exact
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.GroupAction.TypeTags
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.WithConv
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Obstruction
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Galois cohomology along central extensions and central isogenies

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups over a field `k`, with `N` smooth
and central, such that the absolute Galois group acts continuously on the discrete group `G(kˢ)` of
points over a separable closure `kˢ`. This holds for instance if `G` is of finite type. The points
over `kˢ` form a central extension of discrete groups with an action of the Galois group, so the
obstruction to lifting a class of `H¹(k, Q)` to `H¹(k, G)` lies in `H²(k, N)`. If `H²(k, N)`
vanishes, then `H¹(k, G) → H¹(k, Q)` is surjective.

If `N` is finite, `N(kˢ)` is a finite group, so `H²(k, N)` vanishes as soon as the absolute Galois
group has `p`-cohomological dimension at most one for every prime `p` which is the order of an
element of `N(kˢ)`, in particular if it has cohomological dimension at most one. Hence, over such a
field and for `G` as above, `H¹` is surjective along every central isogeny `G → Q` with étale kernel
`N`, and the triviality of `H¹` passes from `G` to its quotients by finite étale central subgroups
`N`. In characteristic zero the kernel of an isogeny is always étale
(`TauCeti.CommHopfAlgCat.IsIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_charZero`).

In coordinate Hopf algebras arrows reverse: the quotient map `G → Q` is a morphism `p : Q ⟶ G`.

## Main results

* `TauCeti.CommHopfAlgCat.IsShortExact.galoisH1Map_surjective_of_subsingleton_H2`: if `N` is smooth
  and central, `H²(k, N)` is trivial and the Galois action on `G(kˢ)` is continuous, then
  `H¹(k, G) → H¹(k, Q)` is surjective.
* `TauCeti.GaloisPoints.subsingleton_H2_of_forall_orderOf_eq`: `H²(k, N)` is trivial for a finite
  commutative `N` if `cd_p ≤ 1` for the primes `p` which are orders of elements of `N(kˢ)`.
* `TauCeti.CommHopfAlgCat.IsCentralIsogeny.galoisH1Map_surjective_of_forall_orderOf_eq`: under the
  same condition on the kernel `N`, `H¹` is surjective along a central isogeny `G → Q` with étale
  kernel if the Galois action on `G(kˢ)` is continuous.
* `TauCeti.CommHopfAlgCat.IsCentralIsogeny.subsingleton_galoisH1_of_forall_orderOf_eq`: under these
  conditions, `Q` has trivial `H¹` if `G` does.
* `TauCeti.GaloisPoints.subsingleton_H2_of_moduleFinite`,
  `TauCeti.CommHopfAlgCat.IsCentralIsogeny.galoisH1Map_surjective` and
  `TauCeti.CommHopfAlgCat.IsCentralIsogeny.subsingleton_galoisH1`: the same over a field of
  cohomological dimension at most one.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.7 and III.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

namespace CommHopfAlgCat.IsShortExact

/-- **Lifting classes through a central extension of affine groups.** Let `1 → N → G → Q → 1` be a
short exact sequence of affine groups over a field, with `N` smooth and central, such that the
Galois action on `G(kˢ)` is continuous, for instance with `G` of finite type. If `H²(k, N)` is
trivial, then `H¹(k, G) → H¹(k, Q)` is surjective. -/
theorem galoisH1Map_surjective_of_subsingleton_H2 {k : Type u} [Field k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i)
    (hc : (kernelHopfIdeal p).IsCentral) [Algebra.Smooth k N]
    [ContinuousSMul (AbsoluteGaloisGroup k) (GaloisPoints k G (SeparableClosure k))]
    [Coalgebra.IsCocomm k N]
    [Subsingleton (ContCohomology.H2 (AbsoluteGaloisGroup k)
      (Additive (GaloisPoints k N (SeparableClosure k))))] :
    Function.Surjective (GaloisH1.map p.hom) := by
  have hE := (h.isGroupExtension_galoisPoints (SeparableClosure k)).comp_continuousMulEquiv
    (ContinuousMulEquiv.multiplicativeAdditive _) fun σ z ↦ by simp
  rw [GaloisH1.map_def]
  refine hE.map_surjective_of_subsingleton_H2 ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact h.range_galoisPointsMap_le_center hc (SeparableClosure k) ⟨_, rfl⟩
  · -- The points of `Q` are discrete, so every set-theoretic section is continuous.
    exact NonabelianH1.Cocycle.exists_continuous_lift_of_rightInverse
      continuous_of_discreteTopology (Function.rightInverse_surjInv hE.surjective)

end CommHopfAlgCat.IsShortExact

variable {k : Type u} [Field k]

/-- **`H²` of a finite commutative group scheme.** Let `N` be a finite commutative group scheme over
a field `k` such that the absolute Galois group of `k` has `p`-cohomological dimension at most one
for every prime `p` which is the order of an element of `N(kˢ)`. Then `H²(k, N)` is trivial. -/
theorem GaloisPoints.subsingleton_H2_of_forall_orderOf_eq (N : Type u) [CommRing N]
    [_root_.HopfAlgebra k N] [Coalgebra.IsCocomm k N] [Module.Finite k N]
    (hcd : ∀ p : ℕ, p.Prime → (∃ x : GaloisPoints k N (SeparableClosure k), orderOf x = p) →
      cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup k) ≤ 1) :
    Subsingleton (ContCohomology.H2 (AbsoluteGaloisGroup k)
      (Additive (GaloisPoints k N (SeparableClosure k)))) :=
  have : Finite (GaloisPoints k N (SeparableClosure k)) :=
    .of_equiv _ (GaloisPoints.equiv k _ _).toEquiv
  isAddTorsion_of_finite.subsingleton_H2_of_forall_addOrderOf_eq fun p hp ⟨x, hx⟩ ↦
    hcd p hp ⟨x.toMul, by rw [← hx, ← addOrderOf_ofMul_eq_orderOf, ofMul_toMul]⟩

/-- **`H²` of a finite commutative group scheme over a field of cohomological dimension at most
one.** Over such a field `k`, `H²(k, N)` is trivial for every finite commutative group scheme
`N`. -/
theorem GaloisPoints.subsingleton_H2_of_moduleFinite
    (hcd : cohomologicalDimension.{u} (AbsoluteGaloisGroup k) ≤ 1) (N : Type u) [CommRing N]
    [_root_.HopfAlgebra k N] [Coalgebra.IsCocomm k N] [Module.Finite k N] :
    Subsingleton (ContCohomology.H2 (AbsoluteGaloisGroup k)
      (Additive (GaloisPoints k N (SeparableClosure k)))) :=
  GaloisPoints.subsingleton_H2_of_forall_orderOf_eq N fun p hp _ ↦
    (cohomologicalDimensionAt_le_cohomologicalDimension p _ hp).trans hcd

namespace CommHopfAlgCat.IsCentralIsogeny

variable {Q G : _root_.CommHopfAlgCat.{u} k} {f : Q ⟶ G} (hf : IsCentralIsogeny f)
  [ContinuousSMul (AbsoluteGaloisGroup k) (GaloisPoints k G (SeparableClosure k))]
  [Algebra.Etale k (G ⧸ (kernelHopfIdeal f).toIdeal)]

include hf

section Prime

variable (hcd : ∀ p : ℕ, p.Prime →
  (∃ x : GaloisPoints k (G ⧸ (kernelHopfIdeal f).toIdeal) (SeparableClosure k), orderOf x = p) →
    cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup k) ≤ 1)

include hcd

/-- **`H¹` is surjective along central isogenies.** Let `G → Q` be a central isogeny with étale
kernel `N` over a field `k` such that the absolute Galois group of `k` has `p`-cohomological
dimension at most one for every prime `p` which is the order of an element of `N(kˢ)`. If the Galois
action on `G(kˢ)` is continuous, for instance if `G` is of finite type, then `H¹(k, G) → H¹(k, Q)`
is surjective. -/
theorem galoisH1Map_surjective_of_forall_orderOf_eq :
    Function.Surjective (GaloisH1.map f.hom) := by
  have := hf.isCocomm_quotient_kernelHopfIdeal
  have := moduleFinite_quotient_kernelHopfIdeal hf.finite
  have := GaloisPoints.subsingleton_H2_of_forall_orderOf_eq
    (CommHopfAlgCat.quotient G (kernelHopfIdeal f)) hcd
  exact (isShortExact_mkQuotient_kernelHopfIdeal f
    hf.faithfullyFlat).galoisH1Map_surjective_of_subsingleton_H2 hf.isCentral_kernelHopfIdeal

/-- **Triviality of `H¹` passes along central isogenies.** Let `G → Q` be a central isogeny with
étale kernel `N` over a field `k` such that the absolute Galois group of `k` has `p`-cohomological
dimension at most one for every prime `p` which is the order of an element of `N(kˢ)`, and such that
the Galois action on `G(kˢ)` is continuous, for instance with `G` of finite type. If `H¹(k, G)` is
trivial, then so is `H¹(k, Q)`. -/
theorem subsingleton_galoisH1_of_forall_orderOf_eq [Subsingleton (GaloisH1 k G)] :
    Subsingleton (GaloisH1 k Q) :=
  (hf.galoisH1Map_surjective_of_forall_orderOf_eq hcd).subsingleton

end Prime

variable (hcd : cohomologicalDimension.{u} (AbsoluteGaloisGroup k) ≤ 1)

include hcd

/-- **`H¹` is surjective along central isogenies** `G → Q` with étale kernel over a field whose
absolute Galois group has cohomological dimension at most one, if the Galois action on `G(kˢ)` is
continuous, for instance if `G` is of finite type. -/
theorem galoisH1Map_surjective : Function.Surjective (GaloisH1.map f.hom) :=
  hf.galoisH1Map_surjective_of_forall_orderOf_eq fun p hp _ ↦
    (cohomologicalDimensionAt_le_cohomologicalDimension p _ hp).trans hcd

/-- **Triviality of `H¹` passes along central isogenies** `G → Q` with étale kernel over a field
whose absolute Galois group has cohomological dimension at most one, if the Galois action on
`G(kˢ)` is continuous, for instance if `G` is of finite type. -/
theorem subsingleton_galoisH1 [Subsingleton (GaloisH1 k G)] : Subsingleton (GaloisH1 k Q) :=
  (hf.galoisH1Map_surjective hcd).subsingleton

end CommHopfAlgCat.IsCentralIsogeny

end TauCeti
