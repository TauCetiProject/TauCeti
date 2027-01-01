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
and central and `G` of finite type. The points over a separable closure `kˢ` form a central
extension of discrete groups with a continuous action of the absolute Galois group, so the
obstruction to lifting a class of `H¹(k, Q)` to `H¹(k, G)` lies in `H²(k, N)`. If `H²(k, N)`
vanishes, then `H¹(k, G) → H¹(k, Q)` is surjective.

If `N` is finite, `N(kˢ)` is a finite group, so `H²(k, N)` vanishes as soon as the absolute Galois
group has cohomological dimension at most one. Hence, over such a field, `H¹` is surjective along
every central isogeny with étale kernel, and the triviality of `H¹` passes from a group to its
quotients by finite étale central subgroups. In characteristic zero the kernel of an isogeny is
always étale (`TauCeti.CommHopfAlgCat.IsIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_charZero`).

In coordinate Hopf algebras arrows reverse: the quotient map `G → Q` is a morphism `p : Q ⟶ G`.

## Main results

* `TauCeti.CommHopfAlgCat.IsShortExact.galoisH1Map_surjective_of_subsingleton_H2`: if `N` is smooth
  and central and `H²(k, N)` is trivial, then `H¹(k, G) → H¹(k, Q)` is surjective.
* `TauCeti.GaloisPoints.subsingleton_H2_of_moduleFinite`: over a field of cohomological dimension at
  most one, `H²(k, N)` is trivial for every finite commutative `N`.
* `TauCeti.CommHopfAlgCat.IsCentralIsogeny.galoisH1Map_surjective`: over such a field, `H¹` is
  surjective along a central isogeny with étale kernel.
* `TauCeti.CommHopfAlgCat.IsCentralIsogeny.subsingleton_galoisH1`: over such a field, the target of
  a central isogeny with étale kernel has trivial `H¹` if the source does.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.7 and III.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

namespace CommHopfAlgCat.IsShortExact

/-- If the kernel of `G → Q` is a central subgroup scheme, the points of `N` are central in those of
`G`, over every value algebra. -/
theorem range_galoisPointsMap_le_center {k : Type u} [CommRing k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i)
    (hc : (kernelHopfIdeal p).IsCentral) (L : Type w) [CommRing L] [Algebra k L] :
    (GaloisPoints.map L i.hom).toMonoidHom.range ≤ Subgroup.center (GaloisPoints k G L) := by
  rintro _ ⟨n, rfl⟩
  have hn : GaloisPoints.map L p.hom (GaloisPoints.map L i.hom n) = 1 := by
    obtain ⟨n, rfl⟩ := (GaloisPoints.equiv k N L).surjective n
    rw [GaloisPoints.map_equiv, GaloisPoints.map_equiv, h.mapDomain_hom_mapDomain_hom_eq_one,
      map_one]
  exact G.range_quotientGaloisPointsHom_le_center _ L hc
    ((G.mem_range_quotientGaloisPointsHom_iff _ L _).2
      ((_root_.CommHopfAlgCat.galoisPointsMap_eq_one_iff L p _).1 hn))

/-- **Lifting classes through a central extension of affine groups.** Let `1 → N → G → Q → 1` be a
short exact sequence of affine groups over a field, with `N` smooth and central and `G` of finite
type. If `H²(k, N)` is trivial, then `H¹(k, G) → H¹(k, Q)` is surjective. -/
theorem galoisH1Map_surjective_of_subsingleton_H2 {k : Type u} [Field k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i)
    (hc : (kernelHopfIdeal p).IsCentral) [Algebra.Smooth k N] [Algebra.FiniteType k G]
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

/-- **`H²` of a finite commutative group scheme.** Over a field `k` whose absolute Galois group has
cohomological dimension at most one, `H²(k, N)` is trivial for every finite commutative group scheme
`N`. -/
theorem GaloisPoints.subsingleton_H2_of_moduleFinite
    (hcd : cohomologicalDimension.{u} (AbsoluteGaloisGroup k) ≤ 1) (N : Type u) [CommRing N]
    [_root_.HopfAlgebra k N] [Coalgebra.IsCocomm k N] [Module.Finite k N] :
    Subsingleton (ContCohomology.H2 (AbsoluteGaloisGroup k)
      (Additive (GaloisPoints k N (SeparableClosure k)))) :=
  have : Finite (GaloisPoints k N (SeparableClosure k)) :=
    .of_equiv _ (GaloisPoints.equiv k _ _).toEquiv
  subsingleton_H2_of_cohomologicalDimension_le_one hcd isAddTorsion_of_finite

namespace CommHopfAlgCat.IsCentralIsogeny

variable {Q G : _root_.CommHopfAlgCat.{u} k} {f : Q ⟶ G} (hf : IsCentralIsogeny f)
  [Algebra.FiniteType k G] [Algebra.Etale k (G ⧸ (kernelHopfIdeal f).toIdeal)]
  (hcd : cohomologicalDimension.{u} (AbsoluteGaloisGroup k) ≤ 1)

include hf hcd

/-- **`H¹` is surjective along central isogenies.** Let `G → Q` be a central isogeny with étale
kernel over a field whose absolute Galois group has cohomological dimension at most one. Then
`H¹(k, G) → H¹(k, Q)` is surjective. -/
theorem galoisH1Map_surjective : Function.Surjective (GaloisH1.map f.hom) := by
  have := hf.isCocomm_quotient_kernelHopfIdeal
  have := moduleFinite_quotient_kernelHopfIdeal hf.finite
  have := GaloisPoints.subsingleton_H2_of_moduleFinite hcd
    (CommHopfAlgCat.quotient G (kernelHopfIdeal f))
  exact (isShortExact_mkQuotient_kernelHopfIdeal f
    hf.faithfullyFlat).galoisH1Map_surjective_of_subsingleton_H2 hf.isCentral_kernelHopfIdeal

/-- **Triviality of `H¹` passes along central isogenies.** Let `G → Q` be a central isogeny with
étale kernel over a field whose absolute Galois group has cohomological dimension at most one. If
`H¹(k, G)` is trivial, then so is `H¹(k, Q)`. -/
theorem subsingleton_galoisH1 [Subsingleton (GaloisH1 k G)] : Subsingleton (GaloisH1 k Q) :=
  (hf.galoisH1Map_surjective hcd).subsingleton

end CommHopfAlgCat.IsCentralIsogeny

end TauCeti
