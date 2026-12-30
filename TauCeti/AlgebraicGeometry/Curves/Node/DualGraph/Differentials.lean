/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Components
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Genus
public import TauCeti.AlgebraicGeometry.Curves.Node.Normalization.Differentials
import TauCeti.AlgebraicGeometry.Curves.Differentials

/-!
# Differentials of the normalization twisted by the points over the nodes: degrees

Let `X` be a prestable curve over a separably closed field `K` and `ν : X^ν ⟶ X` the blowup
of its singular subscheme, the normalization of `X`. Let `D` be the divisor of the points of `X^ν`
over the nodes. This file computes the degree of `[Ω_{X^ν/K}] · [𝒪(D)]` on the components of
`X^ν`, and so that of every class `a` of a line bundle on `X` with `ν^* a = [Ω_{X^ν/K}] · [𝒪(D)]`.
The class of an invertible sheaf `L` on `X` satisfies this identity if there is a morphism
`Ω_{X/K} ⟶ L` whose cokernel has zeroth Fitting ideal the ideal of the singular subscheme
(`AlgebraicGeometry.Scheme.pullback_blowupToBase_singularLocus_mk`). On a component `v` of `X^ν`,
a smooth proper curve of genus `g(v)`, the class `a` has degree

`deg (ν^* a |_v) = 2 g(v) - 2 + #(points of v over the nodes)`,

since `Ω_{X^ν/K}` restricts to the canonical sheaf of `v`, of degree `2 g(v) - 2`, and the degree
of `𝒪(D)` on `v` is the number of points of `v` over the nodes
(`AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_blowupExceptionalClass`). The number
of points of `v` over the nodes is the valence of `v` in the dual graph of `X`, so the degree is
the log-canonical degree of the vertex `v` less its number of markings. The degrees on the
components add up to `2 pₐ(X) - 2`.

For two lines meeting in one node the degree of `a` is `-1` on each line, and for an irreducible
curve of geometric genus zero with one node it is `0`.

The sources state these degrees for the dualizing sheaf of `X`. This file does not construct that
sheaf and does not prove that its class satisfies the identity above.

## Main results

* `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_mk_relativeDifferentials`: the
  sheaf of differentials of `X^ν` has degree `2 g(v) - 2` on the component `v`, over any field
  over which `v` is geometrically connected.
* `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_comp_blowupToBase_of_pullback_eq`:
  the degree formula above, and
  `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_comp_blowupToBase_mk`, the same
  for an invertible sheaf `L` with a morphism `Ω_{X/K} ⟶ L` whose cokernel has zeroth Fitting
  ideal the ideal of the nodes.
* `AlgebraicGeometry.Scheme.intersectionNumber_blowupComponent_eq_logCanonicalDegree_sub`: the
  degree on the component of a vertex `w` of the dual graph is
  `TauCeti.DualGraph.logCanonicalDegree` of `w` less the number of markings on `w`.
* `AlgebraicGeometry.Scheme.sum_intersectionNumber_blowupComponent_of_pullback_eq`: the degrees on
  the components add up to `2 pₐ(X) - 2`.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ.
  Math. IHÉS 36 (1969), §1 (the dualizing sheaf of a nodal curve on a component of the
  normalization is the canonical sheaf twisted by the points over the nodes; Theorem 1.2,
  p. 77, uses the resulting degrees).
* E. Arbarello, M. Cornalba and P. Griffiths, *Geometry of Algebraic Curves*, Volume II,
  Chapter X (the degree `2 g_v - 2 + l_v` of the dualizing sheaf on a component with
  `l_v` points over the nodes, and the total degree `2 pₐ - 2`).
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 10.3 (the
  restriction of the dualizing sheaf of a semistable curve to a component).
* The Stacks Project, Section 53.19, Tag 0C46 (nodal curves).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))] [(X.singularLocus K).blowup.Over (Spec (.of K))]
  [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))]

/-- **The degree of the differentials on a component of the normalization.** For a prestable
curve `X` over a field `K` with normalization `X^ν`, the invertible sheaf `Ω_{X^ν/K}` has degree
`2 g(v) - 2` on a geometrically connected component `v` of `X^ν` of genus `g(v)`: it restricts to
the sheaf of differentials of `v`. -/
@[simp]
theorem intersectionNumber_blowupComponent_mk_relativeDifferentials
    (v : irreducibleComponents (X.singularLocus K).blowup)
    [GeometricallyConnected ((X.blowupComponent v).toScheme ↘ Spec (.of K))] :
    LineBundleClass.intersectionNumber K (X.blowupComponent v).ι
        (LineBundleClass.mk ⟨(X.singularLocus K).blowup.relativeDifferentials K,
          X.isInvertible_relativeDifferentials_blowup_singularLocus
            PrestableFamily.atWorstNodalOfRelativeDimensionOne⟩) =
      2 * ((X.blowupComponent v).toScheme.genus K : ℤ) - 2 := by
  have : (X.blowupComponent v).ι.IsOver (Spec (.of K)) :=
    ⟨by rw [X.blowupComponent_over, comp_over (X.singularLocus K).blowupToBase (Spec (.of K))]⟩
  rw [LineBundleClass.intersectionNumber_mk,
    ← eulerDegree_relativeDifferentials_of_smooth (k := K) (X := (X.blowupComponent v).toScheme)]
  exact InvertibleSheaf.eulerDegree_congr K
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      asIso (cotangentMap K (X.blowupComponent v).ι) ≪≫
      eqToIso (InvertibleSheaf.relativeDifferentials_obj K _).symm)

variable {a : LineBundleClass X}

/-- **The degree on a component of a class that pulls back to the twisted differentials.** Let `X`
be a prestable curve over a separably closed field `K`, `ν : X^ν ⟶ X` its normalization with
exceptional divisor `D`, and `a` the class of a line bundle on `X` with
`ν^* a = [Ω_{X^ν/K}] · [𝒪(D)]`. On a component `v` of `X^ν` of genus `g(v)` the class `a` has
degree `2 g(v) - 2 + n`, where `n` is the number of points of `v` over the nodes of `X`. -/
theorem intersectionNumber_blowupComponent_comp_blowupToBase_of_pullback_eq [IsSepClosed K]
    (ha : LineBundleClass.pullback (X.singularLocus K).blowupToBase a =
      LineBundleClass.mk ⟨(X.singularLocus K).blowup.relativeDifferentials K,
          X.isInvertible_relativeDifferentials_blowup_singularLocus
            PrestableFamily.atWorstNodalOfRelativeDimensionOne⟩ *
        (X.singularLocus K).blowupExceptionalClass)
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) a =
      2 * ((X.blowupComponent v).toScheme.genus K : ℤ) - 2 +
        Nat.card ↥((v : Set (X.singularLocus K).blowup) ∩
          (X.singularLocus K).blowupToBase ⁻¹' ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) := by
  rw [← LineBundleClass.intersectionNumber_pullback, ha,
    LineBundleClass.intersectionNumber_mul_of_isIntegral,
    X.intersectionNumber_blowupComponent_mk_relativeDifferentials v,
    X.intersectionNumber_blowupComponent_blowupExceptionalClass v]

omit [(X.singularLocus K).blowup.Over (Spec (.of K))]
  [(X.singularLocus K).blowupToBase.IsOver (Spec (.of K))] in
/-- **The degree on a component of an invertible sheaf with a morphism from the differentials.**
Let `X` be a prestable curve over a separably closed field `K` with normalization `ν : X^ν ⟶ X`,
`L` an invertible sheaf on `X` and `c : Ω_{X/K} ⟶ L` a morphism such that the zeroth Fitting ideal
of its cokernel is the ideal of the singular subscheme. On a component `v` of `X^ν` of genus `g(v)`
the sheaf `L` has degree `2 g(v) - 2 + n`, where `n` is the number of points of `v` over the nodes
of `X`. -/
theorem intersectionNumber_blowupComponent_comp_blowupToBase_mk [IsSepClosed K]
    (L : InvertibleSheaf X) (c : X.relativeDifferentials K ⟶ L.obj)
    (hc : (cokernel c).fittingIdeal
      (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 =
        X.singularLocus K)
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) (LineBundleClass.mk L) =
      2 * ((X.blowupComponent v).toScheme.genus K : ℤ) - 2 +
        Nat.card ↥((v : Set (X.singularLocus K).blowup) ∩
          (X.singularLocus K).blowupToBase ⁻¹' ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) := by
  let := X.singularLocusBlowupOver K
  have := X.isOver_blowupToBase_singularLocus (K := K)
  exact X.intersectionNumber_blowupComponent_comp_blowupToBase_of_pullback_eq
    (X.pullback_blowupToBase_singularLocus_mk
      PrestableFamily.atWorstNodalOfRelativeDimensionOne L c hc) v

variable {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- Let `X` be a prestable curve over a separably closed field `K`, `ν : X^ν ⟶ X` its
normalization with exceptional divisor `D`, and `a` the class of a line bundle on `X` with
`ν^* a = [Ω_{X^ν/K}] · [𝒪(D)]`. On the component of `X^ν` of a vertex `w` of the dual graph of
`X` the class `a` has degree `2 g(w) - 2 + val(w)`. -/
theorem intersectionNumber_blowupComponent_eq_two_mul_genus_sub_two_add_valence [IsSepClosed K]
    (ha : LineBundleClass.pullback (X.singularLocus K).blowupToBase a =
      LineBundleClass.mk ⟨(X.singularLocus K).blowup.relativeDifferentials K,
          X.isInvertible_relativeDifferentials_blowup_singularLocus
            PrestableFamily.atWorstNodalOfRelativeDimensionOne⟩ *
        (X.singularLocus K).blowupExceptionalClass)
    (w : (X.dualGraph p).Vertex) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
        a =
      2 * ((X.dualGraph p).genus w : ℤ) - 2 + (X.dualGraph p).valence w := by
  rw [X.intersectionNumber_blowupComponent_comp_blowupToBase_of_pullback_eq ha,
    X.natCard_inter_preimage_compl_smoothLocus_eq_valence p, Equiv.symm_apply_apply,
    X.dualGraph_genus p w]

/-- **Comparison with the log-canonical degree of the dual graph.** Let `X` be a prestable
curve over a separably closed field `K` with marked points `p` in its smooth locus,
`ν : X^ν ⟶ X` its normalization with exceptional divisor `D`, and `a` the class of a line bundle
on `X` with `ν^* a = [Ω_{X^ν/K}] · [𝒪(D)]`. On the component of `X^ν` of a vertex `w` of the dual
graph of `X` the class `a` has degree the log-canonical degree `2 g(w) - 2 + val(w) + n(w)` of
`w` less the number `n(w)` of markings on `w`. -/
theorem intersectionNumber_blowupComponent_eq_logCanonicalDegree_sub [IsSepClosed K] [Fintype ι]
    (ha : LineBundleClass.pullback (X.singularLocus K).blowupToBase a =
      LineBundleClass.mk ⟨(X.singularLocus K).blowup.relativeDifferentials K,
          X.isInvertible_relativeDifferentials_blowup_singularLocus
            PrestableFamily.atWorstNodalOfRelativeDimensionOne⟩ *
        (X.singularLocus K).blowupExceptionalClass)
    (w : (X.dualGraph p).Vertex) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
        a =
      (X.dualGraph p).logCanonicalDegree w - (X.dualGraph p).numMarkings w := by
  rw [X.intersectionNumber_blowupComponent_eq_two_mul_genus_sub_two_add_valence p ha,
    DualGraph.logCanonicalDegree_def]
  ring

/-- Let `X` be a prestable curve over a separably closed field `K` without marked points,
`ν : X^ν ⟶ X` its normalization with exceptional divisor `D`, and `a` the class of a line bundle
on `X` with `ν^* a = [Ω_{X^ν/K}] · [𝒪(D)]`. On the component of `X^ν` of a vertex `w` of the dual
graph of `X` the class `a` has degree the log-canonical degree of `w`. -/
theorem intersectionNumber_blowupComponent_eq_logCanonicalDegree [IsSepClosed K] [Fintype ι]
    [IsEmpty ι]
    (ha : LineBundleClass.pullback (X.singularLocus K).blowupToBase a =
      LineBundleClass.mk ⟨(X.singularLocus K).blowup.relativeDifferentials K,
          X.isInvertible_relativeDifferentials_blowup_singularLocus
            PrestableFamily.atWorstNodalOfRelativeDimensionOne⟩ *
        (X.singularLocus K).blowupExceptionalClass)
    (w : (X.dualGraph p).Vertex) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
        a =
      (X.dualGraph p).logCanonicalDegree w := by
  rw [X.intersectionNumber_blowupComponent_eq_logCanonicalDegree_sub p ha,
    DualGraph.numMarkings_of_isEmpty, Nat.cast_zero, sub_zero]

/-- **The sum of the degrees on the components.** Let `X` be a prestable curve over a separably
closed field `K`, `ν : X^ν ⟶ X` its normalization with exceptional divisor `D`, and `a` the class
of a line bundle on `X` with `ν^* a = [Ω_{X^ν/K}] · [𝒪(D)]`. The degrees of `a` on the components
of `X^ν` add up to `2 pₐ(X) - 2`, where `pₐ(X) = dim_K H¹(X, 𝒪_X)`. -/
theorem sum_intersectionNumber_blowupComponent_of_pullback_eq [IsSepClosed K]
    (ha : LineBundleClass.pullback (X.singularLocus K).blowupToBase a =
      LineBundleClass.mk ⟨(X.singularLocus K).blowup.relativeDifferentials K,
          X.isInvertible_relativeDifferentials_blowup_singularLocus
            PrestableFamily.atWorstNodalOfRelativeDimensionOne⟩ *
        (X.singularLocus K).blowupExceptionalClass) :
    ∑ w : (X.dualGraph p).Vertex, LineBundleClass.intersectionNumber K
        ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
        a = 2 * (X.genus K : ℤ) - 2 := by
  let q : PEmpty.{1} → (X ↘ Spec (.of K)).smoothLocus := PEmpty.elim
  -- The dual graphs with markings `p` and without markings have the same vertices.
  rw [Fintype.sum_equiv ((X.dualGraphVertexEquiv p).trans (X.dualGraphVertexEquiv q).symm) _
    (X.dualGraph q).logCanonicalDegree fun w ↦ by
      rw [← X.intersectionNumber_blowupComponent_eq_logCanonicalDegree q ha, Equiv.trans_apply,
        Equiv.apply_symm_apply],
    DualGraph.sum_logCanonicalDegree, Fintype.card_eq_zero, Nat.cast_zero, add_zero,
    X.genus_eq_arithmeticGenus_dualGraph q]

end AlgebraicGeometry.Scheme
