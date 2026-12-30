/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Components
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization.Vanishing
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ClosedPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology

/-!
# Degree bounds for vanishing and global generation on a prestable curve

Let `X` be a prestable curve over a separably closed field `K`, with normalization
`ν : X^ν ⟶ X`, the blowup of its singular subscheme, and let `L` be a line bundle on `X`. For a
component `v` of `X^ν` write `g(v)` for its genus, `val(v)` for the number of points of `v` over
the nodes, the valence of `v` in the dual graph of `X`, and `deg_v L` for the degree of `ν^* L`
on `v`. If `deg_v L > 2 g(v) - 2 + val(v)` for every `v`, then `H¹(X, L) = 0`. If `K` is
algebraically closed and `deg_v L ≥ 2 g(v) + val(v)` for every `v`, then `L` is globally generated.

The number `d(v) = 2 g(v) - 2 + val(v)` is the degree on `v` of the dualizing sheaf `ω` of `X`. If
`X` is stable, then `d(v) ≥ 1` for every `v`, so `m d(v) > d(v)` for `m ≥ 2` and
`m d(v) ≥ d(v) + 2` for `m ≥ 3`: the bounds are those needed for `H¹(X, ω^m) = 0`, respectively for
`ω^m` to be globally generated. The genus and the valence are read off the dual graph
`AlgebraicGeometry.Scheme.dualGraph` of `X` with any family `p` of marked points, finite or not, and
do not depend on `p`.

More generally, if `deg_v L > 0` and `deg_v L ≥ d(v)` for every `v`, then `m deg_v L > d(v)` for
`m ≥ 2` and `m deg_v L ≥ d(v) + 2` for `m ≥ 3`. So `H¹(X, L^{⊗m}) = 0` for `m ≥ 2` and, if `K` is
algebraically closed, `L^{⊗m}` is globally generated for `m ≥ 3`.

On a smooth curve these are the classical bounds `deg L > 2g - 2` and `deg L ≥ 2g`. Neither bound
can be lowered in general: the dualizing sheaf of a connected `X` has `H¹` not zero, and on an
irreducible cubic with one node, where `2 g(v) + val(v) = 2`, the sections of a line bundle of
degree one all vanish at one point.

Both hypotheses of the statement on powers are needed. On a smooth curve of genus three,
`L = 𝒪(x)` has positive degree and `H¹(X, L^{⊗2}) ≠ 0`. On the projective line, `L = 𝒪(-1)` has
degree at least `2 g - 2 = -2` and `H¹(X, L^{⊗2}) ≠ 0`.

## The proofs

Let `J` be the ideal of the points of `X^ν` over the nodes. For the first statement it suffices that
`H¹(X^ν, ν^* L ⊗ J) = 0`, which holds on each component by the case of a smooth curve, since
`ν^* L ⊗ J` has degree `deg_v L - val(v)` on `v`. The same vanishing shows that no node is a base
point of `L`. The ideal of a closed point `x` of the smooth locus has degree `-1` on one component
and `0` on the others if `K` is algebraically closed, so `H¹(X, L(-x)) = 0` by the first statement.

## Main results

* `AlgebraicGeometry.Scheme.subsingleton_cohomology_one_of_two_mul_genus_sub_two_add_valence_lt`:
  vanishing of `H¹` above the degrees `2 g(v) - 2 + val(v)`, over a separably closed field.
* `Scheme.subsingleton_cohomology_one_objTensorPow_of_two_mul_genus_sub_two_add_valence_le`:
  vanishing of `H¹` of the powers `L^{⊗m}`, `m ≥ 2`, over a separably closed field.
* `AlgebraicGeometry.Scheme.isGloballyGenerated_of_two_mul_genus_add_valence_le`: global
  generation from the degrees `2 g(v) + val(v)` on, over an algebraically closed field.
* `Scheme.isGloballyGenerated_objTensorPow_of_two_mul_genus_sub_two_add_valence_le`: global
  generation of the powers `L^{⊗m}`, `m ≥ 3`, over an algebraically closed field.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), Theorem 1.2, pp. 77–78: the vanishing of `H¹` and the global
  generation of the powers of the dualizing sheaf of a stable curve, proved on the normalization.
* E. Arbarello, M. Cornalba and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*,
  Chapter X: line bundles on a nodal curve whose degrees on the components are large.
* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Corollary 3.2: on a smooth curve of genus `g` a
  divisor of degree at least `2g` has no base points.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))] {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

section Vanishing

variable [IsSepClosed K]

/-- **Vanishing of `H¹` on the normalization.** Let `X` be a prestable curve over a separably
closed field and `N` a line bundle on its normalization `X^ν`. If the degree of `N` on every
component `w` of `X^ν` is larger than `2 g(w) - 2`, then `H¹(X^ν, N) = 0`. -/
theorem subsingleton_cohomology_one_blowup_of_two_mul_genus_sub_two_lt
    (N : InvertibleSheaf (X.singularLocus K).blowup)
    (h : ∀ w : (X.dualGraph p).Vertex, 2 * ((X.dualGraph p).genus w : ℤ) - 2 <
      LineBundleClass.intersectionNumber K (X.blowupComponent (X.dualGraphVertexEquiv p w)).ι
        (LineBundleClass.mk N)) :
    Subsingleton (Cohomology N.obj 1) := by
  let := X.singularLocusBlowupOver K
  let e := X.dualGraphVertexEquiv p
  have := Fintype.ofEquiv _ e
  -- `X^ν` is the disjoint union of its components, each a smooth proper curve.
  rw [(cohomologyClopenCoverLinearEquiv _ K (X.iSup_blowupComponent_eq_top K)
    (X.pairwise_disjoint_blowupComponent K) N.obj 1).toEquiv.subsingleton_congr]
  have (v : irreducibleComponents (X.singularLocus K).blowup) : Subsingleton (Cohomology
      ((Modules.restrictFunctor (X.blowupComponent v).ι).obj N.obj) 1) := by
    rw [Modules.subsingleton_cohomology_congr
      ((Modules.restrictFunctorIsoPullback (X.blowupComponent v).ι).app N.obj) 1,
      ← InvertibleSheaf.pullback_obj_obj]
    refine
      InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
        (k := K) ((InvertibleSheaf.pullback (X.blowupComponent v).ι).obj N) ?_
    have hv := h (e.symm v)
    rwa [X.dualGraph_genus, e.apply_symm_apply, LineBundleClass.intersectionNumber_mk,
      Scheme.genus_def] at hv
  infer_instance

/-- Let `X` be a prestable curve over a separably closed field, `ν : X^ν ⟶ X` its
normalization, `J` the ideal of the points of `X^ν` over the nodes and `L` a line bundle on `X`.
If the degree of `L` on every component `w` of `X^ν` is larger than `2 g(w) - 2 + val(w)`, with
`val(w)` the valence of `w` in the dual graph of `X`, then `H¹(X^ν, ν^* L ⊗ J) = 0`. -/
theorem subsingleton_cohomology_one_pullback_tensor_comap_singularLocus (L : InvertibleSheaf X)
    (h : ∀ w : (X.dualGraph p).Vertex,
      2 * ((X.dualGraph p).genus w : ℤ) - 2 + (X.dualGraph p).valence w <
        LineBundleClass.intersectionNumber K
          ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
          (LineBundleClass.mk L)) :
    Subsingleton (Cohomology
      (((InvertibleSheaf.pullback (X.singularLocus K).blowupToBase).obj L).obj ⊗
        ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).sheaf) 1) := by
  have hJ := (X.singularLocus K).isEffectiveCartier_comap_blowupToBase
  rw [← hJ.subsingleton_cohomology_tensor_sheaf_iff]
  refine X.subsingleton_cohomology_one_blowup_of_two_mul_genus_sub_two_lt p _ fun w ↦ ?_
  -- The degree of `ν^* L ⊗ J` on `w` is `deg_w L - val(w)`.
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
    LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_pullback,
    X.intersectionNumber_blowupComponent_comap_singularLocus p, Equiv.symm_apply_apply]
  linarith [h w]

/-- **Vanishing of `H¹` in large degree.** Let `X` be a prestable curve over a separably closed
field `K`, with any family `p` of marked points in its smooth locus, and let `L` be a line bundle
on `X`. Suppose that on every component `w` of the normalization of `X` the degree of `L` is larger
than `2 g(w) - 2 + val(w)`, with `val(w)` the valence of `w` in the dual graph of `X`. Then
`H¹(X, L) = 0`. -/
theorem subsingleton_cohomology_one_of_two_mul_genus_sub_two_add_valence_lt (L : InvertibleSheaf X)
    (h : ∀ w : (X.dualGraph p).Vertex,
      2 * ((X.dualGraph p).genus w : ℤ) - 2 + (X.dualGraph p).valence w <
        LineBundleClass.intersectionNumber K
          ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
          (LineBundleClass.mk L)) :
    Subsingleton (Cohomology L.obj 1) := by
  -- The criterion on the normalization, for the finite locally free sheaf underlying `L`.
  have hL := X.subsingleton_cohomology_succ_of_blowup_singularLocus
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) (by
      rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj]
      exact X.subsingleton_cohomology_one_pullback_tensor_comap_singularLocus p L h)
  rwa [ObjectProperty.ιOfLE_obj_obj] at hL

/-- **`H¹` of powers.** Let `X` be a prestable curve over a separably closed field `K`, with any
family `p` of marked points in its smooth locus, and let `M` be a line bundle on `X`. Suppose that
on every component `w` of the normalization of `X` the degree of `M` is positive and at least
`2 g(w) - 2 + val(w)`, with `val(w)` the valence of `w` in the dual graph of `X`. Then
`H¹(X, M^{⊗m}) = 0` for every `m ≥ 2`. -/
theorem subsingleton_cohomology_one_objTensorPow_of_two_mul_genus_sub_two_add_valence_le
    (M : InvertibleSheaf X)
    (hpos : ∀ w : (X.dualGraph p).Vertex, 0 < LineBundleClass.intersectionNumber K
      ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
      (LineBundleClass.mk M))
    (hle : ∀ w : (X.dualGraph p).Vertex,
      2 * ((X.dualGraph p).genus w : ℤ) - 2 + (X.dualGraph p).valence w ≤
        LineBundleClass.intersectionNumber K
          ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
          (LineBundleClass.mk M))
    {m : ℕ} (hm : 2 ≤ m) : Subsingleton (Cohomology (M.objTensorPow m).obj 1) := by
  refine X.subsingleton_cohomology_one_of_two_mul_genus_sub_two_add_valence_lt p _ fun w ↦ ?_
  rw [LineBundleClass.mk_objTensorPow, LineBundleClass.intersectionNumber_pow_of_isIntegral]
  have hm' : (2 : ℤ) ≤ m := mod_cast hm
  nlinarith [hpos w, hle w, mul_nonneg (sub_nonneg.mpr hm') (hpos w).le]

end Vanishing

/-- **Global generation in large degree.** Let `X` be a prestable curve over an algebraically closed
field `K`, with any family `p` of marked points in its smooth locus, and let `L` be a line bundle
on `X`. Suppose that on every component `w` of the normalization of `X` the degree of `L` is at
least `2 g(w) + val(w)`, with `val(w)` the valence of `w` in the dual graph of `X`. Then `L` is
generated by its global sections. -/
theorem isGloballyGenerated_of_two_mul_genus_add_valence_le [IsAlgClosed K]
    (L : InvertibleSheaf X)
    (h : ∀ w : (X.dualGraph p).Vertex,
      2 * ((X.dualGraph p).genus w : ℤ) + (X.dualGraph p).valence w ≤
        LineBundleClass.intersectionNumber K
          ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
          (LineBundleClass.mk L)) :
    L.IsGloballyGenerated := by
  refine X.isGloballyGenerated_of_subsingleton_cohomology_one_blowup_singularLocus
    PrestableFamily.atWorstNodalOfRelativeDimensionOne L
    (X.subsingleton_cohomology_one_pullback_tensor_comap_singularLocus p L
      fun w ↦ by linarith [h w]) fun x hxs hx ↦ ?_
  -- At a smooth closed point `x`, the twist `L(-x)` still has vanishing `H¹`.
  have hI := X.isEffectiveCartier_ker_fromSpecResidueField_of_mem_smoothLocus (K := K) hx
    (by simpa only [mem_support_singularLocus_iff_notMem_smoothLocus, not_not] using hxs)
  rw [← hI.subsingleton_cohomology_tensor_sheaf_iff]
  refine X.subsingleton_cohomology_one_of_two_mul_genus_sub_two_add_valence_lt p _ fun w ↦ ?_
  rw [LineBundleClass.mk_tensorProduct, LineBundleClass.intersectionNumber_mul_of_isIntegral]
  linarith [h w, X.neg_one_le_intersectionNumber_blowupComponent_ker_fromSpecResidueField
    (X.dualGraphVertexEquiv p w) hI]

/-- **Global generation of powers.** Let `X` be a prestable curve over an algebraically closed
field `K`, with any family `p` of marked points in its smooth locus, and let `M` be a line bundle
on `X`. Suppose that on every component `w` of the normalization of `X` the degree of `M` is
positive and at least `2 g(w) - 2 + val(w)`, with `val(w)` the valence of `w` in the dual graph of
`X`. Then `M^{⊗m}` is generated by its global sections for every `m ≥ 3`. -/
theorem isGloballyGenerated_objTensorPow_of_two_mul_genus_sub_two_add_valence_le [IsAlgClosed K]
    (M : InvertibleSheaf X)
    (hpos : ∀ w : (X.dualGraph p).Vertex, 0 < LineBundleClass.intersectionNumber K
      ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
      (LineBundleClass.mk M))
    (hle : ∀ w : (X.dualGraph p).Vertex,
      2 * ((X.dualGraph p).genus w : ℤ) - 2 + (X.dualGraph p).valence w ≤
        LineBundleClass.intersectionNumber K
          ((X.blowupComponent (X.dualGraphVertexEquiv p w)).ι ≫ (X.singularLocus K).blowupToBase)
          (LineBundleClass.mk M))
    {m : ℕ} (hm : 3 ≤ m) : (M.objTensorPow m).IsGloballyGenerated := by
  refine X.isGloballyGenerated_of_two_mul_genus_add_valence_le p _ fun w ↦ ?_
  rw [LineBundleClass.mk_objTensorPow, LineBundleClass.intersectionNumber_pow_of_isIntegral]
  have hm' : (3 : ℤ) ≤ m := mod_cast hm
  nlinarith [hpos w, hle w, mul_nonneg (sub_nonneg.mpr hm') (hpos w).le]

end AlgebraicGeometry.Scheme
