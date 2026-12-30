/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Geometry.Manifold.SymmetricPower
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.Topology.Codiscrete
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Sym.Incidence

/-!
# The diagonal of a symmetric power and holomorphic curves

The unordered `n`-tuples of points of a space `α` with a repeated point form the *diagonal* of the
symmetric power `Sym α n`, the complement of the open set of reduced tuples
(`Sym.isOpen_setOf_nodup`). When `α` is charted by an algebraically closed field `K`, the diagonal
is cut out by one polynomial equation in every elementary-symmetric chart. Such a chart reads a
tuple near `s` as the coefficients of the monic polynomials `∏ (X - φᵢ(z))` of its points in
disjoint coordinate patches `Vᵢ`, one patch around each distinct point of `s`. Points in different
patches are distinct, so the tuple has a repeated point exactly when one of these polynomials has a
repeated root, that is, when the product of their discriminants vanishes
(`TauCeti.nodup_iff_prod_discr_monicOfCoeff_symOpenPartialHomeomorph_ne_zero`). Each discriminant
is a polynomial in the coefficients (`TauCeti.Polynomial.eval_discr_freeMonic`), so in every
chart the diagonal is the zero set of a polynomial in the coordinates
(`TauCeti.exists_mvPolynomial_nodup_iff_symChartAt`).

For a complex curve `α`, a holomorphic curve `f` in `Sym α n` therefore meets the diagonal, near
each parameter, along the zero set of one holomorphic function. This gives the dichotomy of the
identity theorem: near each parameter, either every tuple `f t` has a repeated point, or the tuples
`f t` at the other nearby parameters have none
(`TauCeti.eventually_not_nodup_or_eventually_nodup`). Along a connected parameter set it becomes
global through the general identity principle for a closed set with this dichotomy
(`IsPreconnected.mapsTo_of_eventually_mem`): if one tuple of the curve has no repeated point,
then the parameters at which the curve meets the diagonal are isolated
(`TauCeti.eventually_nodup_of_isPreconnected`), and a compact parameter set contains only finitely
many of them
(`TauCeti.finite_inter_setOf_not_nodup_of_isPreconnected`).

For a holomorphic disk `v` in the symmetric product `Sym^g(Σ)` of a Heegaard surface, these are the
parameters over which the projection of its incidence correspondence `{(y, z) | z ∈ v y}` to the
disk can fail to be a covering, the candidate branch values: away from them the incidence
correspondence is a `g`-sheeted covering whose sheets are holomorphic
(`TauCeti.exists_isOpen_mdifferentiableOn_ofFn_eq`). Lipshitz's comparison of holomorphic disks in
`Sym^g(Σ)` with holomorphic curves in `Σ × [0, 1] × ℝ` normalizes it at the isolated diagonal
parameters, and this local normalization decides whether it actually branches there: where two
holomorphic sheets merely cross, `v` meets the diagonal but the normalized projection is unramified.

## Main results

* `TauCeti.nodup_iff_prod_discr_monicOfCoeff_symOpenPartialHomeomorph_ne_zero`: in an explicit
  elementary-symmetric chart, a tuple has no repeated point exactly when the product over the
  blocks of the discriminants of the block polynomials is nonzero.
* `TauCeti.separable_monicOfCoeff_symOpenPartialHomeomorph`: at a tuple without repeated points,
  each block polynomial is separable.
* `TauCeti.eq_ofFn_of_monicOfCoeff_symOpenPartialHomeomorph_eq_prod`: a tuple in the source of an
  elementary-symmetric chart is read off from linear factorizations of its block polynomials.
* `TauCeti.exists_mvPolynomial_nodup_iff_symChartAt`: in every chart of
  `TauCeti.symChartedSpace`, the tuples with a repeated point are the zero set of a polynomial in
  the coordinates.
* `TauCeti.exists_analyticAt_eventually_nodup_iff_ne_zero`: along a curve with analytic chart
  coordinates, the diagonal has a local holomorphic equation.
* `TauCeti.eventually_not_nodup_or_eventually_nodup`: such a curve either lies in the diagonal near
  a parameter or meets it at no other nearby parameter.
* `TauCeti.not_nodup_of_isPreconnected_of_eventually_not_nodup`,
  `TauCeti.eventually_nodup_of_isPreconnected`: the identity principle along a preconnected
  parameter set.
* `TauCeti.finite_inter_setOf_not_nodup_of_isPreconnected`: a curve leaving the diagonal somewhere
  on a preconnected parameter set meets it at only finitely many parameters of each compact subset.
* `TauCeti.countable_inter_setOf_not_nodup_of_isPreconnected`: it meets the diagonal at only
  countably many parameters of the whole preconnected set.

## References

* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), 955–1097, §13 (the tautological correspondence between holomorphic disks in `Sym^g(Σ)`
  and holomorphic curves in `Σ × [0, 1] × ℝ`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §2 (the symmetric product and its
  diagonal).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-! ### The diagonal in an elementary-symmetric chart -/

section Chart

variable {K : Type*} [NormedField K] [IsAlgClosed K] [ProperSpace K]
  {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- **The tuples with a repeated point satisfy one polynomial equation in an elementary-symmetric
chart.** A tuple `s` of the source of the chart built from the disjoint coordinate patches `V i`
of the charts `φ i` has no repeated point exactly when the product, over the patches, of the
discriminants of the monic polynomials whose lower coefficients are the blocks of coordinates of
`s` is nonzero. -/
theorem nodup_iff_prod_discr_monicOfCoeff_symOpenPartialHomeomorph_ne_zero {ι : Type*}
    [Fintype ι] (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) {s : Sym α n}
    (hs : s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source) :
    (s : Multiset α).Nodup ↔ ∏ i, (Polynomial.monicOfCoeff fun k : Fin (m i) =>
      symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s (e ⟨i, k⟩)).discr ≠ 0 := by
  rw [symOpenPartialHomeomorph_source] at hs
  obtain ⟨p, rfl⟩ := hs
  -- the `i`-th block of coordinates is the coefficient vector of the `i`-th part read in `φ i`
  simp only [symOpenPartialHomeomorph_sumSubtype_apply_sigma,
    ← Sym.toMonic_eq_monicOfCoeff_coeffEquiv]
  rw [Finset.prod_ne_zero_iff, Sym.nodup_sumSubtype_iff hVdisj]
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i), Sym.coe_toMonic, Polynomial.ofMultiset_apply,
    Multiset.discr_prod_X_sub_C_ne_zero_iff, Sym.coe_map]
  -- points of a patch are distinct exactly when their coordinates are
  refine (Multiset.nodup_map_iff_of_inj_on fun x _ y _ hxy => ?_).symm
  exact Subtype.ext ((φ i).injOn (hVsub i x.property) (hVsub i y.property) hxy)

/-- At a tuple without repeated points in the source of an elementary-symmetric chart, the monic
polynomial of each block of coordinates is separable. -/
theorem separable_monicOfCoeff_symOpenPartialHomeomorph {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α) (m : ι → ℕ) (hm : ∑ i, m i = n)
    (hVo : ∀ i, IsOpen (V i)) (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) {s : Sym α n}
    (hs : s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source)
    (hnodup : (s : Multiset α).Nodup) (i : ι) :
    (Polynomial.monicOfCoeff fun k : Fin (m i) =>
      symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s (e ⟨i, k⟩)).Separable :=
  (Polynomial.monic_monicOfCoeff _).discr_ne_zero_iff.1 <| Finset.prod_ne_zero_iff.1
    ((nodup_iff_prod_discr_monicOfCoeff_symOpenPartialHomeomorph_ne_zero φ V m hm hVo hVsub
      hVdisj e hp hs).1 hnodup) i (Finset.mem_univ i)

/-- **A tuple is read off from factorizations of its block polynomials.** Let `s` lie in the
source of the elementary-symmetric chart built from the disjoint coordinate patches `V i` of the
charts `φ i`. If, for each `i`, the monic polynomial whose lower coefficients are the `i`-th block
of coordinates of `s` is `∏ j, (X - g i j)`, then every `g i j` is the coordinate of a point of
`V i`, and `s` consists of the points `(φ i).symm (g i j)`, listed along `e`. -/
theorem eq_ofFn_of_monicOfCoeff_symOpenPartialHomeomorph_eq_prod {ι : Type*} [Fintype ι]
    (φ : ι → OpenPartialHomeomorph α K) (V : ι → Set α)
    (m : ι → ℕ) (hm : ∑ i, m i = n) (hVo : ∀ i, IsOpen (V i))
    (hVsub : ∀ i, V i ⊆ (φ i).source)
    (hVdisj : Pairwise (Function.onFun Disjoint V)) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (hp : Nonempty (∀ i, Sym ↥(V i) (m i))) {s : Sym α n}
    (hs : s ∈ (symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp).source)
    (g : ∀ i, Fin (m i) → K)
    (hg : ∀ i, Polynomial.monicOfCoeff (fun k : Fin (m i) =>
      symOpenPartialHomeomorph φ V m hm hVo hVsub hVdisj e hp s (e ⟨i, k⟩)) =
        ∏ j, (Polynomial.X - Polynomial.C (g i j))) :
    (∀ i j, g i j ∈ φ i '' V i) ∧
      s = Sym.ofFn fun k : Fin n => (φ (e.symm k).1).symm (g (e.symm k).1 (e.symm k).2) := by
  rw [symOpenPartialHomeomorph_source] at hs
  obtain ⟨p, rfl⟩ := hs
  -- the roots of the `i`-th block polynomial are the coordinates of the points of `p i`
  have hroots (i : ι) : (p i : Multiset (V i)).map (fun x : V i => φ i x) =
      Finset.univ.val.map (g i) := by
    have h := hg i
    simp only [symOpenPartialHomeomorph_sumSubtype_apply_sigma,
      ← Sym.toMonic_eq_monicOfCoeff_coeffEquiv, ← Sym.toMonic_ofFn] at h
    rw [← Sym.coe_map, Sym.toMonic_injective (Subtype.ext h), Sym.coe_ofFn, Fin.univ_val_map]
  have hmem (i : ι) (j : Fin (m i)) : g i j ∈ φ i '' V i := by
    have hj : g i j ∈ (p i : Multiset (V i)).map (fun x : V i => φ i x) := by
      rw [hroots i]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 hj
    exact ⟨x, x.property, hx⟩
  have hsymm (i : ι) (j : Fin (m i)) : (φ i).symm (g i j) ∈ V i := by
    obtain ⟨x, hx, hxg⟩ := hmem i j
    rwa [← hxg, (φ i).left_inv (hVsub i hx)]
  refine ⟨hmem, ?_⟩
  -- each part `p i` is the tuple of the points `(φ i).symm (g i j)`
  have hpart : p = fun i => Sym.ofFn fun j => (⟨(φ i).symm (g i j), hsymm i j⟩ : V i) := by
    funext i
    refine Sym.coe_injective (Multiset.map_injective Subtype.val_injective ?_)
    calc (p i : Multiset (V i)).map Subtype.val
        = ((p i : Multiset (V i)).map fun x : V i => φ i x).map (φ i).symm := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun x _ => ((φ i).left_inv (hVsub i x.property)).symm
      _ = _ := by
          rw [hroots i, Multiset.map_map]
          simp [Sym.coe_ofFn, Fin.univ_val_map, List.map_ofFn, Function.comp_def]
  rw [hpart, Sym.sumSubtype_ofFn hm e]

/-- **The tuples with a repeated point form the zero set of a polynomial in every chart of
`TauCeti.symChartedSpace`.** There is a polynomial `P` in the coordinates of the chosen chart at
`t` such that a tuple of its source has no repeated point exactly when `P` does not vanish at its
coordinates. -/
theorem exists_mvPolynomial_nodup_iff_symChartAt [T2Space α] [ChartedSpace K α] (t : Sym α n) :
    ∃ P : MvPolynomial (Fin n) K, ∀ s ∈ (symChartAt (K := K) t).source,
      ((s : Multiset α).Nodup ↔ MvPolynomial.eval (symChartAt (K := K) t s) P ≠ 0) := by
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, e, hp, -, -, h⟩ := symChartAt_spec (K := K) t
  -- the product over the blocks of the generic discriminants, each in its own block of variables
  refine ⟨∏ i, MvPolynomial.rename (fun k => e ⟨i, k⟩)
    (Polynomial.freeMonic K (m i)).discr,
    fun s hs => ?_⟩
  rw [h] at hs ⊢
  rw [nodup_iff_prod_discr_monicOfCoeff_symOpenPartialHomeomorph_ne_zero _ V m hm hVo hVsub hVdisj
    e hp hs, map_prod]
  simp only [MvPolynomial.eval_rename, Function.comp_def,
    TauCeti.Polynomial.eval_discr_freeMonic]

end Chart

/-! ### Holomorphic curves and the diagonal -/

section Curve

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] {n : ℕ}
  {f : ℂ → Sym α n} {U K : Set ℂ}

/-- **A local holomorphic equation for the diagonal along a curve.** If a curve `f` in `Sym α n` is
continuous at `w` and its coordinates in the chart at `f w` are analytic at `w`, there is a function
`g` analytic at `w` such that near `w` the tuple `f t` has no repeated point exactly when
`g t ≠ 0`. -/
theorem exists_analyticAt_eventually_nodup_iff_ne_zero {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ ∀ᶠ t in 𝓝 w, ((f t : Multiset α).Nodup ↔ g t ≠ 0) := by
  obtain ⟨P, hP⟩ := exists_mvPolynomial_nodup_iff_symChartAt (K := ℂ) (f w)
  refine ⟨fun t => MvPolynomial.eval (symChartAt (K := ℂ) (f w) (f t)) P,
    (AnalyticOnNhd.eval_mvPolynomial P _ (mem_univ _)).comp ha, ?_⟩
  filter_upwards [hf.preimage_mem_nhds ((symChartAt (K := ℂ) (f w)).open_source.mem_nhds
    (mem_symChartAt_source (f w)))] with t ht
  exact hP (f t) ht

/-- **A holomorphic curve meets the diagonal at isolated parameters, or lies in it.** If a curve
`f` in `Sym α n` is continuous at `w` with coordinates in the chart at `f w` analytic at `w`, then
either every tuple `f t` with `t` near `w` has a repeated point, or no tuple `f t` with `t ≠ w`
near `w` has one. -/
theorem eventually_not_nodup_or_eventually_nodup {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w) :
    (∀ᶠ t in 𝓝 w, ¬ (f t : Multiset α).Nodup) ∨ ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup := by
  obtain ⟨g, hg, hfg⟩ := exists_analyticAt_eventually_nodup_iff_ne_zero hf ha
  refine hg.eventually_eq_zero_or_eventually_ne_zero.imp (fun h => ?_) fun h => ?_
  · filter_upwards [hfg, h] with t ht hgt
    exact fun hnd => ht.1 hnd hgt
  · filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, h] with t ht hgt
    exact ht.2 hgt

/-- **Identity principle for the diagonal.** Let `f` be continuous on a preconnected parameter set
`U`, with analytic chart coordinates at each parameter of `U` sent into the diagonal. If every
tuple `f t` with `t` near one parameter of `U` has a repeated point, then so does every tuple
`f t` with `t ∈ U`. -/
theorem not_nodup_of_isPreconnected_of_eventually_not_nodup (hU : IsPreconnected U)
    (hf : ∀ w ∈ U, ContinuousAt f w)
    (ha : ∀ w ∈ U, ¬ (f w : Multiset α).Nodup →
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    {w : ℂ} (hw : w ∈ U) (hev : ∀ᶠ t in 𝓝 w, ¬ (f t : Multiset α).Nodup) {t : ℂ} (ht : t ∈ U) :
    ¬ (f t : Multiset α).Nodup :=
  hU.mapsTo_of_eventually_mem (D := {s : Sym α n | ¬ (s : Multiset α).Nodup})
    Sym.isOpen_setOf_nodup.isClosed_compl hf
    (fun u hu huD => (eventually_not_nodup_or_eventually_nodup (hf u hu) (ha u hu huD)).imp_right
      fun h => h.mono fun _ hnd hnd' => hnd' hnd) hw hev ht

/-- If a curve with analytic chart coordinates leaves the diagonal at some parameter of a
preconnected set `U`, then it meets the diagonal at isolated parameters of `U`: near each parameter
`w ∈ U`, the tuples `f t` with `t ≠ w` have no repeated point. -/
theorem eventually_nodup_of_isPreconnected (hU : IsPreconnected U)
    (hf : ∀ w ∈ U, ContinuousAt f w)
    (ha : ∀ w ∈ U, ¬ (f w : Multiset α).Nodup →
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnodup : ∃ t ∈ U, (f t : Multiset α).Nodup) {w : ℂ} (hw : w ∈ U) :
    ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup :=
  (hU.eventually_notMem_of_exists_notMem (D := {s : Sym α n | ¬ (s : Multiset α).Nodup})
    Sym.isOpen_setOf_nodup.isClosed_compl hf
    (fun u hu huD => (eventually_not_nodup_or_eventually_nodup (hf u hu) (ha u hu huD)).imp_right
      fun h => h.mono fun _ hnd hnd' => hnd' hnd)
    (hnodup.imp fun _ ht => ⟨ht.1, not_not_intro ht.2⟩) hw).mono fun _ => not_not.mp

/-- **Finitely many diagonal parameters in a compact set.** A curve with analytic chart
coordinates on a preconnected parameter set `U`, leaving the diagonal at some parameter of `U`,
meets the diagonal at only finitely many parameters of each compact subset of `U`. No single chart
is required to contain the image of the compact subset. -/
theorem finite_inter_setOf_not_nodup_of_isPreconnected (hU : IsPreconnected U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hf : ∀ w ∈ U, ContinuousAt f w)
    (ha : ∀ w ∈ U, ¬ (f w : Multiset α).Nodup →
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnodup : ∃ t ∈ U, (f t : Multiset α).Nodup) :
    (K ∩ {t | ¬ (f t : Multiset α).Nodup}).Finite :=
  -- the diagonal parameters are isolated at each parameter of `U`
  hK.finite_inter_of_compl_mem_codiscreteWithin hKU <|
    eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr fun _ hw =>
      (eventually_nodup_of_isPreconnected hU hf ha hnodup hw).mono fun _ hnd _ hnd' => hnd' hnd

/-- **Countably many diagonal parameters.** A curve continuous at the parameters of a preconnected
set `U`, with analytic chart coordinates at the parameters of `U` sent into the diagonal, and
leaving the diagonal at some parameter of `U`, meets the diagonal at only countably many parameters
of `U`. -/
theorem countable_inter_setOf_not_nodup_of_isPreconnected (hU : IsPreconnected U)
    (hf : ∀ w ∈ U, ContinuousAt f w)
    (ha : ∀ w ∈ U, ¬ (f w : Multiset α).Nodup →
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnodup : ∃ t ∈ U, (f t : Multiset α).Nodup) :
    (U ∩ {t | ¬ (f t : Multiset α).Nodup}).Countable :=
  -- the diagonal parameters are isolated at each parameter of `U`
  (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete <|
    isDiscrete_iff_nhdsNE.2 fun _ hw => by
      rw [← disjoint_iff, disjoint_principal_right]
      filter_upwards [eventually_nodup_of_isPreconnected hU hf ha hnodup hw.1] with t ht ht'
      exact ht'.2 ht

end Curve

end TauCeti
