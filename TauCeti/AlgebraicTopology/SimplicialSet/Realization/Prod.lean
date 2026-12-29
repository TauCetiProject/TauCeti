/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Realization
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.OrderedCoupling.Existence
import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness
import TauCeti.Topology.Category.TopCat.Monoidal
import TauCeti.Topology.Homeomorph.Sigma

/-!
# The geometric realization of a product of simplicial sets

The two projections of `X ⊗ Y` realize to the comparison map
`prodComparison toTop X Y : |X ⊗ Y| ⟶ |X| ⊗ |Y|` into the product space. It is a continuous
bijection for all simplicial sets `X` and `Y`, and a homeomorphism as soon as `|X|` or `|Y|` is
locally compact, for instance when `X` or `Y` has finitely many nondegenerate simplices.

## Main results

* `SSet.prodComparison_toTop_toTopObjMk`: the comparison map sends the point with coordinates `w`
  in a simplex `(x, y)` of `X ⊗ Y` to the points with coordinates `w` in `x` and in `y`.
* `SSet.isHomeomorph_prodComparison_toTop_stdSimplex`: the comparison map is a homeomorphism for
  two standard simplices.
* `SSet.prodComparison_toTop_bijective`: the comparison map is bijective.
* `SSet.continuous_toTopObjMk_prod`: an inverse of the comparison map is continuous on each product
  of two topological simplices of `X` and `Y`.
* `SSet.isHomeomorph_prodComparison_toTop`: the comparison map is a homeomorphism when `|X|` or
  `|Y|` is locally compact. The realization of a simplicial set with finitely many nondegenerate
  simplices is compact (`SSet.compactSpace_toTop_of_finite`) and Hausdorff (`SSet.t2Space_toTop`,
  from `TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex`), hence locally compact.

## Implementation notes

The `n`-simplices of `Δ[p] ⊗ Δ[q]` are the monotone maps from `Fin (n + 1)` to the grid
`Fin (p + 1) × Fin (q + 1)` (Mathlib's `SSet.prodStdSimplex.objEquiv`), and a point of
`|Δ[p] ⊗ Δ[q]|` is determined by its distribution on the grid
(`SSet.prodStdSimplex.toTopObjMk_eq_of_map_eq`). This distribution is supported on a chain, and the
comparison map records its two marginals. Two nonnegative marginals of the same total mass have
a nonnegative coupling supported on a chain (`Finsupp.exists_nonneg_isChain_mapDomain`), and only
one (`Finsupp.eq_of_mapDomain_eq_of_isChain_support`), so the comparison map is bijective for
standard simplices, and a homeomorphism by compactness.

The general case reduces to this one along the maps `Δ[k] ⊗ Δ[l] ⟶ X ⊗ Y` given by pairs of
simplices. Injectivity follows from the cell decomposition of `|X|` and `|Y|`
(`SSet.exists_map_eq_of_toTopObjMk_eq`). Continuity of the inverse follows from the quotient
topologies of `|X|` and `|Y|` (`SSet.isQuotientMap_sigma_toTopObjMk`): the product of a quotient
map with a locally compact space is a quotient map (Mathlib's
`Topology.IsQuotientMap.continuous_lift_prod_left` and
`Topology.IsQuotientMap.continuous_lift_prod_right`).

## References

* J. Milnor, *The geometric realization of a semi-simplicial complex*, Ann. of Math. 65 (1957).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Topology Convexity

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- The comparison map `|X ⊗ Y| → |X| × |Y|` sends the point of an `n`-simplex `(x, y)` of
`X ⊗ Y` with coordinates `w` to the points of `x` and of `y` with the same coordinates. -/
@[simp↓]
lemma prodComparison_toTop_toTopObjMk {n : ℕ} (z : (X ⊗ Y) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    prodComparison toTop X Y (toTopObjMk z w) = (toTopObjMk z.1 w, toTopObjMk z.2 w) := by
  rw [TopCat.prodComparison_apply, toTop_map_toTopObjMk, toTop_map_toTopObjMk,
    Functor.Monoidal.fst_app_apply, Functor.Monoidal.snd_app_apply]

private lemma prodComparison_toTop_map_tensorHom {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : |X ⊗ Y|) :
    prodComparison toTop X' Y' (toTop.map (f ⊗ₘ g) p) =
      (toTop.map f (prodComparison toTop X Y p).1, toTop.map g (prodComparison toTop X Y p).2) := by
  rw [← ConcreteCategory.comp_apply, prodComparison_natural, ConcreteCategory.comp_apply,
    TopCat.tensor_apply]

section StdSimplex

variable {p q : ℕ}

private lemma toTopHomeo_toTopObjMk_fst {n : ℕ} (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋p⦌.toTopHomeo.{u} (toTopObjMk z.1 w) =
      (w.map (prodStdSimplex.objEquiv z)).map Prod.fst := by
  rw [stdSimplex.toTopHomeo_toTopObjMk, StdSimplex.map_map]
  exact congrArg (StdSimplex.map · w)
    (funext fun i ↦ (prodStdSimplex.objEquiv_apply_fst z i).symm)

private lemma toTopHomeo_toTopObjMk_snd {n : ℕ} (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋q⦌.toTopHomeo.{u} (toTopObjMk z.2 w) =
      (w.map (prodStdSimplex.objEquiv z)).map Prod.snd := by
  rw [stdSimplex.toTopHomeo_toTopObjMk, StdSimplex.map_map]
  exact congrArg (StdSimplex.map · w)
    (funext fun i ↦ (prodStdSimplex.objEquiv_apply_snd z i).symm)

private lemma prodComparison_toTop_stdSimplex_injective :
    Function.Injective (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  intro a b hab
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk a
  obtain ⟨n', x', w', rfl⟩ := exists_toTopObjMk b
  rw [prodComparison_toTop_toTopObjMk, prodComparison_toTop_toTopObjMk] at hab
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  -- The two distributions on the grid have the same marginals, and both are supported on chains.
  have h₁' := congrArg (fun t ↦ (⦋p⦌.toTopHomeo.{u} t).weights) h₁
  have h₂' := congrArg (fun t ↦ (⦋q⦌.toTopHomeo.{u} t).weights) h₂
  simp only [toTopHomeo_toTopObjMk_fst, toTopHomeo_toTopObjMk_snd, StdSimplex.weights_map]
    at h₁' h₂'
  refine prodStdSimplex.toTopObjMk_eq_of_map_eq (StdSimplex.ext ?_)
  simp only [StdSimplex.weights_map]
  exact Finsupp.eq_of_mapDomain_eq_of_isChain_support _ _
    (w.weights.mapDomain_nonneg w.nonneg) (w'.weights.mapDomain_nonneg w'.nonneg)
    (Finsupp.isChain_support_mapDomain (prodStdSimplex.objEquiv x).monotone w.weights)
    (Finsupp.isChain_support_mapDomain (prodStdSimplex.objEquiv x').monotone w'.weights) h₁' h₂'

private lemma prodComparison_toTop_stdSimplex_surjective :
    Function.Surjective (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  rintro ⟨a, b⟩
  obtain ⟨v, rfl⟩ := ⦋p⦌.toTopHomeo.{u}.symm.surjective a
  obtain ⟨v', rfl⟩ := ⦋q⦌.toTopHomeo.{u}.symm.surjective b
  -- A distribution on the grid with marginals `v` and `v'`, supported on a chain.
  obtain ⟨W, hW, hc, h₁, h₂⟩ := Finsupp.exists_nonneg_isChain_mapDomain v.weights v'.weights
    v.nonneg v'.nonneg (v.total.trans v'.total.symm)
  have htot : W.sum (fun _ r ↦ r) = 1 := by
    rw [← v.total, ← h₁, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  let W' : StdSimplex ℝ (Fin (p + 1) × Fin (q + 1)) := ⟨W, hW, htot⟩
  -- The chain supporting `W'` is a simplex `f` of `Δ[p] ⊗ Δ[q]`, and `W'` is the pushforward of
  -- some coordinates `u` along `f`.
  have hσ : W.support ∈ TauCeti.AbstractSimplicialComplex.orderComplex
      (Fin (p + 1) × Fin (q + 1)) :=
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff.2 ⟨W'.support_weights_nonempty, hc⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero W'.support_weights_nonempty.card_pos.ne'
  let e := (Fin.castOrderIso hr).symm.trans
    (TauCeti.AbstractSimplicialComplex.orderIsoFinOfMemOrderComplex hσ)
  let f : Fin (r + 1) →o Fin (p + 1) × Fin (q + 1) :=
    (OrderEmbedding.subtype _).toOrderHom.comp e.toOrderEmbedding.toOrderHom
  obtain ⟨u, hu⟩ := (StdSimplex.mem_range_map_iff f W').2 fun z hz ↦ by
    by_contra h
    exact hz ⟨e.symm ⟨z, Finsupp.mem_support_iff.2 h⟩, by simp [f]⟩
  refine ⟨toTopObjMk (prodStdSimplex.objEquiv.symm f) u, ?_⟩
  rw [prodComparison_toTop_toTopObjMk]
  refine Prod.ext (⦋p⦌.toTopHomeo.{u}.injective ?_) (⦋q⦌.toTopHomeo.{u}.injective ?_)
  · rw [toTopHomeo_toTopObjMk_fst, Homeomorph.apply_symm_apply,
      prodStdSimplex.objEquiv_apply_symm_apply, hu]
    exact StdSimplex.ext h₁
  · rw [toTopHomeo_toTopObjMk_snd, Homeomorph.apply_symm_apply,
      prodStdSimplex.objEquiv_apply_symm_apply, hu]
    exact StdSimplex.ext h₂

/-- The comparison map `|Δ[p] ⊗ Δ[q]| → |Δ[p]| × |Δ[q]|` is a homeomorphism: it is a continuous
bijection from a compact space to a Hausdorff space. -/
theorem isHomeomorph_prodComparison_toTop_stdSimplex :
    IsHomeomorph (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  have : T2Space ↑(|(Δ[p] : SSet.{u})| ⊗ |(Δ[q] : SSet.{u})|) :=
    inferInstanceAs (T2Space (|(Δ[p] : SSet.{u})| × |(Δ[q] : SSet.{u})|))
  exact isHomeomorph_iff_continuous_bijective.2 ⟨(prodComparison toTop _ _).hom.continuous,
    prodComparison_toTop_stdSimplex_injective, prodComparison_toTop_stdSimplex_surjective⟩

end StdSimplex

variable (X Y)

/-- The comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` is injective. -/
theorem prodComparison_toTop_injective : Function.Injective (prodComparison toTop X Y) := by
  intro a b hab
  obtain ⟨n, z, w, -, hw, rfl⟩ := exists_toTopObjMk_weights_ne_zero a
  obtain ⟨n', z', w', -, hw', rfl⟩ := exists_toTopObjMk_weights_ne_zero b
  rw [prodComparison_toTop_toTopObjMk, prodComparison_toTop_toTopObjMk] at hab
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  -- Both points come from `|Δ[k] ⊗ Δ[l]|`, along the pair of simplices of `X` and `Y` whose
  -- degeneracies the two coordinates of `z` and `z'` are.
  obtain ⟨k, x, π, π', -, -, hx, hx', hπ⟩ := exists_map_eq_of_toTopObjMk_eq hw hw' h₁
  obtain ⟨l, y, ρ, ρ', -, -, hy, hy', hρ⟩ := exists_map_eq_of_toTopObjMk_eq hw hw' h₂
  have key {m : ℕ} (z : (X ⊗ Y) _⦋m⦌) (v : StdSimplex ℝ (Fin (m + 1))) (θ : ⦋m⦌ ⟶ ⦋k⦌)
      (θ' : ⦋m⦌ ⟶ ⦋l⦌) (h₁ : X.map θ.op x = z.1) (h₂ : Y.map θ'.op y = z.2) :
      toTopObjMk z v = toTop.map (yonedaEquiv.symm x.val ⊗ₘ yonedaEquiv.symm y.val)
        (toTopObjMk ((stdSimplex.objEquiv.symm θ, stdSimplex.objEquiv.symm θ') :
          (Δ[k] ⊗ Δ[l] : SSet.{u}) _⦋m⦌) v) := by
    simp [h₁, h₂]
  rw [key z w π ρ hx hy, key z' w' π' ρ' hx' hy']
  refine congrArg _ (prodComparison_toTop_stdSimplex_injective ?_)
  rw [prodComparison_toTop_toTopObjMk, prodComparison_toTop_toTopObjMk]
  exact Prod.ext (stdSimplex.toTopObjMk_objEquiv_symm_eq_iff.2 hπ)
    (stdSimplex.toTopObjMk_objEquiv_symm_eq_iff.2 hρ)

/-- The comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` is surjective. -/
theorem prodComparison_toTop_surjective : Function.Surjective (prodComparison toTop X Y) := by
  rintro ⟨a, b⟩
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk a
  obtain ⟨m, y, v, rfl⟩ := exists_toTopObjMk b
  obtain ⟨c, hc⟩ := (isHomeomorph_prodComparison_toTop_stdSimplex (p := n) (q := m)).surjective
    (⦋n⦌.toTopHomeo.{u}.symm w, ⦋m⦌.toTopHomeo.{u}.symm v)
  refine ⟨toTop.map (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) c, Prod.ext ?_ ?_⟩ <;>
    simp only [prodComparison_toTop_map_tensorHom, hc, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]

/-- The comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` is bijective. -/
theorem prodComparison_toTop_bijective : Function.Bijective (prodComparison toTop X Y) :=
  ⟨prodComparison_toTop_injective X Y, prodComparison_toTop_surjective X Y⟩

section Homeomorph

variable {X Y}

/-- A left inverse `g` of the comparison map `|X ⊗ Y| → |X| × |Y|` is continuous on each product of
two topological simplices of `X` and `Y`: there it is the realization of the map
`Δ[k] ⊗ Δ[l] ⟶ X ⊗ Y` given by the two simplices, composed with the inverse of the comparison
homeomorphism for standard simplices (`SSet.isHomeomorph_prodComparison_toTop_stdSimplex`). -/
theorem continuous_toTopObjMk_prod {g : |X| × |Y| → |X ⊗ Y|}
    (hg : ∀ c, g (prodComparison toTop X Y c) = c) {k l : ℕ} (x : X _⦋k⦌) (y : Y _⦋l⦌) :
    Continuous fun v : StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (l + 1)) ↦
      g (toTopObjMk x v.1, toTopObjMk y v.2) := by
  let e := (isHomeomorph_prodComparison_toTop_stdSimplex.{u} (p := k) (q := l)).homeomorph
  have h (v : StdSimplex ℝ (Fin (k + 1)) × StdSimplex ℝ (Fin (l + 1))) :
      toTop.map (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y)
        (e.symm (⦋k⦌.toTopHomeo.{u}.symm v.1, ⦋l⦌.toTopHomeo.{u}.symm v.2)) =
        g (toTopObjMk x v.1, toTopObjMk y v.2) := by
    rw [← hg (toTop.map _ _), prodComparison_toTop_map_tensorHom]
    have he : prodComparison toTop (Δ[k] : SSet.{u}) Δ[l]
        (e.symm (⦋k⦌.toTopHomeo.{u}.symm v.1, ⦋l⦌.toTopHomeo.{u}.symm v.2)) =
        (⦋k⦌.toTopHomeo.{u}.symm v.1, ⦋l⦌.toTopHomeo.{u}.symm v.2) :=
      e.apply_symm_apply _
    simp only [he, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]
  refine Continuous.congr ?_ h
  exact (toTop.map _).hom.continuous.comp (e.symm.continuous.comp
    ((⦋k⦌.toTopHomeo.symm.continuous.comp continuous_fst).prodMk
      (⦋l⦌.toTopHomeo.symm.continuous.comp continuous_snd)))

variable (X Y)

/-- The comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` is a homeomorphism when `|X|` or `|Y|` is locally
compact. -/
theorem isHomeomorph_prodComparison_toTop
    (h : LocallyCompactSpace |X| ∨ LocallyCompactSpace |Y|) :
    IsHomeomorph (prodComparison toTop X Y) := by
  let e := Equiv.ofBijective _ (prodComparison_toTop_bijective X Y)
  have hA {k l : ℕ} (x : X _⦋k⦌) (y : Y _⦋l⦌) :=
    continuous_toTopObjMk_prod (g := e.symm) e.symm_apply_apply x y
  -- The inverse is continuous on the products of simplices, hence on the product of the two
  -- quotients, since one of the factors is locally compact.
  have hcont : Continuous e.symm := by
    rcases h with h | h
    · refine (isQuotientMap_sigma_toTopObjMk Y).continuous_lift_prod_right ?_
      refine continuous_prod_sigma fun t ↦ ?_
      refine (isQuotientMap_sigma_toTopObjMk X).continuous_lift_prod_left ?_
      exact continuous_sigma_prod fun s ↦ hA s.simplex t.simplex
    · refine (isQuotientMap_sigma_toTopObjMk X).continuous_lift_prod_left ?_
      refine continuous_sigma_prod fun s ↦ ?_
      refine (isQuotientMap_sigma_toTopObjMk Y).continuous_lift_prod_right ?_
      exact continuous_prod_sigma fun t ↦ hA s.simplex t.simplex
  exact (Homeomorph.mk e (prodComparison toTop X Y).hom.continuous hcont).isHomeomorph

end Homeomorph

end SSet
