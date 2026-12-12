/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
import TauCeti.Data.Finsupp.OrderedCoupling.Existence
import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness

/-!
# The geometric realization of a product of simplicial sets

The two projections of `X ⊗ Y` realize to the comparison map
`prodComparison toTop X Y : |X ⊗ Y| ⟶ |X| ⊗ |Y|` into the product space. It is a continuous
bijection for all simplicial sets `X` and `Y`, and a homeomorphism as soon as `|X|` or `|Y|` is
locally compact, for instance when `X` or `Y` has finitely many nondegenerate simplices.

## Main results

* `SSet.prodComparison_toTop_bijective`: the comparison map is bijective.
* `SSet.isHomeomorph_prodComparison_toTop`: it is a homeomorphism when `|X|` or `|Y|` is locally
  compact. The realization of a finite simplicial set is compact Hausdorff
  (`SSet.compactSpace_toTop_of_finite`, `SSet.t2Space_toTop`), hence locally compact.

## Implementation notes

A point of `|Δ[p] ⊗ Δ[q]|` is determined by its distribution on the vertices
`Fin (p + 1) × Fin (q + 1)`, which is supported on a chain, and the comparison map records the two
marginals of that distribution. A distribution supported on a chain exists for any two marginals of
the same total mass, and is unique (`Finsupp.exists_nonneg_isChain_mapDomain`,
`Finsupp.eq_of_mapDomain_eq_of_isChain_support`), so the comparison map is bijective for standard
simplices, and a homeomorphism by compactness. The general case reduces to this one along the
maps `Δ[k] ⊗ Δ[l] ⟶ X ⊗ Y` given by pairs of simplices: injectivity through the cell
decomposition of `|X|` and `|Y|`, and continuity of the inverse through their quotient topologies,
using that a product of a quotient map with a locally compact space is again a quotient map.

## References

* J. Milnor, *The geometric realization of a semi-simplicial complex*, Ann. of Math. 65 (1957).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Topology Convexity

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- The comparison map `|X ⊗ Y| → |X| × |Y|` is given by the realizations of the two
projections. -/
@[simp]
lemma prodComparison_toTop_apply (p : |X ⊗ Y|) :
    prodComparison toTop X Y p = (toTop.map (fst X Y) p, toTop.map (snd X Y) p) :=
  rfl

/-- The comparison map `|X ⊗ Y| → |X| × |Y|` sends the point of an `n`-simplex `(x, y)` of
`X ⊗ Y` with coordinates `w` to the points of `x` and of `y` with the same coordinates. -/
lemma prodComparison_toTop_toTopObjMk {n : ℕ} (z : (X ⊗ Y) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    prodComparison toTop X Y (toTopObjMk z w) = (toTopObjMk z.1 w, toTopObjMk z.2 w) := by
  rw [prodComparison_toTop_apply, toTop_map_toTopObjMk, toTop_map_toTopObjMk]
  -- The projections of `X ⊗ Y` act on `n`-simplices as the two coordinate projections.
  rfl

private lemma prodComparison_toTop_map_tensorHom {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : |X ⊗ Y|) :
    prodComparison toTop X' Y' (toTop.map (f ⊗ₘ g) p) =
      (toTop.map f (prodComparison toTop X Y p).1, toTop.map g (prodComparison toTop X Y p).2) := by
  rw [← ConcreteCategory.comp_apply, prodComparison_natural, ConcreteCategory.comp_apply,
    TopCat.tensor_apply]

/-- In a standard simplex, the point `toTopObjMk` of the simplex `θ` is read off from the
pushforward of the coordinates along `θ`. -/
private lemma toTopObjMk_objEquiv_symm_eq {k m m' : ℕ} {θ : ⦋m⦌ ⟶ ⦋k⦌} {θ' : ⦋m'⦌ ⟶ ⦋k⦌}
    {v : StdSimplex ℝ (Fin (m + 1))} {v' : StdSimplex ℝ (Fin (m' + 1))}
    (h : v.map θ = v'.map θ') :
    toTopObjMk (stdSimplex.objEquiv.symm θ : (Δ[k] : SSet.{u}) _⦋m⦌) v =
      toTopObjMk (stdSimplex.objEquiv.symm θ') v' :=
  ⦋k⦌.toTopHomeo.{u}.injective (by
    rw [stdSimplex.toTopHomeo_toTopObjMk, stdSimplex.toTopHomeo_toTopObjMk, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h])

section StdSimplex

variable {p q : ℕ}

private lemma toTopHomeo_toTopObjMk_fst {n : ℕ} (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋p⦌.toTopHomeo.{u} (toTopObjMk z.1 w) =
      (w.map (prodStdSimplex.objEquiv z)).map Prod.fst := by
  rw [stdSimplex.toTopHomeo_toTopObjMk, StdSimplex.map_map]
  -- The first coordinate of the monotone map `prodStdSimplex.objEquiv z` is the map of `z.1`.
  rfl

private lemma toTopHomeo_toTopObjMk_snd {n : ℕ} (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋q⦌.toTopHomeo.{u} (toTopObjMk z.2 w) =
      (w.map (prodStdSimplex.objEquiv z)).map Prod.snd := by
  rw [stdSimplex.toTopHomeo_toTopObjMk, StdSimplex.map_map]
  -- The second coordinate of the monotone map `prodStdSimplex.objEquiv z` is the map of `z.2`.
  rfl

private lemma isChain_support_weights_map {n : ℕ} (f : Fin (n + 1) →o Fin (p + 1) × Fin (q + 1))
    (w : StdSimplex ℝ (Fin (n + 1))) :
    IsChain (· ≤ ·) ((w.map f).weights.support : Set (Fin (p + 1) × Fin (q + 1))) :=
  f.monotone.isChain_range.mono fun _ h ↦ by
    classical
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 h))
    exact ⟨i, rfl⟩

private lemma prodComparison_toTop_stdSimplex_injective :
    Function.Injective (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  intro a b hab
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk a
  obtain ⟨n', x', w', rfl⟩ := exists_toTopObjMk b
  rw [prodComparison_toTop_toTopObjMk, prodComparison_toTop_toTopObjMk] at hab
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  have h₁' := congrArg (fun t ↦ (⦋p⦌.toTopHomeo.{u} t).weights) h₁
  have h₂' := congrArg (fun t ↦ (⦋q⦌.toTopHomeo.{u} t).weights) h₂
  simp only [toTopHomeo_toTopObjMk_fst, toTopHomeo_toTopObjMk_snd] at h₁' h₂'
  exact prodStdSimplex.toTopObjMk_eq_of_map_eq (StdSimplex.ext
    (Finsupp.eq_of_mapDomain_eq_of_isChain_support _ _ (fun _ ↦ StdSimplex.weights_nonneg _)
      (fun _ ↦ StdSimplex.weights_nonneg _) (isChain_support_weights_map _ w)
      (isChain_support_weights_map _ w') h₁' h₂'))

private lemma prodComparison_toTop_stdSimplex_surjective :
    Function.Surjective (prodComparison toTop (Δ[p] : SSet.{u}) Δ[q]) := by
  rintro ⟨a, b⟩
  obtain ⟨v, rfl⟩ := ⦋p⦌.toTopHomeo.{u}.symm.surjective a
  obtain ⟨v', rfl⟩ := ⦋q⦌.toTopHomeo.{u}.symm.surjective b
  obtain ⟨W, hW, hc, h₁, h₂⟩ := Finsupp.exists_nonneg_isChain_mapDomain v.weights v'.weights
    v.nonneg v'.nonneg (v.total.trans v'.total.symm)
  have htot : W.sum (fun _ r ↦ r) = 1 := by
    rw [← v.total, ← h₁, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  let W' : StdSimplex ℝ (Fin (p + 1) × Fin (q + 1)) := ⟨W, hW, htot⟩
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
  · rw [toTopHomeo_toTopObjMk_fst, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply, hu]
    exact StdSimplex.ext h₁
  · rw [toTopHomeo_toTopObjMk_snd, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply, hu]
    exact StdSimplex.ext h₂

private lemma isHomeomorph_prodComparison_toTop_stdSimplex :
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
  obtain ⟨n, z, w, hw, rfl⟩ := exists_toTopObjMk_weights_ne_zero a
  obtain ⟨n', z', w', hw', rfl⟩ := exists_toTopObjMk_weights_ne_zero b
  rw [prodComparison_toTop_toTopObjMk, prodComparison_toTop_toTopObjMk] at hab
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
  obtain ⟨k, x, π, π', hx, hx', hπ⟩ := exists_eq_map_of_toTopObjMk_eq hw hw' h₁
  obtain ⟨l, y, ρ, ρ', hy, hy', hρ⟩ := exists_eq_map_of_toTopObjMk_eq hw hw' h₂
  have key {m : ℕ} (z : (X ⊗ Y) _⦋m⦌) (v : StdSimplex ℝ (Fin (m + 1))) (θ : ⦋m⦌ ⟶ ⦋k⦌)
      (θ' : ⦋m⦌ ⟶ ⦋l⦌) (h₁ : X.map θ.op x = z.1) (h₂ : Y.map θ'.op y = z.2) :
      toTopObjMk z v = toTop.map (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y)
        (toTopObjMk ((stdSimplex.objEquiv.symm θ, stdSimplex.objEquiv.symm θ') :
          (Δ[k] ⊗ Δ[l] : SSet.{u}) _⦋m⦌) v) := by
    rw [toTop_map_toTopObjMk]
    exact congrArg (toTopObjMk · v) (Prod.ext h₁.symm h₂.symm)
  rw [key z w π ρ hx hy, key z' w' π' ρ' hx' hy']
  refine congrArg _ (prodComparison_toTop_stdSimplex_injective ?_)
  rw [prodComparison_toTop_toTopObjMk, prodComparison_toTop_toTopObjMk]
  exact Prod.ext (toTopObjMk_objEquiv_symm_eq hπ) (toTopObjMk_objEquiv_symm_eq hρ)

/-- The comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` is surjective. -/
theorem prodComparison_toTop_surjective : Function.Surjective (prodComparison toTop X Y) := by
  rintro ⟨a, b⟩
  obtain ⟨n, x, w, rfl⟩ := exists_toTopObjMk a
  obtain ⟨m, y, v, rfl⟩ := exists_toTopObjMk b
  obtain ⟨c, hc⟩ := prodComparison_toTop_stdSimplex_surjective (p := n) (q := m)
    (⦋n⦌.toTopHomeo.{u}.symm w, ⦋m⦌.toTopHomeo.{u}.symm v)
  refine ⟨toTop.map (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y) c, ?_⟩
  rw [prodComparison_toTop_map_tensorHom, hc, toTop_map_yonedaEquiv_symm_toTopHomeo_symm,
    toTop_map_yonedaEquiv_symm_toTopHomeo_symm]

/-- The comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|` is bijective. -/
theorem prodComparison_toTop_bijective : Function.Bijective (prodComparison toTop X Y) :=
  ⟨prodComparison_toTop_injective X Y, prodComparison_toTop_surjective X Y⟩

section Homeomorph

/-- A function on `(Σ i, A i) × B` is continuous when it is continuous on each `A i × B`. -/
private lemma continuous_sigma_prod {ι B Z : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    [TopologicalSpace B] [TopologicalSpace Z] {F : (Σ i, A i) × B → Z}
    (h : ∀ i, Continuous fun q : A i × B ↦ F (⟨i, q.1⟩, q.2)) : Continuous F :=
  ((continuous_sigma (f := fun p : Σ i, A i × B ↦ F (⟨p.1, p.2.1⟩, p.2.2)) h).comp
    Homeomorph.sigmaProdDistrib.continuous).congr fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- A function on `B × (Σ i, A i)` is continuous when it is continuous on each `B × A i`. -/
private lemma continuous_prod_sigma {ι B Z : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    [TopologicalSpace B] [TopologicalSpace Z] {F : B × (Σ i, A i) → Z}
    (h : ∀ i, Continuous fun q : B × A i ↦ F (q.1, ⟨i, q.2⟩)) : Continuous F :=
  ((continuous_sigma_prod (F := F ∘ Prod.swap) fun i ↦ (h i).comp continuous_swap).comp
    continuous_swap).congr fun _ ↦ rfl

variable {X Y}

/-- A left inverse `g` of the comparison map is continuous on each product of two topological
simplices of `X` and `Y`: there it is the realization of `Δ[k] ⊗ Δ[l] ⟶ X ⊗ Y` composed with the
inverse of the comparison homeomorphism for standard simplices. -/
private lemma continuous_toTopObjMk_prod {g : |X| × |Y| → |X ⊗ Y|}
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
    rw [he, toTop_map_yonedaEquiv_symm_toTopHomeo_symm, toTop_map_yonedaEquiv_symm_toTopHomeo_symm]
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
