/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek
public import TauCeti.Geometry.Manifold.PontryaginThom.Point
import Mathlib.Algebra.BigOperators.ModEq
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The Pontryagin–Thom collapse of finitely many framed points

Let `M` be a compact oriented `k`-manifold, `k ≥ 1`, and `τ : S × ℝᵏ → M` a framed tube around a
finite set of points: a core `f : S → M` with `S` finite and discrete. Each point `f s` is itself
the core of the framed tube `v ↦ τ (s, v)` (`TauCeti.IsFramedTube.comp_prodMap_const`), whose
collapse `M → Sᵏ` has degree `±1`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`); this sign
records whether the framing at `f s` agrees with the orientation of `M`, when `Sᵏ` is oriented by
the chart `ℝᵏ → Sᵏ` of the complement of the basepoint
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_iff`).

The collapse of the whole tube has as degree the sum of these signs
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_sum`): it is the signed count of the
framed points. Indeed the degree is the sum of the local indices of the collapse over its fibre
above the image of the origin, which is the core
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex`), and near `f s` the
collapse of `τ` agrees with the collapse of the tube around the single point `f s`, since both
read the normal coordinate on the open set `τ ({s} × ℝᵏ)`. Reading each sign against one
orientation of `ℝᵏ`, the degree is the sign of the chart `ℝᵏ → Sᵏ` of the complement of the
basepoint times the sum of the signs of the framings
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum`). In particular the
degree has the parity of the number of points
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_modEq_card`): the mod-2 degree of the
collapse counts the framed points without orientations.

For instance, for two antipodal points `e₀` and `-e₀` of the circle with framings of the same
orientation the collapse has degree twice the sign of the framing at `e₀` relative to the chart
`ℝ → S¹` of the complement of the basepoint
(`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube`), and with opposite orientations it
has degree `0` (`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube'`).

Capping with the fundamental class of `M` reads the class `c^*u` pulled back by the collapse `c`
from a top-degree class `u ∈ Hᵏ(Sᵏ; L)` as the signed core. When `M` is path-connected,

`[M] ⌢ c^*u = ε • ∑ₛ εₛ • [f s] ⟨u, [Sᵏ]⟩`

in `H₀(M; L)`
(`TauCeti.IsFramedTube.singularCapAddHom_singularCohomologyMap_pontryaginThomSphereMap`),
where `ε` is the sign of the chart `ℝᵏ → Sᵏ` of the complement of the basepoint, `εₛ` is the sign
of the framing at `s`, both read against one orientation of `ℝᵏ`, and `[f s] r ∈ H₀(M; L)` is the
class of the point `f s` with coefficient `r`. For a single framed point this is
`[M] ⌢ c^*u = deg c • [x] ⟨u, [Sᵏ]⟩`, with the point counted positively exactly when its framing
agrees with the orientation of `M` relative to the chart of the sphere. For the empty core the
collapse is constant, and `c^*u = 0` already in cohomology
(`TauCeti.IsFramedTube.singularCohomologyMap_pontryaginThomSphereMap_eq_zero_of_isEmpty`),
matching the vanishing of the class of the empty core.

## Main results

* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_sum`: the collapse of a framed tube with
  finite core has degree the sum of the degrees of the collapses of its points.
* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum`: this degree is the
  sign of the chart of the sphere times the sum of the signs of the framings.
* `TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_modEq_card`: this degree is congruent to
  the number of points modulo `2`.
* `TauCeti.IsFramedTube.singularCapAddHom_singularCohomologyMap_pontryaginThomSphereMap`:
  `[M] ⌢ c^*u` is the signed sum of the classes of the framed points, scaled by `⟨u, [Sᵏ]⟩`.
* `TauCeti.IsFramedTube.singularCohomologyMap_pontryaginThomSphereMap_eq_zero_of_isEmpty`: the
  collapse of the empty core induces zero in positive-degree cohomology.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia,
  1965, §7 (the Pontryagin construction) and §5 (the degree as a signed count of preimages).
-/

public section

open CategoryTheory MonoidalCategory Function Metric Module Set Topology

namespace TauCeti

namespace IsFramedTube

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : ℕ}
  (o : HomologicalOrientation M E k)
  (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)
  (hE : finrank ℝ E = k)

/-- **The degree of a collapse is the signed count of the framed points.** Let `τ : S × ℝᵏ → M`
be a framed tube in a compact oriented `k`-manifold, `k ≥ 1`, around a finite discrete core `S`.
Then the degree of the Pontryagin–Thom collapse `M → Sᵏ` is the sum, over `s ∈ S`, of the degrees
of the collapses of the tubes `v ↦ τ (s, v)` around the single points `f s`, each of which is `±1`
(`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`). -/
theorem degree_pontryaginThomSphereMap_eq_sum {S : Type} [TopologicalSpace S] [Fintype S]
    [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M} (h : IsFramedTube f τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      ∑ s, o.degree o' hE (pontryaginThomSphereMap
        (h.comp_prodMap_const (isOpen_discrete {s})).isOpenEmbedding s₀) := by
  have hfin : (ContinuousMap.id M ⁻¹' range f).Finite := by simpa using finite_range f
  have hset : hfin.toFinset = Finset.univ.map ⟨f, h.isEmbedding.injective⟩ := by ext; simp
  have hdeg := h.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex o o' hE s₀ hk
    (ContinuousMap.id M) hfin
  rw [ContinuousMap.comp_id, hset, Finset.sum_map] at hdeg
  simp only [Function.Embedding.coeFn_mk] at hdeg
  rw [hdeg]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- Near `f s` the two collapses agree, so their local indices there agree.
  rw [degree_pontryaginThomSphereMap_point_eq_localIndex o o' hE
    (h.comp_prodMap_const (isOpen_discrete {s})) s₀ hk]
  refine o.localIndex_congr o' finrank_euclideanSpace_fin ?_
  have hc := h.pontryaginThomCollapse_eventuallyEq_comp_prodMap_const (isOpen_discrete {s})
  filter_upwards [hc] with m hm
  simp [coe_pontryaginThomSphereMap, hm]

/-- **The degree of a collapse is the signed count of the framings.** Let `τ : S × ℝᵏ → M` be a
framed tube in a compact oriented `k`-manifold, `k ≥ 1`, around a finite discrete core `S`, and
`oV` an orientation of `ℝᵏ`. Then the degree of the Pontryagin–Thom collapse `M → Sᵏ` is the sign
of the chart `ℝᵏ → Sᵏ` of the complement of the basepoint times the sum, over `s ∈ S`, of the
signs of the framings `v ↦ τ (s, v)`, all read against `oV`. -/
theorem degree_pontryaginThomSphereMap_eq_localIndex_mul_sum
    (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k) {S : Type} [TopologicalSpace S]
    [Fintype S] [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M}
    (h : IsFramedTube f τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      oV.localIndex o' (onePointSphereChart k s₀) 0 * ∑ s, oV.localIndex o (h.framing s) 0 := by
  rw [h.degree_pontryaginThomSphereMap_eq_sum o o' hE s₀ hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : IsOpen ({s} : Set S) := isOpen_discrete {s}
  rw [(h.comp_prodMap_const hs).degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex
      o o' hE oV s₀ hk, h.framing_comp_prodMap_const hs]

/-- **The mod-2 degree of a collapse counts the framed points.** The Pontryagin–Thom collapse
`M → Sᵏ` of a framed tube around a finite discrete core `S` in a compact oriented `k`-manifold,
`k ≥ 1`, has degree congruent modulo `2` to the number of points of `S`. -/
theorem degree_pontryaginThomSphereMap_modEq_card {S : Type} [TopologicalSpace S] [Fintype S]
    [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M} (h : IsFramedTube f τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) ≡ Fintype.card S [ZMOD 2] := by
  rw [h.degree_pontryaginThomSphereMap_eq_sum o o' hE s₀ hk, Fintype.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one]
  refine Int.ModEq.sum fun s _ ↦ ?_
  -- Each framed point contributes `±1`, which is `1` modulo `2`.
  rcases (h.comp_prodMap_const (isOpen_discrete {s}))
    |>.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one o o' hE s₀ hk with hs | hs <;>
    simp [hs, Int.ModEq]

section Cap

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- **Capping with the class of a collapse gives the signed core.** Let `τ : S × ℝᵏ → M` be a
framed tube in a compact path-connected oriented `k`-manifold, `k ≥ 1`, around a finite discrete
core `f : S → M`, let `c : M → Sᵏ` be its collapse and `u ∈ Hᵏ(Sᵏ; L)`. Then
`[M] ⌢ c^*u = ε • ∑ₛ εₛ • [f s] ⟨u, [Sᵏ]⟩` in `H₀(M; L)`, where `ε` is the sign of the chart
`ℝᵏ → Sᵏ` of the complement of the basepoint and `εₛ` the sign of the framing at `s`, both read
against an orientation `oV` of `ℝᵏ`, and `⟨u, [Sᵏ]⟩ ∈ L` is the augmentation of `[Sᵏ] ⌢ u`. -/
theorem singularCapAddHom_singularCohomologyMap_pontryaginThomSphereMap [PathConnectedSpace M]
    (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k) {S : Type} [TopologicalSpace S]
    [Fintype S] [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M}
    (h : IsFramedTube f τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k)
    (L : ModuleCat.{0} ℤ)
    (u : (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L k) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom (Nat.add_zero k)
        (o.fundamentalClass hE) ((TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomSphereMap h.isOpenEmbedding s₀)) k).hom u) =
      oV.localIndex o' (onePointSphereChart k s₀) 0 • ∑ s, oV.localIndex o (h.framing s) 0 •
        (singularHomology₀Section L (X := TopCat.of M) (f s)).hom
          (((TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).singularHomology₀ε L).hom
            ((TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).singularCapAddHom ℤ
              (ρ_ _).inv (ρ_ L).hom (Nat.add_zero k)
              (o'.fundamentalClass finrank_euclideanSpace_fin) u)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  obtain ⟨x⟩ := ‹PathConnectedSpace M›.nonempty
  rw [o.singularCapAddHom_singularCohomologyMap_eq_degree_smul hE o' finrank_euclideanSpace_fin L
    _ u x, h.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum o o' hE oV s₀ hk, mul_smul]
  -- Distribute the sum of the signs over the class, through `n ↦ n • v`.
  refine congrArg _ ((map_sum (zmultiplesHom
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj L).obj (TopCat.of M))
      _) _ _).trans
    (Finset.sum_congr rfl fun s _ ↦ ?_))
  -- On a path-connected space every point has the same class.
  rw [zmultiplesHom_apply,
    singularHomology₀Section_eq_of_pathConnectedSpace L (X := TopCat.of M) x (f s)]

omit [CompactSpace M] in
/-- **The collapse of the empty core vanishes in cohomology.** For a framed tube with empty core,
the Pontryagin–Thom collapse `M → Sᵏ` is the constant map to the basepoint, so it induces zero on
singular cohomology in every positive degree. -/
theorem singularCohomologyMap_pontryaginThomSphereMap_eq_zero_of_isEmpty {C : Type*} [Category C]
    [Limits.HasCoproducts.{0} C] [Abelian C] {R : C} {K : Type*} [Ring K] [Linear K C] {N : C}
    {S : Type} [TopologicalSpace S] [CompactSpace S] [IsEmpty S]
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {n : ℕ} (hn : n ≠ 0) :
    TopCat.singularCohomologyMap (R := R) (k := K) (M := N)
      (TopCat.ofHom (pontryaginThomSphereMap hτ s₀)) n = 0 := by
  refine TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic ⟨s₀, ?_⟩ hn
  -- No point of `M` lies in the empty tube, so the collapse is constant at the basepoint.
  have hc : pontryaginThomSphereMap hτ s₀ = ContinuousMap.const M s₀ :=
    ContinuousMap.ext fun m ↦ pontryaginThomSphereMap_of_notMem_range hτ s₀
      fun ⟨p, _⟩ ↦ isEmptyElim p.1
  rw [TopCat.hom_ofHom, hc]

end Cap

end IsFramedTube

end TauCeti
