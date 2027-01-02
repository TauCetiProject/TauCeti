/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Geometry.Manifold.IntersectionNumber.Diagonal.Pairing

/-!
# The intersection number as a sum of local intersection indices

Let `X` be a closed connected oriented smooth manifold of dimension `2p`, and let `f : M → X` and
`g : N → X` be continuous maps from closed oriented `p`-manifolds. If `f x = g y` for only finitely
many pairs `(x, y)`, then the homological intersection number of the two maps is, up to the sign
`(-1)ᵖᵖ`, the sum of their local intersection indices at these pairs:

`f_*[M] · g_*[N] = (-1)ᵖᵖ ∑_{f x = g y} o_{M × N}.intersectionIndex oX (f ∘ pr₁) (g ∘ pr₂) (x, y)`

(`TauCeti.HomologicalOrientation.`
`intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex`). The local index at `(x, y)`
(`TauCeti.HomologicalOrientation.intersectionIndex`) is the local index of the difference
`φ (f x') - φ (g y')`, a map of oriented `2p`-manifolds with an isolated zero at `(x, y)`, for a
chart `φ` of `X` around the common value which carries `oX` to the chosen orientation of the model
space (`TauCeti.HomologicalOrientation.intersectionIndex_eq_localIndex_sub`). No transversality or
smoothness of `f` and `g` is needed, and the maps need not be injective: each branch through a
common value counts separately. For `p = 2`, maps of surfaces into a four-manifold, the global sign
is `+`
(`TauCeti.HomologicalOrientation.intersectionForm_mapFundamentalClass_eq_sum_intersectionIndex`).

The proof reads the intersection pairing through the diagonal class
(`TauCeti.HomologicalOrientation.diagonalPairing_eq_intersectionPairing`), for which the count is
known on manifolds which need not be compact
(`TauCeti.HomologicalOrientation.diagonalPairing_map_intFundamentalClass_of_homotopic`).

Since the count depends only on the homotopy class of `f × g : M × N → X × X`, it holds for the
coincidences of any two maps `a, b : M × N → X` with `(a, b)` homotopic to `f × g`
(`TauCeti.HomologicalOrientation.`
`intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex_of_homotopic`). The maps `a`
and `b` may depend on both variables, so two maps with infinitely many coincidences, such as
`f = g`, can be moved apart near some of them only.

## Main results

* `TauCeti.HomologicalOrientation.`
  `intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex`: the intersection number of
  two maps of closed oriented manifolds of half the dimension is the signed sum of their local
  intersection indices.
* `TauCeti.HomologicalOrientation.`
  `intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex_of_homotopic`: the same
  count for a perturbation of the pair of maps.
* `TauCeti.HomologicalOrientation.`
  `intersectionForm_mapFundamentalClass_eq_sum_intersectionIndex`: for two maps of closed oriented
  surfaces into a closed oriented four-manifold, the value of the intersection form is the sum of
  the local intersection indices.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VIII, §13 (intersection
  numbers of singular chains).
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11 and §12.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 (intersection numbers of curves in a
  four-manifold).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module MonoidalCategory Set Topology

namespace TauCeti

open scoped _root_.Manifold ContDiff

variable {X EX H : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace H]
  (I : ModelWithCorners ℝ EX H) [I.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]
  [ChartedSpace EX X] {p : ℕ} (oX : HomologicalOrientation X EX (p + p))
  (hn : finrank ℝ EX = p + p)

namespace HomologicalOrientation

variable {M N EM EN : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [FiniteDimensional ℝ EN] [ChartedSpace EN N] [ChartedSpace (EM × EN) (M × N)]

/-- **The intersection number is computed by any perturbation of the pair of maps.** Let `X` be a
closed connected smooth manifold of dimension `2p > 0`, orientable, with a homological orientation
`oX`, and let `f : M → X` and `g : N → X` be continuous maps from closed oriented `p`-manifolds.
Let `a, b : M × N → X` be maps such that `(a, b)` is homotopic to `f × g` as a map to `X × X`, with
only finitely many coincidences. Then the intersection number `f_*[M] · g_*[N]` is `(-1)ᵖᵖ` times
the sum of the intersection indices of `a` and `b` at their coincidences, for the product
orientation of `M × N`. The maps `a` and `b` may depend on both variables, so `f` and `g` can be
moved apart near some of their coincidences only. -/
theorem intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex_of_homotopic
    [Orientable I X] (hp : p ≠ 0) (oM : HomologicalOrientation M EM p)
    (oN : HomologicalOrientation N EN p) (hM : finrank ℝ EM = p) (hN : finrank ℝ EN = p)
    (f : C(M, X)) (g : C(N, X)) {a b : C(M × N, X)} (hab : (f.prodMap g).Homotopic (a.prodMk b))
    (hfin : {q | a q = b q}.Finite) :
    oX.intersectionPairing hn rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
      (-1) ^ (p * p) * ∑ q ∈ hfin.toFinset, (oM.prod hM oN).intersectionIndex oX a b q := by
  have := ChartedSpace.secondCountable_of_sigmaCompact EX X
  rw [← oX.diagonalPairing_eq_intersectionPairing I hn (by omega : p + p ≠ 0) rfl,
    oX.diagonalPairing_map_intFundamentalClass_of_homotopic I hn (by omega : p + p ≠ 0) oM oN hM hN
      f g hab hfin, finsum_intersectionIndex_eq_sum _ _ _ _ hfin,
    neg_one_pow_mul_eq_neg_one_pow_of_even_add (⟨p, rfl⟩ : Even (p + p))]

/-- **The intersection number is the sum of the local intersection indices.** Let `X` be a closed
connected smooth manifold of dimension `2p > 0`, orientable, with a homological orientation
`oX`. Let `f : M → X` and `g : N → X` be continuous maps from closed oriented `p`-manifolds with
`f x = g y` for only finitely many pairs `(x, y)`. Then the intersection number `f_*[M] · g_*[N]` is
`(-1)ᵖᵖ` times the sum over these pairs of the intersection indices of `f ∘ pr₁` and `g ∘ pr₂`, for
the product orientation of `M × N`. -/
theorem intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex
    [Orientable I X] (hp : p ≠ 0) (oM : HomologicalOrientation M EM p)
    (oN : HomologicalOrientation N EN p) (hM : finrank ℝ EM = p) (hN : finrank ℝ EN = p)
    (f : C(M, X)) (g : C(N, X)) (hfin : {q : M × N | f q.1 = g q.2}.Finite) :
    oX.intersectionPairing hn rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
      (-1) ^ (p * p) * ∑ q ∈ hfin.toFinset,
        (oM.prod hM oN).intersectionIndex oX (f.comp .fst) (g.comp .snd) q := by
  exact intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex_of_homotopic I oX hn
    hp oM oN hM hN f g (a := f.comp .fst) (b := g.comp .snd) (.refl _) hfin

/-- **The intersection number of two surfaces in a four-manifold is the sum of the local
intersection indices.** Let `X` be a closed connected oriented smooth four-manifold, and let
`f : M → X` and `g : N → X` be continuous maps from closed oriented surfaces with `f x = g y` for
only finitely many pairs `(x, y)`. Then `f_*[M] · g_*[N]` is the sum over these pairs of the
intersection indices of `f ∘ pr₁` and `g ∘ pr₂`, for the product orientation of `M × N`. -/
theorem intersectionForm_mapFundamentalClass_eq_sum_intersectionIndex [Orientable I X]
    (oX : HomologicalOrientation X EX 4) (hn : finrank ℝ EX = 4)
    (oM : HomologicalOrientation M EM 2)
    (oN : HomologicalOrientation N EN 2) (hM : finrank ℝ EM = 2) (hN : finrank ℝ EN = 2)
    (f : C(M, X)) (g : C(N, X)) (hfin : {q : M × N | f q.1 = g q.2}.Finite) :
    oX.intersectionForm hn rfl (oM.mapFundamentalClass hM f) (oN.mapFundamentalClass hN g) =
      ∑ q ∈ hfin.toFinset, (oM.prod hM oN).intersectionIndex oX (f.comp .fst) (g.comp .snd) q := by
  rw [intersectionForm_apply, uliftIntHomologyIso_hom]
  have h := intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex I
    (p := 2) oX hn two_ne_zero oM oN hM hN f g hfin
  rw [show (-1 : ℤ) ^ (2 * 2) = 1 by norm_num, one_mul] at h
  refine Eq.trans ?_ h
  exact congrArg₂ (fun x y ↦ oX.intersectionPairing hn rfl x y)
    (oM.map_uliftIntIso_mapFundamentalClass hM f) (oN.map_uliftIntIso_mapFundamentalClass hN g)

end HomologicalOrientation

end TauCeti
