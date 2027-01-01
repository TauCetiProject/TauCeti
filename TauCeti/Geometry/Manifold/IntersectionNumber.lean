/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IntersectionIndex
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Homological
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.VectorBundle.Thom.IntersectionPairing
import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation.Naturality
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Diagonal.Orientation
import TauCeti.Geometry.Manifold.TubularNeighborhood.ThomClass
import TauCeti.Topology.VectorBundle.Thom.Tube.Diagonal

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

The proof evaluates the class `c ∈ H²ᵖ(X × X, X × X ∖ Δ; ℤ)` of the diagonal, the Thom class of a
tubular neighbourhood of the diagonal, on `(f × g)_*[M × N]`
(`TauCeti.exists_diagonalClass`). This evaluation is a sum of local evaluations over the pairs with
`f x = g y`, and each of them is the intersection index times the local evaluation of `c` on a slice
`X × {x₀}` (`TauCeti.HomologicalOrientation.localEval_prodMk`). The latter is a sign `ε`, the same
for all points, by which the intersection number and the evaluation of `c` on `M × N` also differ.
The two signs cancel.

Since the evaluation on `M × N` depends only on the homotopy class of `f × g : M × N → X × X`, the
same count holds for the coincidences of any two maps `a, b : M × N → X` with `(a, b)` homotopic to
`f × g` (`TauCeti.HomologicalOrientation.`
`intersectionPairing_map_intFundamentalClass_eq_sum_intersectionIndex_of_homotopic`). The maps `a`
and `b` may depend on both variables, so two maps with infinitely many coincidences, such as
`f = g`, can be moved apart near some of them only.

## Main results

* `TauCeti.exists_diagonalClass`: a class supported on the diagonal of `X × X` which computes
  intersection numbers.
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

include hn in
/-- **The relative diagonal class.** Let `X` be a closed connected smooth orientable manifold of
dimension `2p > 0`, with a homological orientation `oX`. There are a class
`c ∈ H²ᵖ(X × X, X × X ∖ Δ; ℤ)` supported on the diagonal and a sign `ε = ±1` such that the image of
`c` in `H²ᵖ(X × X; ℤ)` has the value `ε` on every slice `X × {x₀}`, and
`f_*[M] · g_*[N] = ε (-1)ᵖᵖ ⟨c, (f × g)_*[M × N]⟩` for all maps `f : M → X` and `g : N → X` from
closed oriented `p`-manifolds. -/
theorem exists_diagonalClass [Orientable I X] (hp : p ≠ 0) :
    ∃ (c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p)) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧
      (∀ x₀ : X, (oX.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨fun x ↦ (x, x₀), by fun_prop⟩
        ((TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p) c)).down = ε) ∧
      ∀ {M N EM EN : Type} [TopologicalSpace M] [T2Space M]
        [CompactSpace M] [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
        [ChartedSpace EM M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [ChartedSpace EN N]
        [ChartedSpace (EM × EN) (M × N)] (oM : HomologicalOrientation M EM p)
        (oN : HomologicalOrientation N EN p) (hM : finrank ℝ EM = p) (hN : finrank ℝ EN = p)
        (f : C(M, X)) (g : C(N, X)),
        oX.intersectionPairing hn rfl
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
              (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)) =
          ε * ((-1) ^ (p * p) * ((oM.prod hM oN).evalFundamentalClass
              (by rw [finrank_prod, hM, hN]) (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.prodMap g)
              ((TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
                (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p)
                  c)).down) := by
  obtain ⟨o'⟩ := Orientable.nonempty_orientation (I := I) (M := X)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  let o := o'.reindex (finCongr hn)
  let δ : SmoothEmbedding I (I.prod I) ∞ X (X × X) := SmoothEmbedding.diagonal
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hdim : finrank ℝ EX = finrank ℝ (EX × EX) - finrank ℝ EX := by simp [finrank_prod]
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact EX X
  let := δ.instTopologicalSpaceNormalBundle (K := EX) h0
  let := δ.normalSpaceFiberBundle h0 hdim
  have := δ.normalSpaceVectorBundle h0 hdim
  have hδ : IsClosed (range (⟨δ, δ.contMDiff.continuous⟩ : C(X, X × X))) :=
    (isCompact_range (map_continuous _)).isClosed
  obtain ⟨ε, hε, h₁, h₂⟩ := exists_evalFundamentalClass_tubeExtension_diagonal oX hn hn
    (δ.isOpenEmbedding_tube hdim) (δ := ⟨δ, δ.contMDiff.continuous⟩) (δ.tube_zeroSection hdim) hδ
    (fun x ↦ SmoothEmbedding.diagonal_apply x)
    ((SmoothEmbedding.diagonalNormalOrientation o).isThomClass_thomClass hn)
  have hr : range (⟨δ, δ.contMDiff.continuous⟩ : C(X, X × X)) = diagonal X := by
    rw [← range_diag]
    exact congrArg range SmoothEmbedding.coe_diagonal
  rw [← hr]
  refine ⟨(tubeCohomologyIso _ ℤ _ EX _ (δ.isOpenEmbedding_tube hdim) (δ.tube_zeroSection hdim) hδ
    _).inv ((SmoothEmbedding.diagonalNormalOrientation o).thomClass hn), ε, hε, fun x₀ ↦ ?_,
    fun oM oN hM hN f g ↦ ?_⟩
  · rw [← h₁ x₀, tubeExtension_apply]
  · rw [h₂ oM oN hM hN f g, tubeExtension_apply]

namespace HomologicalOrientation

variable {M N EM EN : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [FiniteDimensional ℝ EN] [ChartedSpace EN N] [ChartedSpace (EM × EN) (M × N)]

omit [ConnectedSpace X] in
/-- The evaluation on `(a, b)_*[P]` of a class of the diagonal whose value on every slice is
`ε` is the sum of the intersection indices times `ε`. -/
private theorem evalFundamentalClass_prodMk_eq_sum_mul {P EP : Type} [TopologicalSpace P]
    [T2Space P] [CompactSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [ChartedSpace EP P]
    (c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p)) {ε : ℤ}
    (hε : ∀ x₀ : X, (oX.evalFundamentalClass hn (ModuleCat.of ℤ (ULift.{0} ℤ))
      ⟨fun x ↦ (x, x₀), by fun_prop⟩
      ((TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p) c)).down = ε)
    (oP : HomologicalOrientation P EP (p + p)) (hP : finrank ℝ EP = p + p) (a b : C(P, X))
    (hfin : {q | a q = b q}.Finite) :
    (oP.evalFundamentalClass hP (ModuleCat.of ℤ (ULift.{0} ℤ)) (a.prodMk b)
      ((TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + p) c)).down =
      (∑ q ∈ hfin.toFinset, oP.intersectionIndex oX a b q) * ε := by
  have hpre : (a.prodMk b) ⁻¹' (diagonal X)ᶜᶜ = {q | a q = b q} := by
    ext; simp
  -- The slice through `x₀` meets the diagonal only in `x₀`.
  have hslice (x₀ : X) : (oX.localEval (ModuleCat.of ℤ (ULift.{0} ℤ)) c
      ((ContinuousMap.id X).prodMk (.const X x₀)) x₀).down = ε := by
    have h₀ : ((ContinuousMap.id X).prodMk (.const X x₀)) ⁻¹' (diagonal X)ᶜᶜ = {x₀} := by
      ext; simp
    have h := oX.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval
      (ModuleCat.of ℤ (ULift.{0} ℤ)) c ((ContinuousMap.id X).prodMk (.const X x₀)) hn
      (h₀ ▸ finite_singleton x₀)
    simp only [h₀, Finite.toFinset_singleton, Finset.sum_singleton] at h
    exact (congrArg ULift.down h).symm.trans (hε x₀)
  rw [oP.evalFundamentalClass_singularCohomologyπ_eq_sum_localEval _ c _ hP (hpre ▸ hfin),
    Finset.sum_mul]
  refine (map_sum (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ) _ _).trans ?_
  simp only [hpre]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h := oP.localEval_prodMk oX a b hn _ c q
  refine (congrArg ULift.down h).trans ?_
  refine (ULift.smul_down _ _).trans ?_
  rw [hslice, smul_eq_mul]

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
  obtain ⟨c, ε, hε, hs, hc⟩ := exists_diagonalClass I oX hn hp
  rw [hc oM oN hM hN f g, (oM.prod hM oN).evalFundamentalClass_eq_of_homotopic _ _ hab,
    evalFundamentalClass_prodMk_eq_sum_mul oX hn c hs _ _ a b hfin]
  rcases hε with rfl | rfl <;> ring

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
