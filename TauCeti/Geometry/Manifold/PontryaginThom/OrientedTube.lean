/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Sign
public import TauCeti.Geometry.Manifold.PontryaginThom.EulerClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.ShuffleCross
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# Smooth orientations along framed tubes

Let `τ : S × V → M` be a framed tube around `f : S → M` (`TauCeti.IsFramedTube`), with `S` and
`M` smooth manifolds without boundary oriented by `oS` and `oM`, and the fibre `V` a real normed
space of finite dimension oriented by `ω`. This file shows that if `τ` preserves orientations at
`(s, 0)`, for the product of `oS` with the constant orientation of `V`, then the local cross product
of the framed tube (`TauCeti.IsFramedTube.localCross`, core first) carries the local orientation of
`S` at `s` times that of `V` at `0` to the Koszul sign `(-1) ^ (dim S * dim V)` times the local
orientation of `M` at `f s`
(`TauCeti.IsFramedTube.localCross_tmul_eq_neg_one_pow_smul_toHomologicalOrientation`).

For the fibre `ℂ` with its complex orientation the sign is `1`. So the fundamental classes of
smooth orientations satisfy the orientation convention "core followed by fibre" of the cap formula
for the Euler class: if `τ` preserves orientations along the core, the local class of `[M]` at
`f s` is the image under the tube of the local class of `[S]` at `s` times the complex local
orientation `TauCeti.complexUnitLocalOrientation`
(`TauCeti.IsFramedTube.singularHomologyToLocalHomology_eq_localCross_complexUnitLocalOrientation`).
This is the hypothesis on the core classes of the cap formula
`TauCeti.VectorBundleOrientation.`
`singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq`, which then reads
`[M] ⌢ e(E) = ∑ i, m i • (f i)_*[S i]` for the fundamental classes of the smooth orientations.

The proof compares the two cross products involved. The local cross product of the tube is the
shuffle cross product of local homology read through the tube, which agrees with the cubical local
cross product `TauCeti.localHomologyCross`
(`TauCeti.singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross_zero`). The cubical
local cross product of the local orientations of `oS` and `ω` is the Koszul sign times the local
orientation of the product orientation
(`TauCeti.Manifold.Orientation.coe_prod_toHomologicalOrientation_apply`), and the tube carries the
latter to the local orientation of `M`, since its local index at `(s, 0)` is its orientation sign
(`TauCeti.Manifold.Orientation.localIndex_toHomologicalOrientation`).

## Main results

* `TauCeti.IsFramedTube.localCross_tmul_eq_neg_one_pow_smul_toHomologicalOrientation`: an
  orientation-preserving tube relates the local orientations of the core, the fibre and the
  ambient manifold by the local cross product, up to the Koszul sign.
* `TauCeti.IsFramedTube.singularHomologyToLocalHomology_eq_localCross_complexUnitLocalOrientation`:
  for the fibre `ℂ`, classes whose local images are the smooth local orientations satisfy the
  convention "core followed by fibre" of the Euler class cap formula.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local orientations and fundamental classes) and Section 3.B (the cross product).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remark 9.2.4 (the orientation
  convention "core followed by fibre").
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module Set Topology

open scoped Manifold

namespace TauCeti

/-- On a real inner product space `V`, the constant manifold orientation of `ω` selects at the
origin the local orientation of `V` selected by `ω`. -/
theorem Manifold.Orientation.toHomologicalOrientation_model_zero {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
    (ω : _root_.Orientation ℝ V (Fin (k + 1))) (hV : finrank ℝ V = k + 1) :
    (Manifold.Orientation.model (I := 𝓘(ℝ, V)) ω (by simp [hV])).toHomologicalOrientation hV 0 =
      ω.localOrientation hV := by
  rw [toHomologicalOrientation_apply, localOrientationOfManifoldOrientation_eq,
    orientationAt_model,
    _root_.Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl]
  -- The preferred chart of the model space `V` at `0` is the identity chart.
  rfl

/-- Changing the coefficients of a class of `Hₖ(M; N)` along `φ : N ⟶ N'` and taking its image in
the local homology at `x` is taking the image first and changing the coefficients there. -/
theorem singularHomologyToLocalHomology_singularHomologyFunctor_map {M : Type}
    [TopologicalSpace M] {N N' : ModuleCat.{0} ℤ} (φ : N ⟶ N') (x : M) {k : ℕ}
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj N).obj (TopCat.of M)) :
    singularHomologyToLocalHomology N' x k (((singularHomologyFunctor _ k).map φ).app _ z) =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap φ k
        (singularHomologyToLocalHomology N x k z) := by
  refine (singularHomologyToLocalHomology_eq_singularHomologyπ N' x _).trans (Eq.trans ?_
    (congrArg _ (singularHomologyToLocalHomology_eq_singularHomologyπ N x z).symm))
  exact ConcreteCategory.congr_hom ((TopPair.toSSetPair.obj
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))).homologyπ_coefficient_naturality φ k) z

namespace IsFramedTube

section Tube

variable {S M V : Type} [TopologicalSpace S] [TopologicalSpace M] [NormedAddCommGroup V]
  {f : S → M} {τ : S × V → M}

/-- The tube of a framed tube as a continuous map. -/
private def tubeContinuousMap (h : IsFramedTube f τ) : C(S × V, M) :=
  ⟨τ, h.isOpenEmbedding.continuous⟩

/-- Only the point `(s, 0)` of the tube lies over `f s`. -/
private lemma tubeContinuousMap_preimage_subset (h : IsFramedTube f τ) (s : S) :
    h.tubeContinuousMap ⁻¹' {f s} ⊆ {s} ×ˢ ({0} : Set V) := by
  rintro p (hp : τ p = f s)
  rw [← h.apply_zero s] at hp
  rw [h.isOpenEmbedding.injective hp]
  exact ⟨rfl, rfl⟩

/-- **The local cross product of a tube through the product pair.** The local cross product of a
framed tube at `s` is the shuffle cross product of local homology, read in `ULift ℤ` through the
right unitor and in the local homology of `S × V` at `{s} × {0}` through `TauCeti.prodPairIso`,
followed by the tube and by the left unitor. -/
private lemma localCross_eq_comp_localHomologyMap (h : IsFramedTube f τ) (s : S) (q r : ℕ) :
    h.localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s q r (q + r) rfl =
      (HomologicalComplex.homologyCross
          ((TopPair.ofSubset ({s}ᶜ : Set (TopCat.of S))).singularChainComplex
            (ModuleCat.of ℤ (ULift.{0} ℤ)))
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularChainComplex
            (𝟙_ (ModuleCat.{0} ℤ))) q r (q + r) rfl ≫
        HomologicalComplex.homologyMap (TopCat.shufflePair (TopCat.of S) (TopCat.of V) {s}ᶜ
          {0}ᶜ (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))) (q + r) ≫
        TopPair.singularHomologyCoefficientMap (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
          (TopPair.ofSubset (CartesianMonoidalCategory.fst (TopCat.of S) (TopCat.of V) ⁻¹' {s}ᶜ ∪
            CartesianMonoidalCategory.snd (TopCat.of S) (TopCat.of V) ⁻¹' {0}ᶜ)) (q + r) ≫
        TopPair.singularHomologyMap (prodPairIso {s} {0}).hom (ModuleCat.of ℤ (ULift.{0} ℤ))
          (q + r)) ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) h.tubeContinuousMap
          (h.tubeContinuousMap_preimage_subset s) (q + r) ≫
        (TopPair.ofSubset ({f s}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap
          (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (q + r) := by
  -- The tube at `s`, as a map of pairs, is the identification of the product pair followed by the
  -- tube itself.
  have hpair : h.localPairMap s = (prodPairIso {s} {0}).hom ≫
      TopPair.ofSubsetMap (X := TopCat.of (S × V)) (Y := TopCat.of M) (B := ({s} ×ˢ {0})ᶜ)
        (B' := {f s}ᶜ) (TopCat.ofHom h.tubeContinuousMap)
        (fun _ hp hp' ↦ hp (h.tubeContinuousMap_preimage_subset s hp')) :=
    TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, prodPairIso_hom_fst]
      ext p
      refine (h.localPairMap_fst_apply s p).trans ?_
      -- `erw`: the ambient space of `TopPair.ofSubset` is `TopCat.of (S × V)` only after
      -- unfolding it, so `TopPair.ofSubsetMap_fst_apply` does not match syntactically.
      erw [ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply]
      rfl)
  -- The coefficient braiding is the right unitor followed by the inverse of the left unitor.
  have hβ : (β_ (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))).hom =
      (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom ≫ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv := by
    rw [← braiding_leftUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [localCross_def, hpair, TopPair.singularHomologyMap_comp, localHomologyMap_def,
    ← TopPair.singularHomologyCoefficientMap_def, hβ, TopPair.singularHomologyCoefficientMap_comp,
    Category.assoc, ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap]

end Tube

section Smooth

variable {S M V E F H H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless] [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [IsManifold I 1 S] [ChartedSpace E S] [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold J 1 M] [ChartedSpace F M] {m : ℕ}

/-- **An orientation-preserving tube relates the local orientations by the local cross product.**
Let `τ : S × V → M` be a framed tube around `f`, with `S` and `M` smooth manifolds without
boundary of dimensions `m + 1` and `m + 1 + k + 1` oriented by `oS` and `oM`, and `V` a real normed
space of dimension `k + 1` oriented by `ω`. If `τ` preserves orientations at `(s, 0)` for the
product of `oS` with the constant orientation of `ω`, then for any class `y ∈ H_{m+1}(S; ℤ)` whose
image in the local homology at `s` is the local orientation of `oS`, the local cross product of
the tube, core first, carries the local class of `y` at `s` times the local orientation of `ω`
(read with the unit coefficients of the fibre) to `(-1) ^ ((m + 1) (k + 1))` times the local
orientation of `oM` at `f s` (read with the coefficients `ℤ ⊗ ULift ℤ` of the local cross
product). -/
theorem localCross_tmul_eq_neg_one_pow_smul_toHomologicalOrientation [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [ChartedSpace (E × V) (S × V)] {k : ℕ}
    {f : S → M} {τ : S × V → M} (h : IsFramedTube f τ)
    (hE : finrank ℝ E = m + 1) (hV : finrank ℝ V = k + 1) (hF : finrank ℝ F = m + 1 + k + 1)
    (oS : Manifold.Orientation I S (Fin (m + 1))) (ω : _root_.Orientation ℝ V (Fin (k + 1)))
    (oM : Manifold.Orientation J M (Fin (m + 1 + (k + 1)))) (s : S)
    (hτ : Manifold.Orientation.IsOrientationPreservingAt
      (oS.prod (Manifold.Orientation.model (I := 𝓘(ℝ, V)) ω (by simp [hV]))) oM τ (s, 0))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))
    (hy : singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s (m + 1) y =
      (oS.toHomologicalOrientation hE s).val) :
    (h.localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s (m + 1) (k + 1) (m + 1 + (k + 1)) rfl).hom
        (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s (m + 1) y ⊗ₜ
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of V))).singularHomologyCoefficientMap
            integralCoeffIso.hom (k + 1)
            ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) ω (by simp [hV])).toHomologicalOrientation
              hV 0).val) =
      ((-1 : ℤ) ^ ((m + 1) * (k + 1))) •
        (TopPair.ofSubset ({f s}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap
          (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (m + 1 + (k + 1))
          (oM.toHomologicalOrientation hF (f s)).val := by
  set oV := Manifold.Orientation.model (I := 𝓘(ℝ, V)) ω (by simp [hV])
  set u := (oS.toHomologicalOrientation hE s).val
  set w := (oV.toHomologicalOrientation hV 0).val
  set τc := h.tubeContinuousMap
  have hs := h.tubeContinuousMap_preimage_subset s
  -- The product orientation at `(s, 0)` is the Koszul sign times the local cross product.
  have hEV : finrank ℝ (E × V) = m + 1 + k + 1 := by rw [finrank_prod, hE, hV]; omega
  have hprod := HomologicalOrientation.coe_prod_apply hE (oS.toHomologicalOrientation hE)
    (oV.toHomologicalOrientation hV) (s, 0)
  rw [Manifold.Orientation.coe_prod_toHomologicalOrientation_apply hE hV oS oV (s, 0)] at hprod
  -- The tube carries the product orientation at `(s, 0)` to that of `M` at `f s`: its local index
  -- there is its orientation sign, `1`.
  have hs' : τc ⁻¹' {f s} ⊆ {(s, 0)} := hs.trans singleton_prod_singleton.subset
  have hloc := (HomologicalOrientation.localIndex_eq_iff_of_preimage_subset
    ((oS.prod oV).toHomologicalOrientation hEV) (oM.toHomologicalOrientation hF) hF τc
    (h.apply_zero s) hs').1
    ((Manifold.Orientation.localIndex_toHomologicalOrientation hEV hF (oS.prod oV) oM τc
      hτ.isInvertible_mfderiv).trans (Manifold.Orientation.orientationSign_eq_one_iff.2 hτ))
  rw [one_smul] at hloc
  have hA : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) τc hs (m + 1 + (k + 1))
      (localHomologyCross {s} ({0} : Set V) (m + 1) (k + 1) (u ⊗ₜ w)) =
      ((-1 : ℤ) ^ ((m + 1) * (k + 1))) • (oM.toHomologicalOrientation hF (f s)).val := by
    rw [← localHomologyRestriction_comp_localHomologyMap _ τc singleton_prod_singleton.ge hs',
      ConcreteCategory.comp_apply, ← hprod, map_zsmul]
    exact congrArg _ hloc
  -- The shuffle local cross product of the tube is the cubical one.
  have hB := singularHomologyMap_prodPairIso_shufflePair_eq_localHomologyCross_zero s hV y w
  have hu : (TopPair.ofSubset ({s}ᶜ : Set (TopCat.of S))).singularHomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) y = u :=
    (singularHomologyToLocalHomology_eq_singularHomologyπ _ s y).symm.trans hy
  rw [hu] at hB
  rw [h.localCross_eq_comp_localHomologyMap, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hy]
  simp only [ConcreteCategory.comp_apply]
  rw [hB, hA, map_zsmul]

/-- **Smooth orientations along a tube with fibre `ℂ` follow the convention "core followed by
fibre".** Let `τ : S × ℂ → M` be a framed tube around `f`, with `S` and `M` smooth manifolds
without boundary of dimensions `m + 1` and `m + 3` oriented by `oS` and `oM`, preserving
orientations at `(s, 0)` for the product of `oS` with the complex orientation of `ℂ`. Let
`y ∈ H_{m+1}(S; ℤ)` and `z ∈ H_{m+3}(M; ℤ)` be classes whose images in the local homology at `s`
and at `f s` are the local orientations of `oS` and `oM`, such as the fundamental classes of these
orientations when `S` and `M` are compact. Then the local class of `z` at `f s` is the image under
the tube of the local class of `y` at `s` times the complex local orientation
`TauCeti.complexUnitLocalOrientation`. Holding at every point of `S`, this is the hypothesis on
the core classes of the cap formula `TauCeti.VectorBundleOrientation.`
`singularCap_eulerClass_eq_sum_nsmul_of_singularHomologyToLocalHomology_eq`. -/
theorem singularHomologyToLocalHomology_eq_localCross_complexUnitLocalOrientation
    [ChartedSpace (E × ℂ) (S × ℂ)] {f : S → M} {τ : S × ℂ → M} (h : IsFramedTube f τ)
    (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = m + 1 + 1 + 1)
    (oS : Manifold.Orientation I S (Fin (m + 1))) (oM : Manifold.Orientation J M (Fin (m + 1 + 2)))
    (s : S) (hτ : Manifold.Orientation.IsOrientationPreservingAt (oS.prod
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation (by simp))) oM τ (s, 0))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))
    (hy : singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s (m + 1) y =
      (oS.toHomologicalOrientation hE s).val)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1 + 2)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))
    (hz : singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (f s) (m + 1 + 2) z =
      (oM.toHomologicalOrientation hF (f s)).val) :
    singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f s)
        (m + 1 + 2) (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1 + 2)).map
          (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of M) z) =
      (h.localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) s (m + 1) 2 (m + 1 + 2) rfl).hom
        (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) s (m + 1) y ⊗ₜ
          complexUnitLocalOrientation) := by
  have key := h.localCross_tmul_eq_neg_one_pow_smul_toHomologicalOrientation (k := 1) hE
    Complex.finrank_real_complex hF oS Complex.orientation oM s hτ y hy
  rw [Manifold.Orientation.toHomologicalOrientation_model_zero] at key
  rw [singularHomologyToLocalHomology_singularHomologyFunctor_map, hz,
    complexUnitLocalOrientation_def]
  refine Eq.trans ?_ key.symm
  rw [Even.neg_one_pow ⟨m + 1, by ring⟩, one_smul]

end Smooth

end IsFramedTube

end TauCeti
