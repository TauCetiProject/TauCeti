/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Cap

/-!
# Naturality of the equivariant cap product

Let a group `G` act on pairs `(X, A)` and `(X', A')` with equivariant embeddings and on spaces `Y`
and `Y'`, and let `p₀ : X ⟶ Y` and `p₀' : X' ⟶ Y'` be equivariant. For a relative cocycle `φ'` of
degree `n` of `(X', A')` which is semi-invariant for a character `χ : G →* kˣ`
(`TopPair.IsSemiInvariantCocycle`), capping with `φ'` and pushing forward along `p₀'` is a chain map
of complexes of representations `C(X', A'; k) ⟶ (k_χ ⊗ C(Y'; k))[n]`
(`TopPair.singularChainsRepCap`). This file proves that it is natural in the pair and the space.

An equivariant map of pairs `f : (X, A) ⟶ (X', A')` pushes relative chains forward equivariantly
(`TopPair.singularChainsRepMap`), as an equivariant map `h : Y ⟶ Y'` pushes chains forward
(`TauCeti.singularChainsRepMap`). Forgetting the action, these are the singular chain maps of `f`
(`TopPair.map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom`) and of `h`, also after
twisting by `χ` and shifting by `n`
(`TauCeti.map_extendMap_map_singularChainsRepMap_comp_singularChainsRepTwistExtendForget₂Iso_hom`).
If `p₀' ∘ f = h ∘ p₀`, the pull-back `f^* φ'` is semi-invariant for `χ`, and

`f_*(x) ⌢ φ' = h_*(x ⌢ f^* φ')`

as chain maps of complexes of representations of `G`
(`TopPair.singularChainsRepMap_comp_singularChainsRepCap`). Forgetting the action, this is the
naturality of the pushed-forward cap product (`TopPair.pushforwardCapChainMap_naturality`), and
forgetting the action is faithful.

The intended use is the orientation double cover of a real vector bundle, where the equivariant
cap product with a Thom cocycle descends to the Thom isomorphism with orientation-twisted
coefficients (`TauCeti.VectorBundleOrientationCover.thomPairTwistedChainMap`). A fibrewise linear
isomorphism of bundles induces an equivariant map of the Thom pairs of their pull-backs to the
orientation double covers, over a map of the covers, and this file is the equivariant step of the
naturality of that Thom isomorphism under such maps.

## Main results

* `TopPair.map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom`: forgetting the action,
  the equivariant relative chain map is the relative singular chain map
  `TopPair.singularChainComplexMap`.
* `TopPair.singularChainsRepMap_comp_singularChainsRepCap`: naturality of the equivariant cap
  product.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Sections I.4 and III.1.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti

universe u

namespace TauCeti

section Absolute

variable (k : Type u) [CommRing k] {G : Type u} [Monoid G] {E F : TopCat.{u}} [MulAction G E]
  [MulAction G F] [ContinuousConstSMul G E] [ContinuousConstSMul G F] (f : E ⟶ F)
  (hf : ∀ (g : G) x, f (g • x) = g • f x)

variable (χ : G →* kˣ)

/-- Forgetting the action, the equivariant chain map of `f` twisted by a character `χ` is the
singular chain map of `f`, through the identifications `k ⊗ C_q ≅ C_q` of
`TauCeti.singularChainsRepTwistForget₂Iso`. -/
@[reassoc]
theorem map_map_singularChainsRepMap_comp_singularChainsRepTwistForget₂Iso_hom :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
          (singularChainsRepMap k G f hf)) ≫ (singularChainsRepTwistForget₂Iso k F χ).hom =
      (singularChainsRepTwistForget₂Iso k E χ).hom ≫
        SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k) := by
  ext q : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    singularChainsRepTwistForget₂Iso_hom_f, singularChainsRepTwistForget₂Iso_hom_f]
  refine ModuleCat.hom_ext
    (TensorProduct.ext' fun (a : k) (x : ((singularChains k).obj E).X q) ↦ ?_)
  -- evaluate on `a ⊗ x`: the twisted map is `𝟙 ⊗ f_*`, and the identifications are left unitors.
  -- `change` rather than `rw` or `simp`: the components of `singularChainsRepTwistForget₂Iso` have
  -- as source the forgotten twisted representation, which is `k ⊗ C_q` only after unfolding
  -- `forget₂`, so the composite is not type-correct at the transparency at which `rw` and `simp`
  -- match, and neither `ModuleCat.hom_comp` nor the evaluation lemmas apply to it
  change TensorProduct.lid k _ (a ⊗ₜ[k] ((singularChainsRepMap k G f hf).f q).hom x) = _
  rw [TensorProduct.lid_tmul, singularChainsRepMap_f_hom_apply]
  -- the right side is `f_* (a • x)`, read on the singular chains of `E` written through
  -- `TopCat.toSSet` rather than `singularChains`, so the composite is evaluated by `exact`
  exact (map_smul (((singularChains k).map f).f q).hom a x).symm

variable (n : ℕ)

/-- Forgetting the action, the equivariant chain map of `f` twisted by a character `χ` and placed
`n` degrees higher is the singular chain map of `f` placed `n` degrees higher. -/
@[reassoc]
theorem map_extendMap_map_singularChainsRepMap_comp_singularChainsRepTwistExtendForget₂Iso_hom :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
        (HomologicalComplex.extendMap
          (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
            (singularChainsRepMap k G f hf)) (ComplexShape.embeddingDownNatAdd n)) ≫
        (singularChainsRepTwistExtendForget₂Iso k F χ n).hom =
      (singularChainsRepTwistExtendForget₂Iso k E χ n).hom ≫
        HomologicalComplex.extendMap (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k))
          (ComplexShape.embeddingDownNatAdd n) := by
  ext m : 1
  rcases lt_or_ge m n with hm | hm
  · exact (HomologicalComplex.isZero_extend_embeddingDownNatAdd_X _ hm).eq_of_tgt _ _
  · obtain ⟨q, rfl⟩ : ∃ q, m = q + n := ⟨m - n, by omega⟩
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      singularChainsRepTwistExtendForget₂Iso_hom_f, singularChainsRepTwistExtendForget₂Iso_hom_f,
      Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f n q),
      HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f n q)]
    have h := HomologicalComplex.congr_hom
      (map_map_singularChainsRepMap_comp_singularChainsRepTwistForget₂Iso_hom k f hf χ) q
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f] at h
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc,
      reassoc_of% h]

end Absolute

end TauCeti

namespace TopPair

variable {k : Type u} [CommRing k] {G : Type u} [Group G]
  {P P' : TopPair.{u}} [MulAction G P.fst] [MulAction G P.snd] [ContinuousConstSMul G P.fst]
  [ContinuousConstSMul G P.snd] (hP : ∀ (g : G) x, P.map (g • x) = g • P.map x)
  [MulAction G P'.fst] [MulAction G P'.snd] [ContinuousConstSMul G P'.fst]
  [ContinuousConstSMul G P'.snd] (hP' : ∀ (g : G) x, P'.map (g • x) = g • P'.map x)
  (f : P ⟶ P') (hf : ∀ (g : G) x, Hom.fst f (g • x) = g • Hom.fst f x)

/-- **Forgetting the action, `TopPair.singularChainsRepMap` is the relative singular chain map**
`TopPair.singularChainComplexMap` of the map of pairs. -/
@[reassoc]
theorem map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
        (singularChainsRepMap k G hP hP' f hf) ≫ (P'.singularChainsRepForget₂Iso k G hP').hom =
      (P.singularChainsRepForget₂Iso k G hP).hom ≫
        singularChainComplexMap f (ModuleCat.of k k) := by
  rw [← cancel_epi (((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
      (P.singularChainsRepπ k G hP)), ← Functor.map_comp_assoc,
    singularChainsRepπ_comp_singularChainsRepMap, Functor.map_comp, Category.assoc,
    map_singularChainsRepπ_singularChainsRepForget₂Iso_hom,
    map_singularChainsRepπ_singularChainsRepForget₂Iso_hom_assoc]
  -- the absolute square, then the naturality of the quotient onto the relative chains. The
  -- forgetful isomorphism lands in `(singularChains k).obj P'.fst`, which is the source
  -- `(toSSetPair.obj P').right.chainComplex` of the quotient only after unfolding `toSSetPair`,
  -- so the composite is not type-correct at the transparency at which `rw` matches, and the two
  -- squares are composed as terms
  exact ((TauCeti.map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom_assoc k (Hom.fst f)
    hf _).trans (_ ≫= singularChainComplexπ_pair_naturality f _)).trans
      (Category.assoc _ _ _).symm

variable {Y Y' : TopCat.{u}} [MulAction G Y] [ContinuousConstSMul G Y] [MulAction G Y']
  [ContinuousConstSMul G Y'] {p₀ : P.fst ⟶ Y} (hp₀ : ∀ (g : G) x, p₀ (g • x) = g • p₀ x)
  {p₀' : P'.fst ⟶ Y'} (hp₀' : ∀ (g : G) x, p₀' (g • x) = g • p₀' x) (h : Y ⟶ Y')
  (hh : ∀ (g : G) y, h (g • y) = g • h y) (hfh : Hom.fst f ≫ p₀' = p₀ ≫ h) (χ : G →* kˣ) {n : ℕ}
  {φ' : (P'.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles n}
  (hφ' : IsSemiInvariantCocycle χ φ')

include hfh in
/-- **Naturality of the equivariant cap product.** Let `f : (X, A) ⟶ (X', A')` be a map of pairs
of `G`-spaces with equivariant ambient map, covering an equivariant map `h : Y ⟶ Y'` in the sense
that `p₀' ∘ f = h ∘ p₀`, and let `φ'` be a relative cocycle of `(X', A')` which is semi-invariant
for a character `χ`. Then its pull-back `f^* φ'` is semi-invariant for `χ`, and pushing relative
chains forward along `f` and capping with `φ'` is capping with `f^* φ'` and pushing forward along
`h`, as chain maps of complexes of representations of `G` into the chains of `Y'` twisted by `χ`
and placed `n` degrees higher. -/
theorem singularChainsRepMap_comp_singularChainsRepCap :
    singularChainsRepMap k G hP hP' f hf ≫ P'.singularChainsRepCap hp₀' χ hφ' hP' =
      P.singularChainsRepCap hp₀ χ
          (MonoidHom.comp_id χ ▸ hφ'.cyclesMap_singularCochainComplexMap f (MonoidHom.id G) hf)
          hP ≫
        HomologicalComplex.extendMap
          (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
            (TauCeti.singularChainsRepMap k G h hh)) (ComplexShape.embeddingDownNatAdd n) := by
  refine ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map_injective ?_
  rw [← cancel_mono (TauCeti.singularChainsRepTwistExtendForget₂Iso k Y' χ n).hom,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom,
    TauCeti.map_extendMap_map_singularChainsRepMap_comp_singularChainsRepTwistExtendForget₂Iso_hom,
    map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom_assoc]
  slice_rhs 1 2 => rw [map_singularChainsRepCap_comp_singularChainsRepTwistExtendForget₂Iso_hom]
  have hnat := pushforwardCapChainMap_naturality P' p₀' (ModuleCat.of k k) n f p₀ h hfh
    ((P'.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles n φ')
    (ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) φ')
  have hi : (singularChainComplexMap f (ModuleCat.of k k)).f n ≫
      (P'.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles n φ' =
        (P.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles n
          (HomologicalComplex.cyclesMap (singularCochainComplexMap f) n φ') :=
    congr(ModuleCat.Hom.hom
      $(HomologicalComplex.cyclesMap_i (singularCochainComplexMap f) n) φ').symm
  simp only [hi] at hnat
  rw [Category.assoc, hnat]

end TopPair
