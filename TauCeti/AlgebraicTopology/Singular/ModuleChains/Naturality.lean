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
and `h` (`TopPair.map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom`,
`TauCeti.map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom`), also after twisting by `χ`
and shifting by `n`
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

## Main definitions

* `TauCeti.singularChainsRepMap`: the equivariant chain map of an equivariant map of `G`-spaces.
* `TopPair.singularChainsRepMap`: the equivariant relative chain map of a map of pairs of
  `G`-spaces with equivariant ambient map.

## Main results

* `TopPair.singularChainsRepπ_comp_singularChainsRepMap`: on the chains of the ambient space, the
  relative chain map pushes chains forward along the ambient map.
* `TopPair.map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom`: forgetting the action, it
  is the relative singular chain map `TopPair.singularChainComplexMap`.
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

variable (G) in
/-- **Pushing singular chains forward along an equivariant map**, as a chain map between the
complexes of representations of `G` of the singular chains of the two spaces. It is
`TauCeti.singularChainsRepResMap` for the identity of `G`, read with the equivariant chains of `F`
themselves as target rather than their restriction along the identity. -/
def singularChainsRepMap : singularChainsRep k E G ⟶ singularChainsRep k F G :=
  singularChainsRepResMap k (φ := MonoidHom.id G) f hf

/-- The equivariant chain map of `f` pushes chains forward along `f`. -/
@[simp]
theorem singularChainsRepMap_f_hom_apply (n : ℕ) (c : ((singularChains k).obj E).X n) :
    ((singularChainsRepMap k G f hf).f n).hom c = ((singularChains k).map f).f n c :=
  singularChainsRepResMap_f_hom_apply k f hf n c

/-- The equivariant chain map of the identity is the identity. -/
@[simp]
theorem singularChainsRepMap_id :
    singularChainsRepMap k G (𝟙 E) (fun _ _ ↦ rfl) = 𝟙 (singularChainsRep k E G) := by
  ext n c
  -- after `simp`, the two sides differ only in writing the singular chains of `E` through
  -- `singularChains` and through `TauCeti.singularChainsRep`
  exact (singularChainsRepMap_f_hom_apply k (𝟙 E) (fun _ _ ↦ rfl) n c).trans (by simp; rfl)

/-- The equivariant chain map of a composite is the composite of the equivariant chain maps. -/
theorem singularChainsRepMap_comp {D : TopCat.{u}} [MulAction G D] [ContinuousConstSMul G D]
    (f' : F ⟶ D) (hf' : ∀ (g : G) x, f' (g • x) = g • f' x) :
    singularChainsRepMap k G (f ≫ f') (fun g x ↦ by simp [hf, hf']) =
      singularChainsRepMap k G f hf ≫ singularChainsRepMap k G f' hf' := by
  ext n c
  refine (singularChainsRepMap_f_hom_apply k (f ≫ f') _ n c).trans ?_
  -- `erw`: the carriers of the equivariant chains are the singular chain modules only after
  -- unfolding `TauCeti.singularChainsRep`, and the closing `rfl` is the same identification
  erw [HomologicalComplex.comp_f, Rep.comp_apply, singularChainsRepMap_f_hom_apply,
    singularChainsRepMap_f_hom_apply, Functor.map_comp, HomologicalComplex.comp_f]
  rfl

/-- Forgetting the action, the equivariant chain map of `f` is the singular chain map of `f`. -/
@[reassoc]
theorem map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
        (singularChainsRepMap k G f hf) ≫ (singularChainsRepForget₂Iso k F G).hom =
      (singularChainsRepForget₂Iso k E G).hom ≫ (singularChains k).map f := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- the components of the forgetful isomorphisms are identities
  simp only [HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f,
    Functor.mapHomologicalComplex_map_f]
  exact singularChainsRepMap_f_hom_apply k f hf n c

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
  -- evaluate on `a ⊗ x`: the twisted map is `𝟙 ⊗ f_*`, and the identifications are the left unitors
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

variable (k G) in
include hP hP' hf in
/-- The pushed-forward chains of the subspace vanish in the relative chains of the target. -/
private theorem singularChainsRepι_comp_singularChainsRepMap_comp_singularChainsRepπ :
    P.singularChainsRepι k G hP ≫
        TauCeti.singularChainsRepMap k G (Hom.fst f) hf ≫
          P'.singularChainsRepπ k G hP' = 0 := by
  ext n c
  -- the subspace chains of `P` are carried into the subspace chains of `P'`
  have hw := congrArg (fun φ ↦ ((singularChains k).map φ).f n) (Hom.w f)
  simp only [Functor.map_comp, HomologicalComplex.comp_f] at hw
  have h₁ : (TauCeti.singularChainsRepMap k G (Hom.fst f) hf).f n
      ((P.singularChainsRepι k G hP).f n c) =
      (P'.singularChainsRepι k G hP').f n (((singularChains k).map (Hom.snd f)).f n c) := by
    refine (TauCeti.singularChainsRepMap_f_hom_apply k (Hom.fst f) hf n _).trans ?_
    -- `erw`: the inclusions are applied through `ConcreteCategory.hom` rather than `Rep.Hom.hom`
    erw [singularChainsRepι_f_hom_apply, singularChainsRepι_f_hom_apply]
    exact (ConcreteCategory.congr_hom hw c).symm
  have h₀ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (P'.singularChainsRepι_comp_singularChainsRepπ k G hP') n)
    (((singularChains k).map (Hom.snd f)).f n c)
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at h₀
  -- `erw`: the middle map lands in the equivariant chains of `P'.fst`, the source of the quotient,
  -- only after unfolding, so the composite is split by `erw`; both sides then evaluate the zero map
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  exact (congrArg ((P'.singularChainsRepπ k G hP').f n) h₁).trans (h₀.trans rfl)

variable (k G) in
/-- **The equivariant relative chain map of an equivariant map of pairs.** A map of pairs
`f : (X, A) ⟶ (X', A')` whose ambient map is `G`-equivariant pushes relative singular chains
forward, as a chain map of complexes of representations of `G` from the relative chains of
`(X, A)` to those of `(X', A')`. -/
def singularChainsRepMap : P.singularChainsRep k G hP ⟶ P'.singularChainsRep k G hP' :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkSingularChainsRep k G hP)
    (TauCeti.singularChainsRepMap k G (Hom.fst f) hf ≫
      P'.singularChainsRepπ k G hP')
    (singularChainsRepι_comp_singularChainsRepMap_comp_singularChainsRepπ k G hP hP' f hf)).val

/-- On the equivariant chains of the ambient space, `TopPair.singularChainsRepMap` pushes chains
forward along the ambient map. -/
@[reassoc (attr := simp)]
theorem singularChainsRepπ_comp_singularChainsRepMap :
    P.singularChainsRepπ k G hP ≫ singularChainsRepMap k G hP hP' f hf =
      TauCeti.singularChainsRepMap k G (Hom.fst f) hf ≫
        P'.singularChainsRepπ k G hP' :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkSingularChainsRep k G hP)
    (TauCeti.singularChainsRepMap k G (Hom.fst f) hf ≫
      P'.singularChainsRepπ k G hP')
    (singularChainsRepι_comp_singularChainsRepMap_comp_singularChainsRepπ k G hP hP' f hf)).property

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
  -- the quotient onto the relative chains is natural; its source `(toSSetPair.obj P).right` is the
  -- singular simplicial set of the ambient space only after unfolding, which `rw` does not see
  -- through, so `erw` rewrites with it
  erw [← Category.assoc, TauCeti.map_singularChainsRepMap_comp_singularChainsRepForget₂Iso_hom,
    Category.assoc, singularChainComplexπ_pair_naturality]
  exact (Category.assoc _ _ _).symm

variable (k G) in
/-- The equivariant relative chain map of the identity is the identity. -/
@[simp]
theorem singularChainsRepMap_id :
    singularChainsRepMap k G hP hP (𝟙 P) (fun _ _ ↦ by simp) = 𝟙 (P.singularChainsRep k G hP) := by
  rw [← cancel_epi (P.singularChainsRepπ k G hP), singularChainsRepπ_comp_singularChainsRepMap,
    Category.comp_id]
  -- `erw`: the ambient map of `𝟙 P` is `𝟙 P.fst` only after unfolding `Hom.fst`
  erw [TauCeti.singularChainsRepMap_id, Category.id_comp]

/-- The equivariant relative chain map of a composite of maps of pairs is the composite of the
equivariant relative chain maps. -/
theorem singularChainsRepMap_comp {P'' : TopPair.{u}} [MulAction G P''.fst] [MulAction G P''.snd]
    [ContinuousConstSMul G P''.fst] [ContinuousConstSMul G P''.snd]
    (hP'' : ∀ (g : G) x, P''.map (g • x) = g • P''.map x) (f' : P' ⟶ P'')
    (hf' : ∀ (g : G) x, Hom.fst f' (g • x) = g • Hom.fst f' x) :
    singularChainsRepMap k G hP hP'' (f ≫ f') (fun g x ↦ by simp [hf, hf']) =
      singularChainsRepMap k G hP hP' f hf ≫ singularChainsRepMap k G hP' hP'' f' hf' := by
  rw [← cancel_epi (P.singularChainsRepπ k G hP), singularChainsRepπ_comp_singularChainsRepMap,
    singularChainsRepπ_comp_singularChainsRepMap_assoc,
    singularChainsRepπ_comp_singularChainsRepMap]
  -- `erw`: the ambient map of `f ≫ f'` is `Hom.fst f ≫ Hom.fst f'` only after unfolding `Hom.fst`
  erw [TauCeti.singularChainsRepMap_comp k (Hom.fst f) hf (Hom.fst f') hf', Category.assoc]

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
  rw [Category.assoc]
  -- `erw`: the source of `TopPair.pushforwardCapChainMap` is the relative singular chain complex
  -- with coefficients `ModuleCat.of k k`, which the forgetful identification reaches only up to
  -- unfolding
  erw [hnat]

end TopPair
