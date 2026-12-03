/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine

/-!
# Cross products of the canonical classes with dual orientation coefficients

Let `E` and `F` be finite-dimensional real normed spaces and `k` a commutative ring. The local
homology `H_m(E, E ∖ 0; (k ⊗ o_E)^∨)`, `m = dim E`, with coefficients in the dual of the scalar
extension of the orientation line `o_E = H_m(E, E ∖ 0; ℤ)`, has a canonical generator, the class
`[E] = z ⊗ z^∨` of a local orientation paired with its dual (`TauCeti.dualOrientationClass`), and
the identification `ε_E` of this local homology with `k` sends `[E]` to `1`
(`TauCeti.dualOrientationEquivSelf`). For the obstruction spaces `E_B` of an implicit atlas these
are the generator `[E_B]` of the cohomology of the obstruction complex and the evaluation through
which the virtual class is read off. Comparing two finite sets of charts `B ⊆ B'` multiplies by the
class of `E_(B' ∖ B)`, and the classes and evaluations are compatible with this product. This file
proves that compatibility for the cross product of local homology groups of vector spaces at the
origin: `[E] × [F] = [E × F]`, and `ε_(E × F)(x × y) = ε_E(x) ε_F(y)`.

* **The cross product at the origin** (`TauCeti.complZeroPairCross`). The cross product of the
  relative chain complexes of `(E, E ∖ 0)` and `(F, F ∖ 0)`, followed by the shuffle map of the
  product of the pairs (`TopCat.shufflePair`), whose subspace `(E ∖ 0) × F ∪ E × (F ∖ 0)` is the
  complement of the origin of `E × F`, is a map
  `H_m(E, E ∖ 0; R) ⊗ H_n(F, F ∖ 0; S) ⟶ H_(m+n)(E × F, E × F ∖ 0; R ⊗ S)`. It is natural in the
  coefficients (`TauCeti.complZeroPairCross_coefficient_naturality`), and in the top degrees with
  coefficients in `k` it is a bijection (`TauCeti.bijective_complZeroPairCross`), by the relative
  Eilenberg–Zilber theorem and the Künneth theorem for the free local homology of `E`.
* **Orientation lines and local homology** (`TauCeti.orientationModuleBaseChangeEquiv`). The scalar
  extension `k ⊗ o_G` of the orientation line of `G` is identified with `H_d(G, G ∖ 0; k)`,
  `d = dim G`, through the trivializations and local homology isomorphisms selected by any
  orientation of `G` (`TauCeti.orientationModuleBaseChangeEquiv_eq`).
* **The identification of orientation lines induced by the cross product**
  (`TauCeti.orientationModuleCrossEquiv`). Through these identifications the bijective cross product
  gives `(k ⊗ o_E) ⊗ (k ⊗ o_F) ≃ k ⊗ o_(E × F)`, and its dual inverse is the coefficient map
  `(k ⊗ o_E)^∨ ⊗ (k ⊗ o_F)^∨ ⟶ (k ⊗ o_(E × F))^∨` (`TauCeti.dualOrientationModuleCross`). The
  identification is defined through the cross product; its comparison with the ordered product of
  orientations (`TauCeti.LocalOrientation.tensorIso`, for integral orientation lines) is not made
  here.
* **A characterization of the canonical class**
  (`TauCeti.singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass`). For a class
  `Z` of `H_d(G, G ∖ 0; k)` and a functional `v` on `k ⊗ o_G` with value `1` at the element
  corresponding to `Z`, the coefficient map `1 ↦ v` sends `Z` to `[G]`. Its proof uses that the
  local homology isomorphisms selected by orientations are natural in the coefficients
  (`Orientation.localHomologyIso_hom_coefficient_naturality`).
* **The product of the canonical classes**
  (`TauCeti.singularHomologyCoefficientMap_complZeroPairCross_dualOrientationClass`). The cross
  product `[E] × [F]`, with coefficients carried by `TauCeti.dualOrientationModuleCross`, is
  `[E × F]`. Writing `[E]` and `[F]` as images of classes `z_E`, `z_F` with coefficients in `k`, the
  cross product of the classes is the image of `z_E × z_F`, and the value of the carried functional
  at the element corresponding to `z_E × z_F` is `1 * 1`; no sign enters. Consequently
  `ε_(E × F)(x × y) = ε_E(x) ε_F(y)` for all classes `x` and `y`
  (`TauCeti.dualOrientationEquivSelf_singularHomologyCoefficientMap_complZeroPairCross`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.1 (orientation lines)
  and Section 4.2 (the obstruction complex, its generator and the comparison of finite subatlases).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B (the relative Künneth formula).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Module
open scoped TensorProduct

universe w

namespace TauCeti

variable {k : Type w} [CommRing k] (E F : Type w) [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- The identification of the product of the pairs `(E, E ∖ 0)` and `(F, F ∖ 0)`, whose subspace
`(E ∖ 0) × F ∪ E × (F ∖ 0)` is the complement of the origin, with the pair `(E × F, E × F ∖ 0)`. -/
private abbrev complZeroProdPairMap :
    TopPair.ofSubset (fst (TopCat.of E) (TopCat.of F) ⁻¹' ({0}ᶜ : Set (TopCat.of E)) ∪
        snd (TopCat.of E) (TopCat.of F) ⁻¹' ({0}ᶜ : Set (TopCat.of F))) ⟶
      TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F))) :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of E ⊗ TopCat.of F))
    (TopCat.preimage_fst_compl_union_preimage_snd_compl (X := TopCat.of E) (Y := TopCat.of F) 0
      0).le

/-- **The cross product of local homology groups at the origin**,
`H_m(E, E ∖ 0; R) ⊗ H_n(F, F ∖ 0; S) ⟶ H_N(E × F, E × F ∖ 0; R ⊗ S)` for `m + n = N`: the cross
product of the relative chain complexes followed by the shuffle map of the product of the pairs,
whose subspace `(E ∖ 0) × F ∪ E × (F ∖ 0)` is the complement of the origin of `E × F`. -/
def complZeroPairCross (R S : ModuleCat.{w} k) (m n N : ℕ) (h : m + n = N) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomology R m ⊗
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology S n ⟶
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomology (R ⊗ S) N :=
  HomologicalComplex.homologyCross
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularChainComplex R)
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularChainComplex S) m n N h ≫
    HomologicalComplex.homologyMap
      (TopCat.shufflePair (TopCat.of E) (TopCat.of F) {0}ᶜ {0}ᶜ R S) N ≫
    TopPair.singularHomologyMap (complZeroProdPairMap E F) (R ⊗ S) N

/-- The cross product at the origin is the cross product of the relative chain complexes followed
by the shuffle map of the product of the pairs, whose subspace is the complement of the origin. -/
theorem complZeroPairCross_eq (R S : ModuleCat.{w} k) (m n N : ℕ) (h : m + n = N) :
    complZeroPairCross E F R S m n N h =
      HomologicalComplex.homologyCross
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularChainComplex R)
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularChainComplex S) m n N h ≫
        HomologicalComplex.homologyMap
          (TopCat.shufflePair (TopCat.of E) (TopCat.of F) {0}ᶜ {0}ᶜ R S) N ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of E ⊗ TopCat.of F))
          (TopCat.preimage_fst_compl_union_preimage_snd_compl (X := TopCat.of E)
            (Y := TopCat.of F) 0 0).le) (R ⊗ S) N :=
  (rfl)

/-- **The cross product at the origin is natural in the coefficients.** -/
@[reassoc]
theorem complZeroPairCross_coefficient_naturality {R R' S S' : ModuleCat.{w} k} (f : R ⟶ R')
    (g : S ⟶ S') (m n N : ℕ) (h : m + n = N) :
    ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomologyCoefficientMap f m ⊗ₘ
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomologyCoefficientMap g n) ≫
        complZeroPairCross E F R' S' m n N h =
      complZeroPairCross E F R S m n N h ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
          (f ⊗ₘ g) N := by
  have hcross := HomologicalComplex.homologyCross_naturality
    (((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).map f).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)))))
    (((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).map g).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))))) m n N h
  have hshuffle := congrArg (HomologicalComplex.homologyMap · N)
    (TopCat.shufflePair_coefficient_naturality (TopCat.of E) (TopCat.of F) {0}ᶜ {0}ᶜ R S f g)
  simp only [HomologicalComplex.homologyMap_comp] at hshuffle
  simp only [complZeroPairCross, TopPair.singularHomologyCoefficientMap_def]
  rw [reassoc_of% hcross]
  -- `hshuffle` is stated with the monoidal product `⊗ₘ` of chain maps, which is by definition the
  -- `HomologicalComplex.tensorHom` of `homologyCross_naturality`.
  erw [reassoc_of% hshuffle]
  simp only [← TopPair.singularHomologyCoefficientMap_def, Category.assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap]

/-- The identification of the product of the pairs with `(E × F, E × F ∖ 0)` induces isomorphisms on
relative singular homology: it is the identity of `E × F`, and the two subspaces are equal. -/
private theorem isIso_singularHomologyMap_complZeroProdPairMap {C : Type*} [Category* C]
    [HasCoproducts.{w} C] [Abelian C] (R : C) (N : ℕ) :
    IsIso (TopPair.singularHomologyMap (complZeroProdPairMap E F) R N) := by
  have key : ∀ (U V : Set (TopCat.of E ⊗ TopCat.of F : TopCat)) (_ : U = V)
      (hm : Set.MapsTo (𝟙 (TopCat.of E ⊗ TopCat.of F)) U V),
      IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hm) R N) := by
    rintro U V rfl hm
    rw [TopPair.ofSubsetMap_id, TopPair.singularHomologyMap_id]
    infer_instance
  exact key _ _ (TopCat.preimage_fst_compl_union_preimage_snd_compl (X := TopCat.of E)
    (Y := TopCat.of F) 0 0) _

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

/-- **The cross product of the top local homology groups at the origin is bijective**, with
coefficients in `k`: `H_m(E, E ∖ 0; k) ⊗ H_n(F, F ∖ 0; k) ⟶ H_(m+n)(E × F, E × F ∖ 0; k ⊗ k)`,
`m = dim E` and `n = dim F`. Both groups are copies of `k`, and by the relative Eilenberg–Zilber and
Künneth theorems the cross product with a generator of `H_m(E, E ∖ 0; k)` is a bijection
(`TauCeti.bijective_homologyCross_tmul_singularChainComplex_complSingleton`). -/
theorem bijective_complZeroPairCross (N : ℕ) (h : finrank ℝ E + finrank ℝ F = N) :
    Function.Bijective (complZeroPairCross E F (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
      (finrank ℝ E) (finrank ℝ F) N h).hom := by
  obtain ⟨o, ho⟩ := exists_span_singularHomology_complSingleton_eq_top (k := k)
    (OpenPartialHomeomorph.refl E) (Set.mem_univ (0 : E)) rfl
  -- The cross product with `o` is a bijection from `H_n(F, F ∖ 0; k)`.
  have := TopCat.quasiIso_shufflePair_of_isOpen (TopCat.of E) (TopCat.of F)
    (A := {(0 : E)}ᶜ) (B := {(0 : F)}ᶜ) (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))
    isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
  have hshuffle := (quasiIsoAt_iff_isIso_homologyMap
    (TopCat.shufflePair (TopCat.of E) (TopCat.of F) {(0 : E)}ᶜ {(0 : F)}ᶜ
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))) N).1 inferInstance
  have hcomp : Function.Bijective ((complZeroPairCross E F (𝟙_ (ModuleCat.{w} k))
      (𝟙_ (ModuleCat.{w} k)) (finrank ℝ E) (finrank ℝ F) N h).hom ∘ TensorProduct.mk k _ _ o) :=
    ((ConcreteCategory.isIso_iff_bijective _).1
      (isIso_singularHomologyMap_complZeroProdPairMap E F _ N)).comp
      (((ConcreteCategory.isIso_iff_bijective _).1 hshuffle).comp
        (bijective_homologyCross_tmul_singularChainComplex_complSingleton
          (OpenPartialHomeomorph.refl E) (Set.mem_univ (0 : E)) _ rfl ho _ N h))
  -- Tensoring with the generator `o` of a copy of `k` is bijective.
  let e := LinearEquiv.ofBijective _ (bijective_toSpanSingleton_singularHomology_complSingleton
    (k := k) (OpenPartialHomeomorph.refl E) (Set.mem_univ (0 : E)) rfl ho)
  have hmk : ⇑(TensorProduct.mk k _ _ o) =
      ⇑((TensorProduct.lid k _).symm.trans (TensorProduct.congr e (LinearEquiv.refl k
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology (C := ModuleCat.{w} k)
          (𝟙_ _) (finrank ℝ F))))) := by
    funext y
    simp [e]
  rw [hmk] at hcomp
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hcomp

section BaseChange

variable (k) (G : Type w) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The scalar extension of the orientation line is the local homology with coefficients `k`**:
`k ⊗ o_G ≃ H_d(G, G ∖ 0; k)`, `d = dim G`. It is the trivialization of `k ⊗ o_G` selected by an
orientation `ω` of `G` followed by the inverse of the local homology isomorphism selected by `ω`; it
does not depend on `ω` (`TauCeti.orientationModuleBaseChangeEquiv_eq`), since reversing `ω` negates
both. -/
def orientationModuleBaseChangeEquiv :
    k ⊗[ℤ] orientationModule G ≃ₗ[k]
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).singularHomology (𝟙_ (ModuleCat.{w} k))
        (finrank ℝ G) : ModuleCat.{w} k) :=
  (Orientation.baseChangeOrientationModuleEquiv k (Module.finBasis ℝ G).orientation).trans
    (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) (Module.finBasis ℝ G).orientation
      rfl).toLinearEquiv.symm

/-- The identification `k ⊗ o_G ≃ H_d(G, G ∖ 0; k)` through any orientation `ω` of `G`. -/
theorem orientationModuleBaseChangeEquiv_eq (ω : Orientation ℝ G (Fin (finrank ℝ G))) :
    orientationModuleBaseChangeEquiv k G =
      (Orientation.baseChangeOrientationModuleEquiv k ω).trans
        (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).toLinearEquiv.symm := by
  have hcard : Nat.card (Fin (finrank ℝ G)) = finrank ℝ G := Nat.card_fin _
  rcases ω.eq_or_eq_neg (Module.finBasis ℝ G).orientation hcard with rfl | rfl
  · rfl
  · refine LinearEquiv.ext fun x ↦ ?_
    have hneg := LinearMap.congr_fun
      (Orientation.baseChangeOrientationModuleEquiv_neg k (Module.finBasis ℝ G).orientation) x
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at hneg
    simp only [orientationModuleBaseChangeEquiv, LinearEquiv.trans_apply, hneg]
    simp [Iso.toLinearEquiv, Orientation.localHomologyIso_neg_inv]

/-- Through an orientation `ω`, the identification `k ⊗ o_G ≃ H_d(G, G ∖ 0; k)` sends the preimage
of `a` under the trivialization selected by `ω` to the class corresponding to `a` under the local
homology isomorphism selected by `ω`. -/
theorem orientationModuleBaseChangeEquiv_baseChangeOrientationModuleEquiv_symm_apply
    (ω : Orientation ℝ G (Fin (finrank ℝ G))) (a : k) :
    orientationModuleBaseChangeEquiv k G
        ((Orientation.baseChangeOrientationModuleEquiv k ω).symm a) =
      (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).inv a := by
  rw [orientationModuleBaseChangeEquiv_eq k G ω, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  -- The inverse of the linear equivalence of an isomorphism is its inverse morphism.
  rfl

end BaseChange

section Class

variable (k) {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **A characterization of the canonical class.** Let `Z` be a class of `H_d(G, G ∖ 0; k)`,
`d = dim G`, and `v` a functional on `k ⊗ o_G` taking the value `1` at the element corresponding to
`Z` (`TauCeti.orientationModuleBaseChangeEquiv`). Then the image of `Z` under the coefficient map
`k ⟶ (k ⊗ o_G)^∨`, `1 ↦ v`, is the canonical class `[G]`. -/
theorem singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass
    (Z : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).singularHomology (C := ModuleCat.{w} k)
      (𝟙_ _) (finrank ℝ G))
    (v : Dual k (k ⊗[ℤ] orientationModule G))
    (hv : v ((orientationModuleBaseChangeEquiv k G).symm Z) = 1) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).singularHomologyCoefficientMap
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v) :
          𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k G) (finrank ℝ G) Z =
      dualOrientationClass k G := by
  set ω := (Module.finBasis ℝ G).orientation
  set triv := Orientation.baseChangeOrientationModuleEquiv k ω
  set a : k := (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).hom Z
  have hZ : Z = (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ω rfl).inv a :=
    (Iso.hom_inv_id_apply _ Z).symm
  have hτ : (orientationModuleBaseChangeEquiv k G).symm Z = triv.symm a := by
    rw [LinearEquiv.symm_apply_eq,
      orientationModuleBaseChangeEquiv_baseChangeOrientationModuleEquiv_symm_apply k G ω, ← hZ]
  rw [hτ] at hv
  -- The functional `a • v` is the trivialization selected by `ω`.
  have hav : a • v = triv.toLinearMap := by
    have h1 (t : k) : triv.symm t = t • triv.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h1, map_smul, smul_eq_mul] at hv
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨t, rfl⟩ := triv.symm.surjective x
    simp only [LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [h1, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, hv, mul_one]
  set c : 𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k G :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v)
  have key : ConcreteCategory.hom
      (Orientation.localHomologyIso (dualOrientationModule k G) ω rfl).hom
      (ConcreteCategory.hom
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).singularHomologyCoefficientMap c
          (finrank ℝ G)) Z) = triv.toLinearMap := by
    rw [← ConcreteCategory.comp_apply, Orientation.localHomologyIso_hom_coefficient_naturality,
      ConcreteCategory.comp_apply]
    -- The source of the coefficient map is `𝟙_ (ModuleCat k)`, which is `ModuleCat.of k k` by
    -- definition, so `hav` closes the goal up to unfolding.
    exact hav
  rw [dualOrientationClass_eq k G ω, ← key, Iso.hom_inv_id_apply]

end Class

section Product

variable (k) [FiniteDimensional ℝ F]

/-- **The identification of orientation lines induced by the cross product**,
`(k ⊗ o_E) ⊗ (k ⊗ o_F) ≃ k ⊗ o_(E × F)`: through the identifications of `k ⊗ o_G` with the top
local homology `H_(dim G)(G, G ∖ 0; k)` (`TauCeti.orientationModuleBaseChangeEquiv`), it is the
cross product of local homology at the origin (`TauCeti.complZeroPairCross`), a bijection
(`TauCeti.bijective_complZeroPairCross`), followed by the multiplication `k ⊗ k ≅ k` of the
coefficients (`TauCeti.orientationModuleBaseChangeEquiv_orientationModuleCrossEquiv_tmul`). -/
def orientationModuleCrossEquiv :
    (k ⊗[ℤ] orientationModule E) ⊗[k] (k ⊗[ℤ] orientationModule F) ≃ₗ[k]
      k ⊗[ℤ] orientationModule (E × F) :=
  -- The coefficient isomorphism of the multiplication `k ⊗ k ≅ k`.
  let μ := (HomologicalComplex.homologyFunctor _ _ _).mapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).mapIso (λ_ (𝟙_ (ModuleCat.{w} k)))).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F))))))
  (TensorProduct.congr (orientationModuleBaseChangeEquiv k E)
      (orientationModuleBaseChangeEquiv k F)).trans <|
    (LinearEquiv.ofBijective _ (bijective_complZeroPairCross (k := k) E F _
      Module.finrank_prod.symm)).trans <|
      μ.toLinearEquiv.trans (orientationModuleBaseChangeEquiv k (E × F)).symm

/-- Read through the identifications with local homology, the identification of orientation lines
induced by the cross product is the cross product followed by the multiplication of coefficients. -/
theorem orientationModuleBaseChangeEquiv_orientationModuleCrossEquiv_tmul
    (x : k ⊗[ℤ] orientationModule E) (y : k ⊗[ℤ] orientationModule F) :
    orientationModuleBaseChangeEquiv k (E × F) (orientationModuleCrossEquiv k E F (x ⊗ₜ[k] y)) =
      ConcreteCategory.hom
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom (finrank ℝ (E × F)))
        (ConcreteCategory.hom (complZeroPairCross E F (𝟙_ (ModuleCat.{w} k))
          (𝟙_ (ModuleCat.{w} k)) (finrank ℝ E) (finrank ℝ F) (finrank ℝ (E × F))
          Module.finrank_prod.symm)
          (orientationModuleBaseChangeEquiv k E x ⊗ₜ orientationModuleBaseChangeEquiv k F y)) := by
  simp only [orientationModuleCrossEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.apply_symm_apply, TopPair.singularHomologyCoefficientMap_def]
  rfl

/-- **The identification of dual orientation lines induced by the cross product**,
`(k ⊗ o_E)^∨ ⊗ (k ⊗ o_F)^∨ ⟶ (k ⊗ o_(E × F))^∨`, the dual of the inverse of
`TauCeti.orientationModuleCrossEquiv`: it sends `f ⊗ g` to the functional with value `f x * g y` at
the element corresponding to `x ⊗ y`
(`TauCeti.dualOrientationModuleCross_apply_orientationModuleCrossEquiv`). It is the coefficient map
through which the cross product of classes with coefficients in the dual orientation lines of `E`
and `F` becomes a class with coefficients in the dual orientation line of `E × F`. -/
def dualOrientationModuleCross :
    dualOrientationModule k E ⊗ dualOrientationModule k F ⟶ dualOrientationModule k (E × F) :=
  ModuleCat.ofHom ((orientationModuleCrossEquiv k E F).symm.dualMap ∘ₗ
    TensorProduct.dualDistrib k _ _)

/-- The identification of dual orientation lines induced by the cross product sends `f ⊗ g` to the
functional with value `f x * g y` at the element corresponding to `x ⊗ y`. -/
@[simp]
theorem dualOrientationModuleCross_apply_orientationModuleCrossEquiv
    (f : Dual k (k ⊗[ℤ] orientationModule E)) (g : Dual k (k ⊗[ℤ] orientationModule F))
    (x : k ⊗[ℤ] orientationModule E) (y : k ⊗[ℤ] orientationModule F) :
    (dualOrientationModuleCross k E F).hom (f ⊗ₜ g)
        (orientationModuleCrossEquiv k E F (x ⊗ₜ[k] y)) = f x * g y := by
  simp only [dualOrientationModuleCross, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  exact TensorProduct.dualDistrib_apply f g x y

/-- **The cross product of the canonical classes is the canonical class of the product.** The
cross product `[E] × [F]` of the canonical classes of local homology with coefficients in the dual
orientation lines (`TauCeti.dualOrientationClass`), with coefficients carried to
`(k ⊗ o_(E × F))^∨` by the identification induced by the cross product
(`TauCeti.dualOrientationModuleCross`), is the canonical class `[E × F]`. -/
theorem singularHomologyCoefficientMap_complZeroPairCross_dualOrientationClass :
    ConcreteCategory.hom
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
        (dualOrientationModuleCross k E F) (finrank ℝ (E × F)))
      (ConcreteCategory.hom (complZeroPairCross E F (dualOrientationModule k E)
        (dualOrientationModule k F) (finrank ℝ E) (finrank ℝ F) (finrank ℝ (E × F))
        Module.finrank_prod.symm) (dualOrientationClass k E ⊗ₜ dualOrientationClass k F)) =
      dualOrientationClass k (E × F) := by
  set ωE := (Module.finBasis ℝ E).orientation
  set ωF := (Module.finBasis ℝ F).orientation
  set trivE := Orientation.baseChangeOrientationModuleEquiv k ωE
  set trivF := Orientation.baseChangeOrientationModuleEquiv k ωF
  set zE := ConcreteCategory.hom (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωE rfl).inv
    (1 : k)
  set zF := ConcreteCategory.hom (Orientation.localHomologyIso (𝟙_ (ModuleCat.{w} k)) ωF rfl).inv
    (1 : k)
  have hτE : orientationModuleBaseChangeEquiv k E (trivE.symm 1) = zE :=
    orientationModuleBaseChangeEquiv_baseChangeOrientationModuleEquiv_symm_apply k E ωE 1
  have hτF : orientationModuleBaseChangeEquiv k F (trivF.symm 1) = zF :=
    orientationModuleBaseChangeEquiv_baseChangeOrientationModuleEquiv_symm_apply k F ωF 1
  -- The canonical classes are the images of `zE` and `zF` under the coefficient maps `1 ↦ trivE`
  -- and `1 ↦ trivF`.
  set cE : 𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k E :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ trivE.toLinearMap)
  set cF : 𝟙_ (ModuleCat.{w} k) ⟶ dualOrientationModule k F :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ trivF.toLinearMap)
  have hE := singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass k zE
    trivE.toLinearMap (by rw [← hτE, LinearEquiv.symm_apply_apply]; simp)
  have hF := singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass k zF
    trivF.toLinearMap (by rw [← hτF, LinearEquiv.symm_apply_apply]; simp)
  rw [← hE, ← hF]
  -- The cross product is natural in the coefficients.
  have hnat := ConcreteCategory.congr_hom (complZeroPairCross_coefficient_naturality E F cE cF
    (finrank ℝ E) (finrank ℝ F) _ Module.finrank_prod.symm) (zE ⊗ₜ zF)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at hnat
  rw [hnat, ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyCoefficientMap_comp]
  -- The coefficient map `(cE ⊗ cF) ≫ φ` is the multiplication followed by `1 ↦ v`.
  set v := (dualOrientationModuleCross k E F).hom (trivE.toLinearMap ⊗ₜ trivF.toLinearMap)
  have hmor : (cE ⊗ₘ cF) ≫ dualOrientationModuleCross k E F =
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v) := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    simp only [cE, cF, v, ModuleCat.hom_ofHom]
    -- `toSpanSingleton x r` is `r • x` and the scalars of `𝟙_ (ModuleCat k)` are those of `k`, by
    -- definition.
    exact (congrArg _ (TensorProduct.smul_tmul_smul a b _ _)).trans (map_smul _ _ _)
  rw [hmor, TopPair.singularHomologyCoefficientMap_comp, ConcreteCategory.comp_apply]
  refine singularHomologyCoefficientMap_toSpanSingleton_eq_dualOrientationClass k _ v ?_
  -- The class `(λ ∘ cross) (zE ⊗ zF)` corresponds to `Ψ (trivE⁻¹ 1 ⊗ trivF⁻¹ 1)`, where `v` takes
  -- the value `trivE (trivE⁻¹ 1) * trivF (trivF⁻¹ 1) = 1`.
  have hZ := orientationModuleBaseChangeEquiv_orientationModuleCrossEquiv_tmul k E F
    (trivE.symm 1) (trivF.symm 1)
  rw [hτE, hτF] at hZ
  rw [← hZ, LinearEquiv.symm_apply_apply,
    dualOrientationModuleCross_apply_orientationModuleCrossEquiv]
  simp

/-- **The identification with `k` is multiplicative for the cross product.** For classes `x` and
`y` of local homology with coefficients in the dual orientation lines of `E` and `F`, the class
`x × y`, with coefficients carried to `(k ⊗ o_(E × F))^∨` (`TauCeti.dualOrientationModuleCross`),
corresponds to the product of the elements of `k` corresponding to `x` and `y`
(`TauCeti.dualOrientationEquivSelf`). -/
theorem dualOrientationEquivSelf_singularHomologyCoefficientMap_complZeroPairCross
    (x : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).singularHomology (C := ModuleCat.{w} k)
      (dualOrientationModule k E) (finrank ℝ E))
    (y : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularHomology (C := ModuleCat.{w} k)
      (dualOrientationModule k F) (finrank ℝ F)) :
    dualOrientationEquivSelf k (E × F) (ConcreteCategory.hom
      ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (E × F)))).singularHomologyCoefficientMap
        (dualOrientationModuleCross k E F) (finrank ℝ (E × F)))
      (ConcreteCategory.hom (complZeroPairCross E F (dualOrientationModule k E)
        (dualOrientationModule k F) (finrank ℝ E) (finrank ℝ F) (finrank ℝ (E × F))
        Module.finrank_prod.symm) (x ⊗ₜ y))) =
      dualOrientationEquivSelf k E x * dualOrientationEquivSelf k F y := by
  have hx : x = dualOrientationEquivSelf k E x • dualOrientationClass k E := by
    rw [← dualOrientationEquivSelf_symm_one, ← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  have hy : y = dualOrientationEquivSelf k F y • dualOrientationClass k F := by
    rw [← dualOrientationEquivSelf_symm_one, ← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  conv_lhs => rw [hx, hy, TensorProduct.smul_tmul_smul, map_smul, map_smul,
    singularHomologyCoefficientMap_complZeroPairCross_dualOrientationClass, map_smul,
    dualOrientationEquivSelf_dualOrientationClass, smul_eq_mul, mul_one]

end Product

end TauCeti
