/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.ProdThomPair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.NormalChart
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Relative cohomology of the Thom pair of a product bundle

Let `B` be a topological space and `F` a real normed space of finite dimension `r`. The relative
singular homology of the Thom pair `(B × F, B × (F ∖ {0}))` of the product bundle vanishes below
degree `r`, and `Hᵣ(B × F, B × (F ∖ {0})) ≅ H₀(B)` naturally in `B`
(`TauCeti.AlgebraicTopology.Singular.ProdThomPair`). This file computes the relative singular
cohomology up to degree `r`, with coefficients `Hom(C(-; R), M)` for modules `R` and `M` over a
commutative ring `k`, `R` projective (for instance `R = M = k = ℤ`):

* `Hⁿ(B × F, B × (F ∖ {0}); R, M) = 0` for `n < r`
  (`TauCeti.isZero_singularCohomology_prodThomPair`);
* `Hʳ(B × F, B × (F ∖ {0}); R, M) ≃ₗ[k] (H₀(B; R) ⟶ M)`, naturally in `B`
  (`TauCeti.prodThomPairSingularCohomologyEquiv`);
* consequently a class in `Hʳ(B × F, B × (F ∖ {0}))` is determined by its restrictions to the fibre
  pairs `(F, F ∖ {0})` over the points of `B`
  (`TauCeti.singularCohomology_prodThomPair_ext`).

Since the relative homology vanishes, and so is projective, below degree `r`, the relative
Kronecker map `Hⁿ ⟶ Hom(Hₙ, M)` is bijective up to degree `r`
(`TopPair.singularKronecker_bijective_of_projective_homology_lt`): no `Ext` term contributes. The
last statement then follows by naturality from the fact that the fibre pairs generate
`Hᵣ(B × F, B × (F ∖ {0}))` (`TauCeti.singularHomology_prodThomPair_hom_ext`).

These are the facts about a single trivializing open set used to construct Thom classes by
Mayer–Vietoris over unions of trivializing open sets: the vanishing below the rank makes the
restriction to the two pieces injective in degree `r`, and the determination by fibres makes local
Thom classes agree on overlaps.

In every degree, the absolute cohomology of `B × F` is pulled back from `B` when `F` is
contractible (`TauCeti.exists_singularCohomologyMap_prodThomPairProj_eq`), and pulling back from
`B` to `B × (F ∖ {0})` is injective when `F` is nonzero
(`TauCeti.injective_singularCohomologyMap_prodThomPairPuncturedProj`). These two facts locate the
image of the restriction `Hᵐ(B × F) ⟶ Hᵐ(B × (F ∖ {0}))` in the long exact sequence of the pair,
from which the relative cohomology of the pair in degrees at least the rank is computed
(`TauCeti.bijective_singularCohomologyδ_prodThomPair_comp_inr`,
`TauCeti.prodThomPairSingularCohomologySphereEquiv`,
`TauCeti.prodThomPairSingularCohomologyLineEquiv`).

For a contractible base, the fibre inclusion induces an isomorphism in every degree of relative
singular cohomology, inverse to pullback along the projection
(`TauCeti.prodThomPairFiberSingularCohomologyIso`). This identifies each cohomology class on
the product Thom pair with its restriction to any chosen normal fibre.

For a chart flattening a support onto the zero-normal plane, the relative cohomology of the
chart ball is identified with that of the normal fibre in every degree
(`OpenPartialHomeomorph.chartBallNormalSingularCohomologyIso`).

## Main definitions and results

* `TauCeti.prodThomPairFiberSingularCohomologyIso`: the all-degree normal-fibre comparison for a
  contractible base, with no finite-dimensional or projective-coefficient hypothesis.
* `TauCeti.isZero_singularCohomology_prodThomPair`: `Hⁿ(B × F, B × (F ∖ {0})) = 0` for
  `n < dim F`.
* `TauCeti.prodThomPairSingularCohomologyEquiv`: `Hʳ(B × F, B × (F ∖ {0}); R, M) ≃ₗ[k]
  (H₀(B; R) ⟶ M)` for `r = dim F`, with its naturality
  `TauCeti.prodThomPairSingularCohomologyEquiv_naturality`.
* `TauCeti.singularCohomology_prodThomPair_ext`: classes in degree `dim F` agreeing on every fibre
  are equal (`TauCeti.singularCohomology_prodThomPair_ext_of_finrank_eq` in a degree equal to
  `dim F` only propositionally).
* `TauCeti.exists_singularCohomologyMap_prodThomPairProj_eq`,
  `TauCeti.injective_singularCohomologyMap_prodThomPairPuncturedProj`: the absolute cohomology of
  `B × F` and of `B × (F ∖ {0})` compared with that of `B`.
* `TauCeti.bijective_singularCohomologyδ_prodThomPair_comp_inr`: the connecting morphism of the
  pair is bijective on a complement of the classes pulled back from `B`.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.D, Theorem 4D.10 and its proof (the Thom
  isomorphism, first over a trivializing open set and then by Mayer–Vietoris).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10.
* The contractible-base normal-fibre comparison is adapted from
  [Paul-Lez/HodgeConjecture, NormalSlicePurity.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/NormalSlicePurity.lean).
* The chart comparison follows the homological construction
  `OpenPartialHomeomorph.chartBallNormalSingularHomologyIso` in
  [Paul-Lez/HodgeConjecture, FlattenedSupport.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/FlattenedSupport.lean).
-/

public section

noncomputable section

open CategoryTheory Limits Module AlgebraicTopology

universe w v u

namespace TauCeti

section ContractibleBase

variable {B : Type w} [TopologicalSpace B] [ContractibleSpace B]
  (F : Type w) [TopologicalSpace F] [Zero F]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- Restriction to a fibre over a contractible base induces an isomorphism in every degree
of relative singular cohomology, with inverse given by pullback along projection. -/
def prodThomPairFiberSingularCohomologyIso (b : B) (n : ℕ) :
    (prodThomPair B F).singularCohomology R k M n ≅
      (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R k M n :=
  (((prodThomPairSingularChainHomotopyEquiv F R b).linearYonedaFunctorMap k M).toHomologyIso n).symm

/-- The forward map is cohomology of fibre inclusion. -/
@[simp]
theorem prodThomPairFiberSingularCohomologyIso_hom (b : B) (n : ℕ) :
    (prodThomPairFiberSingularCohomologyIso F R k M b n).hom =
      TopPair.singularCohomologyMap (prodThomPairFiberMap F b) n := by
  rw [prodThomPairFiberSingularCohomologyIso, Iso.symm_hom,
    HomotopyEquiv.toHomologyIso_inv, HomotopyEquiv.linearYonedaFunctorMap_inv,
    prodThomPairSingularChainHomotopyEquiv_inv]
  rfl

/-- The inverse map is cohomology of projection. -/
@[simp]
theorem prodThomPairFiberSingularCohomologyIso_inv (b : B) (n : ℕ) :
    (prodThomPairFiberSingularCohomologyIso F R k M b n).inv =
      TopPair.singularCohomologyMap (prodThomPairSnd B F) n := by
  rw [prodThomPairFiberSingularCohomologyIso, Iso.symm_inv,
    HomotopyEquiv.toHomologyIso_hom, HomotopyEquiv.linearYonedaFunctorMap_hom,
    prodThomPairSingularChainHomotopyEquiv_hom]
  rfl

end ContractibleBase

variable {k : Type*} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]
  (B : Type w) [TopologicalSpace B] {B' : Type w} [TopologicalSpace B']
  (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The relative Kronecker map of the Thom pair of a product bundle is bijective up to the rank,
since the relative homology vanishes below it. -/
private theorem singularKronecker_prodThomPair_bijective [Linear k (ModuleCat.{w} k)] {n : ℕ}
    (hn : n ≤ finrank ℝ F) :
    Function.Bijective ((prodThomPair B F).singularKronecker (R := R) (M := M) k n) :=
  (prodThomPair B F).singularKronecker_bijective_of_projective_homology_lt R M n fun _ hj ↦
    (isZero_singularHomology_prodThomPair R B F (hj.trans_le hn)).projective

/-- **The relative cohomology of the Thom pair of a product bundle vanishes below the rank**:
`Hⁿ(B × F, B × (F ∖ {0}); R, M) = 0` for `n < dim F`. -/
theorem isZero_singularCohomology_prodThomPair [Linear k (ModuleCat.{w} k)] {n : ℕ}
    (hn : n < finrank ℝ F) :
    IsZero ((prodThomPair B F).singularCohomology R k M n) :=
  (prodThomPair B F).isZero_singularCohomology_of_isZero_singularHomology R M n fun _ hj ↦
    isZero_singularHomology_prodThomPair R B F (hj.trans_lt hn)

/-- **The top relative cohomology of the Thom pair of a product bundle**: for `F` of dimension
`r`, `Hʳ(B × F, B × (F ∖ {0}); R, M) ≃ₗ[k] (H₀(B; R) ⟶ M)`. A class goes to its evaluation on
`Hᵣ(B × F, B × (F ∖ {0}); R)`, read on `H₀(B; R)` through
`TauCeti.prodThomPairSingularHomologyIso`. -/
def prodThomPairSingularCohomologyEquiv :
    (prodThomPair B F).singularCohomology R k M (finrank ℝ F) ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{w} k) 0).obj R).obj (TopCat.of B) ⟶ M) :=
  (LinearEquiv.ofBijective _ (singularKronecker_prodThomPair_bijective R M B F le_rfl)).trans
    (Linear.homCongr k (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)) (Iso.refl M))

/-- `TauCeti.prodThomPairSingularCohomologyEquiv` evaluates a class on relative homology and reads
the result on `H₀(B; R)`. -/
theorem prodThomPairSingularCohomologyEquiv_apply
    (u : (prodThomPair B F).singularCohomology R k M (finrank ℝ F)) :
    prodThomPairSingularCohomologyEquiv R M B F u =
      (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)).inv ≫
        (prodThomPair B F).singularKronecker k _ u := by
  simp [prodThomPairSingularCohomologyEquiv, Linear.homCongr_apply]

omit [Module.Projective k R] in
variable {B F} in
/-- Evaluating a class on relative homology and reading the result on `H₀(B; R)` is natural in
continuous maps of the base, for any `k`-linear structure on `ModuleCat k`. -/
private theorem prodThomPairSingularHomologyIso_inv_comp_singularKronecker_naturality
    [Linear k (ModuleCat.{w} k)] (g : C(B, B'))
    (u : (prodThomPair B' F).singularCohomology R k M (finrank ℝ F)) :
    (prodThomPairSingularHomologyIso R B F 0 (finrank ℝ F)).inv ≫
        (prodThomPair B F).singularKronecker k _
          (TopPair.singularCohomologyMap (prodThomPairMap F g) _ u) =
      ((singularHomologyFunctor (ModuleCat.{w} k) 0).obj R).map (TopCat.ofHom g) ≫
        (prodThomPairSingularHomologyIso R B' F 0 (finrank ℝ F)).inv ≫
          (prodThomPair B' F).singularKronecker k _ u := by
  rw [TopPair.singularKronecker_naturality,
    prodThomPairSingularHomologyIso_inv_naturality_assoc R B F g 0 (finrank ℝ F)]

variable {B F} in
/-- The identification `Hʳ(B × F, B × (F ∖ {0}); R, M) ≃ₗ[k] (H₀(B; R) ⟶ M)` is natural in
continuous maps of the base. -/
theorem prodThomPairSingularCohomologyEquiv_naturality (g : C(B, B'))
    (u : (prodThomPair B' F).singularCohomology R k M (finrank ℝ F)) :
    prodThomPairSingularCohomologyEquiv R M B F
        (TopPair.singularCohomologyMap (prodThomPairMap F g) _ u) =
      ((singularHomologyFunctor (ModuleCat.{w} k) 0).obj R).map (TopCat.ofHom g) ≫
        prodThomPairSingularCohomologyEquiv R M B' F u := by
  rw [prodThomPairSingularCohomologyEquiv_apply, prodThomPairSingularCohomologyEquiv_apply]
  exact prodThomPairSingularHomologyIso_inv_comp_singularKronecker_naturality R M g u

variable {R M B F} in
/-- **Classes in the top degree are determined on the fibres**: two classes of
`Hʳ(B × F, B × (F ∖ {0}); R, M)`, `r = dim F`, whose restrictions to the fibre pair
`(F, F ∖ {0})` over every point of `B` agree, are equal. -/
theorem singularCohomology_prodThomPair_ext [Linear k (ModuleCat.{w} k)]
    {u v : (prodThomPair B F).singularCohomology R k M (finrank ℝ F)}
    (h : ∀ b, TopPair.singularCohomologyMap (prodThomPairFiberMap F b) _ u =
      TopPair.singularCohomologyMap (prodThomPairFiberMap F b) _ v) : u = v := by
  -- Compare the evaluations of `u` and `v` on relative homology, which are determined on the
  -- fibres.
  refine (singularKronecker_prodThomPair_bijective R M B F le_rfl).1
    (singularHomology_prodThomPair_hom_ext fun b ↦ ?_)
  rw [← TopPair.singularKronecker_naturality, ← TopPair.singularKronecker_naturality, h b]

variable {R M B F} in
/-- `TauCeti.singularCohomology_prodThomPair_ext` in a degree `d` equal to `dim F` only
propositionally, as for the fibre `ℂ` in degree `2`. -/
theorem singularCohomology_prodThomPair_ext_of_finrank_eq [Linear k (ModuleCat.{w} k)] {d : ℕ}
    (hd : finrank ℝ F = d) {u v : (prodThomPair B F).singularCohomology R k M d}
    (h : ∀ b, TopPair.singularCohomologyMap (prodThomPairFiberMap F b) d u =
      TopPair.singularCohomologyMap (prodThomPairFiberMap F b) d v) : u = v := by
  subst hd
  exact singularCohomology_prodThomPair_ext h

section Projection

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)
  {B : Type w} [TopologicalSpace B] {F : Type w} [TopologicalSpace F] [Zero F]

open MonoidalCategory

/-- Every class of `Hᵐ(B × F; M)` is pulled back from the base when `F` is contractible. -/
theorem exists_singularCohomologyMap_prodThomPairProj_eq [ContractibleSpace F] (m : ℕ)
    (y : (prodThomPair B F).fst.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M m) :
    ∃ b, TopCat.singularCohomologyMap (prodThomPairProj B F) m b = y := by
  have := (ContinuousMap.HomotopyEquiv.prodContractible B F).isIso_singularCohomologyMap
    (𝟙_ (ModuleCat.{w} k)) k M m
  rw [ContinuousMap.HomotopyEquiv.prodContractible_toFun] at this
  have hproj : TopCat.ofHom ContinuousMap.fst = prodThomPairProj B F :=
    TopCat.ext fun p ↦ (prodThomPairProj_apply F p).symm
  have : IsIso (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := M)
    (prodThomPairProj B F) m) := hproj ▸ this
  exact (ConcreteCategory.bijective_of_isIso _).2 y

/-- Pulling back along the projection `B × (F ∖ {0}) → B` is injective when `F` has a nonzero
vector `v`, since the projection then has the section `b ↦ (b, v)`. -/
theorem injective_singularCohomologyMap_prodThomPairPuncturedProj {v : F} (hv : v ≠ 0) (m : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
      (M := M) (prodThomPairPuncturedProj B F) m) := by
  refine Function.LeftInverse.injective
    (g := TopCat.singularCohomologyMap (prodThomPairPuncturedSection B v hv) m) fun b ↦ ?_
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    prodThomPairPuncturedSection_comp_prodThomPairPuncturedProj,
    TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- **The connecting morphism of the Thom pair of a product bundle on a complement of the
pulled-back classes.** Let `F` be contractible with a nonzero vector `v`, and let
`D : Hʳ(B; M) × N ≃ₗ[k] Hʳ(B × (F ∖ {0}); M)` send each `(b, 0)` to the restriction of the
pullback of `b` to `B × F`. Then `c ↦ δ (D (0, c))` is a bijection from `N` onto
`Hᵐ(B × F, B × (F ∖ {0}); M)`, `m = r + 1`. Indeed, in the long exact sequence of the pair the
restriction `Hʳ(B × F; M) ⟶ Hʳ(B × (F ∖ {0}); M)` has image the classes `D (b, 0)`, and the
restriction `Hᵐ(B × F; M) ⟶ Hᵐ(B × (F ∖ {0}); M)` is injective. -/
theorem bijective_singularCohomologyδ_prodThomPair_comp_inr [ContractibleSpace F] {v : F}
    (hv : v ≠ 0) {N : Type*} [AddCommGroup N] [Module k N] (r m : ℕ) (h : r + 1 = m)
    (D : ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} k)) k M r × N) ≃ₗ[k]
      (prodThomPair B F).snd.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M r)
    (hD : ∀ b, D (b, 0) = TopCat.singularCohomologyMap (prodThomPair B F).map r
      (TopCat.singularCohomologyMap (prodThomPairProj B F) r b)) :
    Function.Bijective
      (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k M r m h).hom ∘ₗ
        D.toLinearMap ∘ₗ LinearMap.inr k _ N) := by
  let P := prodThomPair B F
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun z ↦ ?_⟩
  · -- If `δ (D (0, c)) = 0`, then `D (0, c)` is restricted from `B × F`, where every class is
    -- pulled back from `B`, so `D (0, c) = D (b, 0)` for some `b`.
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularCohomology_exact_subspace (𝟙_ (ModuleCat.{w} k)) k M r m h) (D (0, c)) hc
    obtain ⟨b, rfl⟩ := exists_singularCohomologyMap_prodThomPairProj_eq M _ y
    rw [← hD] at hy
    exact congrArg Prod.snd (D.injective hy).symm
  · -- The class `z` maps to a class of `B × F` pulled back from `B` whose restriction to
    -- `B × (F ∖ {0})` vanishes; since `π^*` is injective, `z` maps to zero, so
    -- `z = δ (D (b, c))` by exactness, and `δ (D (b, 0)) = 0`.
    obtain ⟨b, hb⟩ := exists_singularCohomologyMap_prodThomPairProj_eq M _
      (P.singularCohomologyπ _ k M _ z)
    have hπ : P.singularCohomologyπ _ k M _ z = 0 := by
      have h0 := ConcreteCategory.congr_hom
        (P.singularCohomologyπ_comp_singularCohomologyMap (𝟙_ (ModuleCat.{w} k)) k M m) z
      rw [ConcreteCategory.comp_apply, ← hb, ← ConcreteCategory.comp_apply,
        ← TopCat.singularCohomologyMap_comp, map_comp_prodThomPairProj] at h0
      rw [← hb, injective_singularCohomologyMap_prodThomPairPuncturedProj M hv _
        (h0.trans (map_zero _).symm), map_zero]
    obtain ⟨x, rfl⟩ : ∃ x, (P.singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k M r m h) x = z :=
      (ShortComplex.moduleCat_exact_iff _).1
        (P.singularCohomology_exact_relative (𝟙_ (ModuleCat.{w} k)) k M r m h) z hπ
    obtain ⟨⟨b', c⟩, rfl⟩ := D.surjective x
    refine ⟨c, ?_⟩
    have hδ : (P.singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k M r m h) (D (b', 0)) = 0 := by
      rw [hD, ← ConcreteCategory.comp_apply,
        P.singularCohomologyMap_comp_singularCohomologyδ (𝟙_ (ModuleCat.{w} k)) k M r m h]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
    have hbc : ((b', c) : _ × _) = (b', 0) + (0, c) := by simp
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_toLinearMap]
    rw [hbc, map_add, map_add, hδ, zero_add]

end Projection

end TauCeti

namespace OpenPartialHomeomorph

section NormalChart

variable {M E F : Type w} [TopologicalSpace M]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  (e : OpenPartialHomeomorph M (E × F)) {b : M} {r : ℝ}
  (hr : 0 < r) (hball : Metric.ball (e b) r ⊆ e.target)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (N : C)

/-- Relative singular cohomology of a flattened chart ball is the local cohomology of its normal
fibre. The tangential vector space is contractible, and the comparison works in every degree. -/
def chartBallNormalSingularCohomologyIso {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (TopPair.interPair (X := TopCat.of M) (e.chartBall b r) Sᶜ).singularCohomology R k N n ≅
      (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R k N n :=
  TopPair.singularCohomologyMapIso R k N (e.chartBallProdThomPairIso hr hball hzero hS) n ≪≫
    TauCeti.prodThomPairFiberSingularCohomologyIso F R k N (0 : E) n

/-- The comparison is pullback along the normal fibre followed by the radial chart. -/
@[simp] lemma chartBallNormalSingularCohomologyIso_hom {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (chartBallNormalSingularCohomologyIso e hr hball R k N hzero hS n).hom =
      TopPair.singularCohomologyMap
        (TauCeti.prodThomPairFiberMap F (0 : E) ≫
          (e.chartBallProdThomPairIso hr hball hzero hS).hom) n := by
  simp only [chartBallNormalSingularCohomologyIso, Iso.trans_hom,
    TopPair.singularCohomologyMapIso_hom, TauCeti.prodThomPairFiberSingularCohomologyIso_hom,
    TopPair.singularCohomologyMap_comp]

/-- The inverse comparison is pullback along the normal projection after the inverse radial
chart. -/
@[simp] lemma chartBallNormalSingularCohomologyIso_inv {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (chartBallNormalSingularCohomologyIso e hr hball R k N hzero hS n).inv =
      TopPair.singularCohomologyMap
        ((e.chartBallProdThomPairIso hr hball hzero hS).inv ≫ TauCeti.prodThomPairSnd E F) n := by
  simp only [chartBallNormalSingularCohomologyIso, Iso.trans_inv,
    TopPair.singularCohomologyMapIso_inv, TauCeti.prodThomPairFiberSingularCohomologyIso_inv,
    TopPair.singularCohomologyMap_comp]

end NormalChart

end OpenPartialHomeomorph
