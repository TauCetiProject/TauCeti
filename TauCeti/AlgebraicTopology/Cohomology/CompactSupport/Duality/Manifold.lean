/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.MayerVietoris
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Duality
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.ModTwoCoefficients

import TauCeti.CategoryTheory.Linear.Int

/-!
# Poincaré duality for manifolds with a fundamental class

Let `M` be a Hausdorff topological manifold without boundary, charted on a real normed space `E`
of finite dimension `n`. Let `Λ` be a commutative ring, `G` a `Λ`-module free of rank one, for
instance `Λ` itself, and `L` any `Λ`-module. This file proves Poincaré duality in Hatcher's form
(Theorem 3.35) for a compatible family `μ` of classes `μ_K ∈ Hₙ(M, M ∖ K; G)`, for `K ⊆ M` compact,
whose classes at the points of `M` generate the local homology
(`TauCeti.RelativeClassFamily.IsGenerating`): the duality map

`D_M : Hᵖ_c(M; G, L) ⟶ H_q(M; L)`, `p + q = n`,

which caps a class supported in `K` with `μ_K` (`TauCeti.RelativeClassFamily.dualityMap`), is
bijective (`TauCeti.RelativeClassFamily.IsGenerating.bijective_dualityMap`). No compactness,
connectedness or countability of `M` is assumed. Such a family is an orientation of `M` with
coefficients in `G`, and there are two main cases.

* **Closed manifolds.** If `M` is compact and `μ ∈ Hₙ(M; G)` is a fundamental class, the cap product
  with `μ` is a bijection `Hᵖ(M; G, L) → H_q(M; L)`
  (`TauCeti.IsFundamentalClass.bijective_singularCapAddHom`). For `G = L = Λ` this is Poincaré
  duality over the ring `Λ` (`TauCeti.IsFundamentalClass.bijective_singularCapLinearMap`). It
  applies to nonorientable manifolds when `2 = 0` in `Λ`: a fundamental class then always exists
  (`TauCeti.exists_isFundamentalClass_of_two_eq_zero`,
  `TauCeti.exists_bijective_singularCapLinearMap_of_two_eq_zero`).
* **Oriented manifolds.** A homological orientation `o` of `M` has integral fundamental classes
  along compact sets (`TauCeti.HomologicalOrientation.relativeClassFamily`), and its duality map
  `Hᵖ_c(M; L) ⟶ H_q(M; L)` is bijective for every abelian group `L`
  (`TauCeti.HomologicalOrientation.bijective_dualityMap`). For compact `M` this is the classical
  statement about the fundamental class `[M]`
  (`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`).

The proof is Hatcher's induction over the open subsets of `M` (Lemma 3.36), run through the
Mayer–Vietoris induction principle over convex chart domains
(`TauCeti.mayerVietoris_induction_extChartAt_of_directed`), for the property of an open subset `U`,
with the restriction of `μ`, that its duality map is bijective in every degree:

* on a convex chart domain, which the chart carries onto a convex open subset of `E`
  (`TauCeti.isOpenEmbedding_domRestrict_chartAt_and_convex_range`), it holds by duality for
  convex open subsets of `E` (`TauCeti.RelativeClassFamily.bijective_dualityMap_of_convex`);
* it passes from `U`, `V` and `U ∩ V` to `U ∪ V`, by comparing the Mayer–Vietoris sequences of
  cohomology with compact supports and of homology
  (`TauCeti.RelativeClassFamily.bijective_dualityMap_comap_sup`); in the top degree this uses
  `Hⁿ⁺¹_c(U ∩ V) = 0`, the vanishing of cohomology with compact supports above the dimension
  (`TopCat.isZero_compactSupportCohomology_of_finrank_lt`);
* it passes to directed unions of open subsets
  (`TauCeti.RelativeClassFamily.bijective_dualityMap_comap_iSup_of_monotone`).

The model space `E` may live in any universe: the induction is run after replacing it by a copy of
Euclidean space in the universe of `M`.

## Main results

* `TauCeti.RelativeClassFamily.IsGenerating.bijective_dualityMap`: **Poincaré duality** for a
  generating family of relative classes.
* `TauCeti.IsFundamentalClass.bijective_singularCapAddHom`: for a closed manifold, the cap product
  with a fundamental class is bijective, for all coefficient modules.
* `TauCeti.IsFundamentalClass.bijective_singularCapLinearMap`: Poincaré duality over a commutative
  ring.
* `TauCeti.exists_bijective_singularCapLinearMap_of_two_eq_zero`: Poincaré duality for closed
  manifolds, orientable or not, over a commutative ring in which `2 = 0`.
* `TauCeti.HomologicalOrientation.bijective_dualityMap`: the duality map of an oriented manifold is
  bijective, and `TauCeti.HomologicalOrientation.isIso_dualityMap` as an isomorphism.
* `TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`: for a closed
  oriented manifold, the cap product with the fundamental class is bijective.
* `TauCeti.HomologicalOrientation.torsionPoincareDualEquiv`: for a closed oriented manifold,
  capping with the fundamental class restricts to an isomorphism of the torsion subgroups of
  integral cohomology and homology in complementary degrees.
* `TauCeti.HomologicalOrientation.isZero_singularHomology_codimOne_of_isZero`: if first integral
  homology vanishes on a closed oriented manifold, so does its codimension-one homology with
  every abelian coefficient group.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.35 and Lemma 3.36, Theorem 3.30 for closed manifolds, and Theorem 3.2
  for the universal coefficient theorem.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §5, the Mayer–Vietoris argument for Poincaré duality.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory Module TopologicalSpace Topology Set
open scoped Manifold

namespace TauCeti

universe w v

/-- The copy of `n`-dimensional Euclidean space in a given universe has dimension `n`. -/
private theorem finrank_ulift_euclideanSpace {n : ℕ} :
    finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) = n := by
  rw [(ULift.moduleEquiv (R := ℝ)).finrank_eq, finrank_euclideanSpace_fin]

section Model

variable {M : Type w} [TopologicalSpace M] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}

include E in
/-- A space charted on a real normed space of dimension `n`, in any universe, is charted on a real
normed space of dimension `n` in its own universe. -/
private theorem nonempty_chartedSpace_ulift (hn : finrank ℝ E = n) :
    Nonempty (ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n))) M) := by
  let f : E ≃ₜ ULift.{w} (EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearEquiv.ofFinrankEq (hn.trans finrank_ulift_euclideanSpace.symm)).toHomeomorph
  let _ := f.toOpenPartialHomeomorph.singletonChartedSpace rfl
  exact ⟨ChartedSpace.comp _ E M⟩

end Model

section CommRing

variable {Λ : Type w} [CommRing Λ] {G : ModuleCat.{w} Λ} {M : Type w} [TopologicalSpace M]
  [T2Space M] {n : ℕ}

section Generating

variable [Linear Λ (ModuleCat.{w} Λ)] [ModuleCat.IsStandardLinear.{w} Λ]
  [MonoidalLinear Λ (ModuleCat.{w} Λ)]

/-- Poincaré duality for every open subset of `M`, with the restriction of the family `μ`, for a
model space in the universe of `M`. -/
private theorem RelativeClassFamily.bijective_dualityMap_comap {E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {μ : RelativeClassFamily G M n}
    (hμ : μ.IsGenerating) (e : G ≃ₗ[Λ] Λ) (hn : finrank ℝ E = n) (L : ModuleCat.{w} Λ)
    (U : Opens M) (p q : ℕ) (h : p + q = n) :
    Function.Bijective ((μ.comap U.isOpenEmbedding').dualityMap L p q h) := by
  revert p q h
  refine mayerVietoris_induction_extChartAt_of_directed 𝓘(ℝ, E)
    (fun U : Opens M ↦ ∀ p q (h : p + q = n),
      Function.Bijective ((μ.comap U.isOpenEmbedding').dualityMap L p q h)) ?_ ?_ ?_ ?_ U
  · intro p q h
    have : IsEmpty (⊥ : Opens M) := ⟨fun x ↦ x.property⟩
    exact (μ.comap _).bijective_dualityMap_of_isEmpty L h
  · intro x C U hC hCc hCt hU _ p q h
    obtain ⟨hj, hjc⟩ := isOpenEmbedding_domRestrict_chartAt_and_convex_range hC hCc hCt hU
    exact bijective_dualityMap_of_convex (hμ.comap U.isOpenEmbedding') e hn L h hj hjc
  · intro U V hU hV hUV p q h
    -- The top degree needs `Hⁿ⁺¹_c(U ∩ V) = 0`, the vanishing above the dimension on `U ∩ V`.
    refine μ.bijective_dualityMap_comap_sup L h hU hV hUV ?_
    obtain rfl := ModuleCat.IsStandardLinear.eq_instLinear.{w} Λ
    have : Module.Projective Λ G := .of_equiv e.symm
    exact TopCat.isZero_compactSupportCohomology_of_finrank_lt G L (M := ↥(U ⊓ V)) (E := E)
      (m := n + 1) (by omega)
  · intro ι _ _ U hU hUD p q h
    exact μ.bijective_dualityMap_comap_iSup_of_monotone L h hU fun i ↦ hUD i p q h

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M]

/-- **Poincaré duality for a generating family of relative classes.** Let `M` be a Hausdorff
manifold without boundary of dimension `n`, charted on a finite-dimensional real normed space, let
`G` be a module free of rank one over a commutative ring `Λ`, and let `μ` be a compatible family of
classes `μ_K ∈ Hₙ(M, M ∖ K; G)`, for `K` compact, whose classes at the points of `M` generate the
local homology. Then the duality map `Hᵖ_c(M; G, L) ⟶ H_q(M; L)`, `p + q = n`, capping with the
classes `μ_K`, is bijective for every `Λ`-module `L`. No compactness, connectedness or countability
of `M` is assumed. -/
theorem RelativeClassFamily.IsGenerating.bijective_dualityMap {μ : RelativeClassFamily G M n}
    (hμ : μ.IsGenerating) (e : G ≃ₗ[Λ] Λ) (hn : finrank ℝ E = n) (L : ModuleCat.{w} Λ) (p q : ℕ)
    (h : p + q = n) : Function.Bijective (μ.dualityMap L p q h) := by
  -- Replace the model space by one in the universe of `M`.
  obtain ⟨_⟩ := nonempty_chartedSpace_ulift (M := M) hn
  have hrange : range (Subtype.val : (⊤ : Opens M) → M) = range (id : M → M) := by
    ext x
    simp
  have := (μ.bijective_dualityMap_comap_iff_of_range_eq L h (⊤ : Opens M).isOpenEmbedding'
    IsOpenEmbedding.id hrange).1
      (RelativeClassFamily.bijective_dualityMap_comap hμ e
        finrank_ulift_euclideanSpace L ⊤ p q h)
  rwa [RelativeClassFamily.comap_id] at this

/-- **Poincaré duality for a closed manifold with a fundamental class.** For a compact Hausdorff
manifold `M` without boundary of dimension `n`, coefficients `G` free of rank one over a commutative
ring `Λ`, and a fundamental class `μ ∈ Hₙ(M; G)`, a class whose image in the local homology at every
point is a generator, the cap product with `μ` is a bijection `Hᵖ(M; G, L) → H_q(M; L)` for
`p + q = n` and every `Λ`-module `L`. No orientation over `ℤ` is assumed. -/
theorem IsFundamentalClass.bijective_singularCapAddHom [CompactSpace M] (e : G ≃ₗ[Λ] Λ)
    (hn : finrank ℝ E = n) (L : ModuleCat.{w} Λ)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology G n : ModuleCat.{w} Λ)}
    (hμ : IsFundamentalClass μ) (p q : ℕ) (h : p + q = n) :
    Function.Bijective ((TopCat.of M).singularCapAddHom Λ (ρ_ _).inv (ρ_ L).hom h μ) := by
  have := ((RelativeClassFamily.isGenerating_ofHomology_iff.2 hμ).bijective_dualityMap e hn L p q
    h).comp (ConcreteCategory.bijective_of_isIso
      (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := G) (k := Λ) (M := L)
        (X := TopCat.of M) p).inv)
  convert this using 1
  funext α
  exact (TopCat.singularCapAddHom_apply ..).trans
    (RelativeClassFamily.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv L μ p q h α).symm

end Generating

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [CompactSpace M]

/-- **Poincaré duality over a commutative ring.** For a compact Hausdorff manifold `M` without
boundary of dimension `n` and a fundamental class `μ ∈ Hₙ(M; Λ)` over a commutative ring `Λ`, the
cap product with `μ` is a bijection `Hᵖ(M; Λ) → H_q(M; Λ)` for `p + q = n`, with homology and
cohomology formed from singular chains over `Λ`. -/
theorem IsFundamentalClass.bijective_singularCapLinearMap (hn : finrank ℝ E = n)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of Λ Λ) n : ModuleCat.{w} Λ)}
    (hμ : IsFundamentalClass μ) {p q : ℕ} (h : p + q = n) :
    Function.Bijective ((TopCat.of M).singularCapLinearMap Λ h μ) := by
  have : Function.Bijective ((TopCat.of M).singularCapAddHom Λ (ρ_ (𝟙_ (ModuleCat.{w} Λ))).inv
      (ρ_ (𝟙_ (ModuleCat.{w} Λ))).hom h μ) :=
    hμ.bijective_singularCapAddHom (.refl Λ Λ) hn (𝟙_ (ModuleCat.{w} Λ)) p q h
  -- The two unitors of the tensor unit agree.
  rw [← unitors_equal, ← unitors_inv_equal] at this
  exact (congrArg (fun f : _ →+ _ ↦ Function.Bijective f)
    ((TopCat.of M).toAddMonoidHom_singularCapLinearMap Λ h μ)).mpr this

/-- **Poincaré duality for coefficients in which `2 = 0`.** Let `M` be a compact Hausdorff manifold
without boundary of dimension `n`, not necessarily orientable, and let `Λ` be a commutative ring in
which `2 = 0`. Then there is a fundamental class `μ ∈ Hₙ(M; Λ)`, and capping with it is a bijection
`Hᵖ(M; Λ) → H_q(M; Λ)` for all `p + q = n`. -/
theorem exists_bijective_singularCapLinearMap_of_two_eq_zero (h2 : (2 : Λ) = 0)
    (hn : finrank ℝ E = n) :
    ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of Λ Λ) n : ModuleCat.{w} Λ),
      IsFundamentalClass μ ∧ ∀ (p q : ℕ) (h : p + q = n),
        Function.Bijective ((TopCat.of M).singularCapLinearMap Λ h μ) := by
  obtain ⟨_⟩ := nonempty_chartedSpace_ulift (M := M) hn
  obtain ⟨μ, hμ⟩ := exists_isFundamentalClass_of_two_eq_zero (M := M)
    (E := ULift.{w} (EuclideanSpace ℝ (Fin n))) h2 finrank_ulift_euclideanSpace
  exact ⟨μ, hμ, fun p q h ↦ hμ.bijective_singularCapLinearMap hn h⟩

end CommRing

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (L : ModuleCat.{0} ℤ)

/-- **Poincaré duality for an oriented manifold.** For a homological orientation `o` of a Hausdorff
manifold `M` without boundary of dimension `n`, charted on a finite-dimensional real normed space,
the duality map `Hᵖ_c(M; L) ⟶ H_q(M; L)`, `p + q = n`, capping with the fundamental classes of `o`
along compact sets, is bijective, for every abelian group `L`. No compactness, connectedness or
countability of `M` is assumed. -/
theorem bijective_dualityMap (p q : ℕ) (h : p + q = n) :
    Function.Bijective ((o.relativeClassFamily hn).dualityMap L p q h) :=
  (o.isGenerating_relativeClassFamily hn).bijective_dualityMap ULift.moduleEquiv hn L p q h

/-- **Poincaré duality for an oriented manifold**, as an isomorphism `Hᵖ_c(M; L) ≅ H_q(M; L)`. -/
instance isIso_dualityMap (p q : ℕ) (h : p + q = n) :
    IsIso ((o.relativeClassFamily hn).dualityMap L p q h) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (o.bijective_dualityMap hn L p q h)

/-- **Poincaré duality for a closed oriented manifold.** For a compact Hausdorff manifold `M`
without boundary of dimension `n` with a homological orientation, the cap product with the
fundamental class, `α ↦ [M] ⌢ α` (`TopCat.singularCapAddHom`), is a bijection
`Hᵖ(M; L) → H_q(M; L)` for `p + q = n`. -/
theorem bijective_singularCapAddHom_fundamentalClass [CompactSpace M] (p q : ℕ) (h : p + q = n) :
    Function.Bijective
      ((TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom h (o.fundamentalClass hn)) :=
  (o.isFundamentalClass_fundamentalClass hn).bijective_singularCapAddHom ULift.moduleEquiv hn L
    p q h

/-- **Poincaré duality on torsion subgroups**: for a closed oriented manifold `M` of dimension
`n = p + q`, capping with the fundamental class `[M]` restricts to an isomorphism
`Tors Hᵖ(M; ℤ) ≃ Tors H_q(M; ℤ)`. -/
def torsionPoincareDualEquiv [CompactSpace M] {p q : ℕ} (h : p + q = n) :
    AddCommGroup.torsion ((TopCat.of M).integralCohomology p) ≃+
      AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :=
  let e := AddEquiv.ofBijective _
    (o.bijective_singularCapAddHom_fundamentalClass hn (ModuleCat.of ℤ ℤ) p q h)
  (e.addSubgroupMap _).trans (AddEquiv.addSubgroupCongr e.map_torsion)

/-- The Poincaré dual of a torsion class `α` is the cap product `[M] ⌢ α`. -/
@[simp]
theorem coe_torsionPoincareDualEquiv_apply [CompactSpace M] {p q : ℕ} (h : p + q = n)
    (α : AddCommGroup.torsion ((TopCat.of M).integralCohomology p)) :
    (o.torsionPoincareDualEquiv hn h α :
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) =
      (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom h
        (o.fundamentalClass hn) α :=
  (rfl)

/-- On a closed oriented manifold with vanishing first integral homology, codimension-one
homology vanishes with every abelian coefficient group. -/
theorem isZero_singularHomology_codimOne_of_isZero [CompactSpace M]
    {q : ℕ} (o : HomologicalOrientation M E (q + 1)) (hd : finrank ℝ E = q + 1)
    (L : ModuleCat ℤ) (h₁ : IsZero (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) :
    IsZero (((singularHomologyFunctor (ModuleCat ℤ) q).obj L).obj (TopCat.of M)) := by
  have hc := (TopCat.of M).isZero_singularCohomology_succ_of_projective_homology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) L 0 h₁
  -- Duality uses the preadditive ℤ-linear structure, while the universal coefficient theorem
  -- uses the module-category structure. Uniqueness identifies the two cohomology objects.
  let e := eqToIso (congrArg (fun A : Linear ℤ (ModuleCat.{0} ℤ) ↦
    @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ A L (TopCat.of M) 1)
    (Subsingleton.elim Linear.preadditiveIntLinear ModuleCat.instLinear))
  have := ModuleCat.subsingleton_of_isZero (hc.of_iso e)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (o.bijective_singularCapAddHom_fundamentalClass hd L 1 q (Nat.add_comm ..)).2.subsingleton

end HomologicalOrientation

end TauCeti
