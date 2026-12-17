/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality
public import TauCeti.Topology.Category.TopTriple

/-!
# The long exact sequence of a triple for cohomology with values in a local system

For a triple `B ⊆ A ⊆ X` and a local coefficient system `L` on `X`, the relative cochains with
values in `L` (`TopPair.directCochainComplex`) form a sequence

`0 ⟶ C*(X, A; L) ⟶ C*(X, B; L) ⟶ C*(A, B; L|A) ⟶ 0`.

The first map is the inclusion of the cochains vanishing on `A` among those vanishing on `B`
(`TauCeti.TopTriple.directCochainComplexTotalToOuter`), the second the restriction of cochains
along the map of pairs `(A, B) ⟶ (X, B)` (`TopPair.directCochainComplexMap`). The sequence is short
exact (`TauCeti.TopTriple.shortExact_directCochainComplexShortComplex`), with no hypothesis on the
fibres of `L`: a cochain of `(X, B)` restricting to zero on `A` vanishes on `A`, and a cochain of
`(A, B)` extends to a cochain of `X`, which then vanishes on `B`.

Its long exact cohomology sequence is the long exact sequence of the triple,

`⋯ ⟶ Hⁿ(X, A; L) ⟶ Hⁿ(X, B; L) ⟶ Hⁿ(A, B; L|A) ⟶ Hⁿ⁺¹(X, A; L) ⟶ ⋯`

(`TauCeti.TopTriple.directCohomologyδ` and the three exactness statements), natural in the local
coefficient system. Its connecting morphism is the map `Hⁿ(A, B; L|A) ⟶ Hⁿ(A; L|A)` followed by the
connecting morphism of the pair `(X, A)`
(`TauCeti.TopTriple.directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ`). For the
triples of consecutive skeleta `(Xⁿ⁺¹, Xⁿ, Xⁿ⁻¹)` of a CW complex the triple connecting morphism
is therefore the cellular coboundary with values in a local system, up to the identification of
the coefficients
(`TauCeti.directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ`).
The criteria at the end of the file, under which a map of the triple sequence is an isomorphism
because the adjacent groups vanish
(`TauCeti.TopTriple.isIso_directCohomologyMap_innerToTotal_of_isZero`,
`TauCeti.TopTriple.isIso_directCohomologyTotalToOuter_of_isZero`), are the form in which the
sequence is used along a skeletal filtration, where the relative groups of consecutive skeleta
vanish outside one degree.

This is the cohomological counterpart of the triple sequence of twisted homology
(`TauCeti.TopTriple.shortExact_twistedChainComplexShortComplex`), with values in `L` itself rather
than in its dual.

## Main declarations

* `TauCeti.TopTriple.directCochainComplexTotalToOuter`: the inclusion
  `C*(X, A; L) ⟶ C*(X, B; L)`.
* `TauCeti.TopTriple.shortExact_directCochainComplexShortComplex`: the cochain sequence of a
  triple is short exact.
* `TauCeti.TopTriple.directCohomologyδ`: the connecting morphism `Hⁿ(A, B; L|A) ⟶ Hᵐ(X, A; L)`.
* `TauCeti.TopTriple.directCohomology_exact_outer`, `TauCeti.TopTriple.directCohomology_exact_total`
  and `TauCeti.TopTriple.directCohomology_exact_inner`: exactness of the triple sequence.
* `TauCeti.TopTriple.directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ`: the triple
  connecting morphism through the pair connecting morphism of `(X, A)`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1 (the long exact sequence of a triple) and
  Section 3.H (cohomology with local coefficients).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u v w

namespace TauCeti.TopTriple

variable {R : Type u} [Ring R] (T : TopTriple.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R T.fst)

-- The pair API is stated with pair projections: the subspace maps `(outerPair.obj T).map` and
-- `TopPair.Hom.fst (innerToTotal.app T)` are `T.outerMap` by definition
-- (`TauCeti.TopTriple.outerPair_obj_map`, `TauCeti.TopTriple.innerToTotal_app_fst`), and so are
-- the coefficient systems pulled back along them. Rewriting cannot see through these wrappers
-- inside the dependent cochain types, so several steps below close goals with `exact` instead.

/-- The inclusion `C*(X, A; L) ⟶ C*(X, B; L)` of the cochains vanishing on `A` among the cochains
vanishing on `B`: restriction along the map of pairs `(X, B) ⟶ (X, A)` given by the identity of
`X`. -/
def directCochainComplexTotalToOuter :
    (outerPair.obj T).directCochainComplex L ⟶ (totalPair.obj T).directCochainComplex L :=
  TopPair.directCochainComplexMap (totalToOuter.app T) L ≫
    (totalPair.obj T).directCochainComplexCoefficientMap ((pullbackIdIso T.fst).hom.app L)

/-- The inclusion `C*(X, A; L) ⟶ C*(X, B; L)` is the identity on the underlying cochains of `X`. -/
@[reassoc (attr := simp)]
lemma directCochainComplexTotalToOuter_comp_directCochainComplexι :
    T.directCochainComplexTotalToOuter L ≫ (totalPair.obj T).directCochainComplexι L =
      (outerPair.obj T).directCochainComplexι L := by
  -- The ambient map of `totalToOuter.app T` is `𝟙 T.fst` only by definition
  -- (`TauCeti.TopTriple.totalToOuter_app_fst`), so the steps are chained by unification.
  dsimp only [directCochainComplexTotalToOuter]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (TopPair.directCochainComplexMap (totalToOuter.app T) L ≫ ·)
    (TopPair.directCochainComplexCoefficientMap_comp_directCochainComplexι ..)).trans ?_
  refine (TopPair.directCochainComplexMap_comp_directCochainComplexι_assoc ..).trans ?_
  refine (congrArg ((outerPair.obj T).directCochainComplexι L ≫ ·) ?_).trans (Category.comp_id _)
  exact (congrArg (· ≫ _) (cochainComplexPullback_id L)).trans <|
    (cochainComplexCoefficientMap_comp _ _).symm.trans <|
      (congrArg cochainComplexCoefficientMap ((pullbackIdIso T.fst).inv_hom_id_app L)).trans
        (cochainComplexCoefficientMap_id L)

instance mono_directCochainComplexTotalToOuter : Mono (T.directCochainComplexTotalToOuter L) :=
  mono_of_mono_fac (T.directCochainComplexTotalToOuter_comp_directCochainComplexι L)

/-- A cochain vanishing on `A` restricts to zero on `A`. -/
@[reassoc (attr := simp)]
lemma directCochainComplexTotalToOuter_comp_directCochainComplexMap_innerToTotal :
    T.directCochainComplexTotalToOuter L ≫
      TopPair.directCochainComplexMap (innerToTotal.app T) L = 0 := by
  rw [← cancel_mono ((innerPair.obj T).directCochainComplexι _), Category.assoc,
    TopPair.directCochainComplexMap_comp_directCochainComplexι,
    directCochainComplexTotalToOuter_comp_directCochainComplexι_assoc, zero_comp]
  exact (outerPair.obj T).directCochainComplexι_comp_cochainComplexPullback L

/-- The cochain sequence `C*(X, A; L) ⟶ C*(X, B; L) ⟶ C*(A, B; L|A)` of a triple `(X, A, B)`. -/
abbrev directCochainComplexShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _
    (T.directCochainComplexTotalToOuter_comp_directCochainComplexMap_innerToTotal L)

/-- A cochain of `(X, B)` restricting to zero on `A` vanishes on `A`. -/
private def isLimitDirectCochainComplexTotalToOuter :
    IsLimit (KernelFork.ofι _
      (T.directCochainComplexTotalToOuter_comp_directCochainComplexMap_innerToTotal L)) :=
  KernelFork.IsLimit.ofι' _ _ fun {W} φ hφ ↦
    let l := KernelFork.IsLimit.lift' ((outerPair.obj T).isLimitKernelForkDirectCochainComplexι L)
      (φ ≫ (totalPair.obj T).directCochainComplexι L) (by
        have h := φ ≫= TopPair.directCochainComplexMap_comp_directCochainComplexι
          (innerToTotal.app T) L
        rw [reassoc_of% hφ, zero_comp] at h
        rw [Category.assoc]
        exact h.symm)
    ⟨l.val, by
      rw [← cancel_mono ((totalPair.obj T).directCochainComplexι L), Category.assoc,
        directCochainComplexTotalToOuter_comp_directCochainComplexι]
      exact l.property⟩

/-- Restriction `C*(X, B; L) ⟶ C*(A, B; L|A)` is surjective in every degree: a cochain of `A`
vanishing on `B` extends to a cochain of `X`, which then vanishes on `B`. -/
instance epi_directCochainComplexMap_innerToTotal :
    Epi (TopPair.directCochainComplexMap (innerToTotal.app T) L) := by
  have : Mono T.outerMap := (TopCat.mono_iff_injective _).2 T.isEmbedding_outerMap.injective
  refine HomologicalComplex.epi_of_epi_f _ fun n ↦ (ModuleCat.epi_iff_surjective _).2 fun c ↦ ?_
  set c' := ((innerPair.obj T).directCochainComplexι ((outerPair.obj T).subspaceSystem L)).f n c
  obtain ⟨d, hd⟩ := cochainComplexPullback_f_surjective T.outerMap L n c'
  have hc' := ((innerPair.obj T).exists_directCochainComplexι_f_apply_eq_iff _ n c').1 ⟨c, rfl⟩
  obtain ⟨e, rfl⟩ := ((totalPair.obj T).exists_directCochainComplexι_f_apply_eq_iff L n d).2
    fun σ ↦ by
      have hσ : (TopCat.toSSet.map T.totalMap).app _ σ =
          (TopCat.toSSet.map T.outerMap).app _ ((TopCat.toSSet.map T.innerMap).app _ σ) := by
        rw [← T.innerMap_comp_outerMap, Functor.map_comp, NatTrans.comp_app,
          ConcreteCategory.comp_apply]
      have h := hc' σ
      rw [← hd, cochainComplexPullback_eval] at h
      generalize (TopCat.toSSet.map T.totalMap).app _ σ = τ at hσ ⊢
      subst hσ
      exact h
  refine ⟨e, ((ModuleCat.mono_iff_injective _).1 (Functor.map_mono
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) n)
      ((innerPair.obj T).directCochainComplexι ((outerPair.obj T).subspaceSystem L)))) ?_⟩
  exact (congrArg (fun g ↦ (g.f n).hom e)
    (TopPair.directCochainComplexMap_comp_directCochainComplexι (innerToTotal.app T) L)).trans hd

/-- The cochain sequence `0 ⟶ C*(X, A; L) ⟶ C*(X, B; L) ⟶ C*(A, B; L|A) ⟶ 0` of a triple is short
exact. -/
lemma shortExact_directCochainComplexShortComplex :
    (T.directCochainComplexShortComplex L).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (T.isLimitDirectCochainComplexTotalToOuter L)

section Coefficients

variable {L} {K : LocalCoefficientSystem.{u, v, max v w} R T.fst} (η : L ⟶ K)

/-- The inclusion `C*(X, A; L) ⟶ C*(X, B; L)` commutes with morphisms of local coefficient
systems. -/
@[reassoc]
lemma directCochainComplexTotalToOuter_naturality :
    (outerPair.obj T).directCochainComplexCoefficientMap η ≫ T.directCochainComplexTotalToOuter K =
      T.directCochainComplexTotalToOuter L ≫
        (totalPair.obj T).directCochainComplexCoefficientMap η := by
  rw [directCochainComplexTotalToOuter, directCochainComplexTotalToOuter,
    TopPair.directCochainComplexMap_naturality_assoc]
  refine (congrArg (TopPair.directCochainComplexMap (totalToOuter.app T) L ≫ ·) ?_).trans
    (Category.assoc _ _ _).symm
  have h := congrArg (totalPair.obj T).directCochainComplexCoefficientMap
    ((pullbackIdIso T.fst).hom.naturality η)
  rw [TopPair.directCochainComplexCoefficientMap_comp,
    TopPair.directCochainComplexCoefficientMap_comp] at h
  -- As above, the ambient map of `totalToOuter.app T` is `𝟙 T.fst` only by definition.
  exact h

/-- A morphism of local coefficient systems induces a morphism of the short exact cochain
sequences of a triple. -/
def directCochainComplexShortComplexCoefficientMap :
    T.directCochainComplexShortComplex L ⟶ T.directCochainComplexShortComplex K where
  τ₁ := (outerPair.obj T).directCochainComplexCoefficientMap η
  τ₂ := (totalPair.obj T).directCochainComplexCoefficientMap η
  τ₃ := (innerPair.obj T).directCochainComplexCoefficientMap
    ((LocalCoefficientSystem.pullback T.outerMap.hom).map η)
  comm₁₂ := T.directCochainComplexTotalToOuter_naturality η
  comm₂₃ := TopPair.directCochainComplexMap_naturality (innerToTotal.app T) L η

@[simp]
lemma directCochainComplexShortComplexCoefficientMap_τ₁ :
    (T.directCochainComplexShortComplexCoefficientMap η).τ₁ =
      (outerPair.obj T).directCochainComplexCoefficientMap η := (rfl)

@[simp]
lemma directCochainComplexShortComplexCoefficientMap_τ₂ :
    (T.directCochainComplexShortComplexCoefficientMap η).τ₂ =
      (totalPair.obj T).directCochainComplexCoefficientMap η := (rfl)

@[simp]
lemma directCochainComplexShortComplexCoefficientMap_τ₃ :
    (T.directCochainComplexShortComplexCoefficientMap η).τ₃ =
      (innerPair.obj T).directCochainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback T.outerMap.hom).map η) := (rfl)

end Coefficients

/-- The map `Hᵏ(X, A; L) ⟶ Hᵏ(X, B; L)` of a triple `(X, A, B)`. -/
abbrev directCohomologyTotalToOuter (k : ℕ) :
    (outerPair.obj T).directCohomology L k ⟶ (totalPair.obj T).directCohomology L k :=
  HomologicalComplex.homologyMap (T.directCochainComplexTotalToOuter L) k

/-- The map `Hᵏ(X, A; L) ⟶ Hᵏ(X, B; L)` is compatible with the maps to the cohomology of `X`. -/
@[reassoc (attr := simp)]
lemma directCohomologyTotalToOuter_comp_directCohomologyπ (k : ℕ) :
    T.directCohomologyTotalToOuter L k ≫ (totalPair.obj T).directCohomologyπ L k =
      (outerPair.obj T).directCohomologyπ L k := by
  rw [← HomologicalComplex.homologyMap_comp,
    directCochainComplexTotalToOuter_comp_directCochainComplexι]

/-- The map `Hᵏ(X, A; L) ⟶ Hᵏ(X, B; L)` commutes with morphisms of local coefficient systems. -/
@[reassoc]
lemma directCohomologyTotalToOuter_naturality_coefficient
    {K : LocalCoefficientSystem.{u, v, max v w} R T.fst} (η : L ⟶ K) (k : ℕ) :
    (outerPair.obj T).directCohomologyCoefficientMap η k ≫ T.directCohomologyTotalToOuter K k =
      T.directCohomologyTotalToOuter L k ≫
        (totalPair.obj T).directCohomologyCoefficientMap η k := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    directCochainComplexTotalToOuter_naturality]

/-- The map `H⁰(X, A; L) ⟶ H⁰(X, B; L)` is a monomorphism: the triple sequence starts with `0`. -/
instance mono_directCohomologyTotalToOuter_zero : Mono (T.directCohomologyTotalToOuter L 0) :=
  HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 fun i h ↦ by
    rw [ComplexShape.up_Rel] at h
    omega

/-- The connecting morphism `Hⁿ(A, B; L|A) ⟶ Hᵐ(X, A; L)` of the long exact sequence of a triple
`(X, A, B)`, where `n + 1 = m`. -/
def directCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    (innerPair.obj T).directCohomology ((outerPair.obj T).subspaceSystem L) n ⟶
      (outerPair.obj T).directCohomology L m :=
  (T.shortExact_directCochainComplexShortComplex L).δ n m (by simpa)

/-- The triple connecting morphism is the connecting morphism of its short exact cochain
sequence. -/
lemma directCohomologyδ_def (n m : ℕ) (h : n + 1 = m := by lia) :
    T.directCohomologyδ L n m h =
      (T.shortExact_directCochainComplexShortComplex L).δ n m (by simpa) := (rfl)

/-- The maps `Hⁿ(X, A; L) ⟶ Hⁿ(X, B; L) ⟶ Hⁿ(A, B; L|A)` of a triple compose to zero. -/
@[reassoc (attr := simp)]
lemma directCohomologyTotalToOuter_comp_directCohomologyMap_innerToTotal (n : ℕ) :
    T.directCohomologyTotalToOuter L n ≫
      TopPair.directCohomologyMap (innerToTotal.app T) L n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp,
    directCochainComplexTotalToOuter_comp_directCochainComplexMap_innerToTotal,
    HomologicalComplex.homologyMap_zero]

/-- The restriction `Hⁿ(X, B; L) ⟶ Hⁿ(A, B; L|A)` followed by the connecting morphism is zero. -/
@[simp]
lemma directCohomologyMap_innerToTotal_comp_directCohomologyδ (n m : ℕ)
    (h : n + 1 = m := by lia) :
    TopPair.directCohomologyMap (innerToTotal.app T) L n ≫ T.directCohomologyδ L n m h = 0 :=
  (T.shortExact_directCochainComplexShortComplex L).comp_δ n m (by simpa)

-- Stated by hand rather than with `reassoc`: the target of the restriction and the source of the
-- connecting morphism agree only up to unfolding the coefficient system on `A`, so `reassoc`
-- cannot reassociate the composite and would produce a left-associated lemma.
/-- The restriction `Hⁿ(X, B; L) ⟶ Hⁿ(A, B; L|A)` followed by the connecting morphism and any
further morphism is zero. -/
@[simp]
lemma directCohomologyMap_innerToTotal_comp_directCohomologyδ_assoc (n m : ℕ)
    (h : n + 1 = m := by lia) {Z : ModuleCat.{max v w} R}
    (g : (outerPair.obj T).directCohomology L m ⟶ Z) :
    TopPair.directCohomologyMap (innerToTotal.app T) L n ≫ T.directCohomologyδ L n m h ≫ g = 0 :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ g) (T.directCohomologyMap_innerToTotal_comp_directCohomologyδ L n m h)).trans
      zero_comp

/-- The connecting morphism followed by `Hᵐ(X, A; L) ⟶ Hᵐ(X, B; L)` is zero. -/
@[reassoc (attr := simp)]
lemma directCohomologyδ_comp_directCohomologyTotalToOuter (n m : ℕ) (h : n + 1 = m := by lia) :
    T.directCohomologyδ L n m h ≫ T.directCohomologyTotalToOuter L m = 0 :=
  (T.shortExact_directCochainComplexShortComplex L).δ_comp n m (by simpa)

/-- Exactness at `Hᵐ(X, A; L)`: `Hⁿ(A, B; L|A) ⟶ Hᵐ(X, A; L) ⟶ Hᵐ(X, B; L)` is exact for
`n + 1 = m`. -/
lemma directCohomology_exact_outer (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (T.directCohomologyδ_comp_directCohomologyTotalToOuter L n m h)).Exact :=
  (T.shortExact_directCochainComplexShortComplex L).homology_exact₁ n m (by simpa)

/-- Exactness at `Hⁿ(X, B; L)`: `Hⁿ(X, A; L) ⟶ Hⁿ(X, B; L) ⟶ Hⁿ(A, B; L|A)` is exact. -/
lemma directCohomology_exact_total (n : ℕ) :
    (ShortComplex.mk _ _
      (T.directCohomologyTotalToOuter_comp_directCohomologyMap_innerToTotal L n)).Exact :=
  (T.shortExact_directCochainComplexShortComplex L).homology_exact₂ n

/-- Exactness at `Hⁿ(A, B; L|A)`: `Hⁿ(X, B; L) ⟶ Hⁿ(A, B; L|A) ⟶ Hᵐ(X, A; L)` is exact for
`n + 1 = m`. -/
lemma directCohomology_exact_inner (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _
      (T.directCohomologyMap_innerToTotal_comp_directCohomologyδ L n m h)).Exact :=
  (T.shortExact_directCochainComplexShortComplex L).homology_exact₃ n m (by simpa)

/-- The morphism from the cochain sequence of a triple `(X, A, B)` to that of the pair `(X, A)`,
forgetting that the cochains vanish on `B`. -/
private def directCochainComplexShortComplexToOuterPair :
    T.directCochainComplexShortComplex L ⟶
      (outerPair.obj T).directCochainComplexShortComplex L where
  τ₁ := 𝟙 _
  τ₂ := (totalPair.obj T).directCochainComplexι L
  τ₃ := (innerPair.obj T).directCochainComplexι ((outerPair.obj T).subspaceSystem L)
  comm₁₂ := by
    simp only [Category.id_comp]
    exact (T.directCochainComplexTotalToOuter_comp_directCochainComplexι L).symm
  comm₂₃ := (TopPair.directCochainComplexMap_comp_directCochainComplexι (innerToTotal.app T) L).symm

/-- **The triple connecting morphism through the pair connecting morphism.** The connecting
morphism `Hⁿ(A, B; L|A) ⟶ Hᵐ(X, A; L)` of a triple `(X, A, B)` is the map
`Hⁿ(A, B; L|A) ⟶ Hⁿ(A; L|A)` followed by the connecting morphism of the pair `(X, A)`. -/
@[reassoc]
lemma directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ (n m : ℕ)
    (h : n + 1 = m := by lia) :
    T.directCohomologyδ L n m h =
      (innerPair.obj T).directCohomologyπ ((outerPair.obj T).subspaceSystem L) n ≫
        (outerPair.obj T).directCohomologyδ L n m h := by
  have key := HomologicalComplex.HomologySequence.δ_naturality
    (T.directCochainComplexShortComplexToOuterPair L)
    (T.shortExact_directCochainComplexShortComplex L)
    ((outerPair.obj T).shortExact_directCochainComplexShortComplex L) n m (by simpa)
  simp only [directCochainComplexShortComplexToOuterPair, HomologicalComplex.homologyMap_id,
    Category.comp_id] at key
  exact key

/-- The triple connecting morphism is natural in the local coefficient system. -/
@[reassoc]
lemma directCohomologyδ_naturality_coefficient
    {K : LocalCoefficientSystem.{u, v, max v w} R T.fst} (η : L ⟶ K)
    (n m : ℕ) (h : n + 1 = m := by lia) :
    T.directCohomologyδ L n m h ≫ (outerPair.obj T).directCohomologyCoefficientMap η m =
      (innerPair.obj T).directCohomologyCoefficientMap
          ((LocalCoefficientSystem.pullback T.outerMap.hom).map η) n ≫
        T.directCohomologyδ K n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (T.directCochainComplexShortComplexCoefficientMap η)
    (T.shortExact_directCochainComplexShortComplex L)
    (T.shortExact_directCochainComplexShortComplex K) n m (by simpa)

/-- The triple connecting morphism is an isomorphism when the two adjacent relative groups of the
total pair `(X, B)` vanish. -/
theorem isIso_directCohomologyδ_of_isZero (n m : ℕ)
    (hn : IsZero ((totalPair.obj T).directCohomology L n))
    (hm : IsZero ((totalPair.obj T).directCohomology L m)) (h : n + 1 = m := by lia) :
    IsIso (T.directCohomologyδ L n m h) :=
  (T.shortExact_directCochainComplexShortComplex L).isIso_δ n m (by simpa) hn hm

/-- The restriction `Hⁿ(X, B; L) ⟶ Hⁿ(A, B; L|A)` is an isomorphism when the outer pair `(X, A)`
has vanishing cohomology in degrees `n` and `n + 1`. -/
theorem isIso_directCohomologyMap_innerToTotal_of_isZero (n : ℕ)
    (hn : IsZero ((outerPair.obj T).directCohomology L n))
    (hn₁ : IsZero ((outerPair.obj T).directCohomology L (n + 1))) :
    IsIso (TopPair.directCohomologyMap (innerToTotal.app T) L n) := by
  have : Mono (TopPair.directCohomologyMap (innerToTotal.app T) L n) :=
    (T.directCohomology_exact_total L n).mono_g (hn.eq_of_src _ _)
  have : Epi (TopPair.directCohomologyMap (innerToTotal.app T) L n) :=
    (T.directCohomology_exact_inner L n (n + 1)).epi_f (hn₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The map `Hᵏ(X, A; L) ⟶ Hᵏ(X, B; L)` is an isomorphism when the inner relative groups
`Hᵏ(A, B; L|A)` and, for `k > 0`, `Hᵏ⁻¹(A, B; L|A)` vanish. -/
theorem isIso_directCohomologyTotalToOuter_of_isZero (k : ℕ)
    (hk : IsZero ((innerPair.obj T).directCohomology ((outerPair.obj T).subspaceSystem L) k))
    (hk' : ∀ m, m + 1 = k →
      IsZero ((innerPair.obj T).directCohomology ((outerPair.obj T).subspaceSystem L) m)) :
    IsIso (T.directCohomologyTotalToOuter L k) := by
  have : Epi (T.directCohomologyTotalToOuter L k) :=
    (T.directCohomology_exact_total L k).epi_f (hk.eq_of_tgt _ _)
  have : Mono (T.directCohomologyTotalToOuter L k) := by
    cases k with
    | zero => infer_instance
    | succ m =>
      exact (T.directCohomology_exact_outer L m (m + 1)).mono_g ((hk' m rfl).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

end TauCeti.TopTriple
