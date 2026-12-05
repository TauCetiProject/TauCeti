/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import TauCeti.Algebra.Homology.LinearHomComplex.Cohomology

/-!
# K-injective cochain complexes: closure properties and Hom-complex criteria

A cochain complex `L` in an abelian category is K-injective (Mathlib's
`CochainComplex.IsKInjective`) if every morphism from an acyclic complex to `L` is null-homotopic.
This file proves that contractible complexes are K-injective
(`CochainComplex.isKInjective_of_homotopy_id_zero`), that a right adjoint whose left adjoint is
exact preserves K-injective complexes (`CochainComplex.isKInjective_map_of_adjunction`), and
closure properties of this class:

* zero complexes, mapping cones and mapping cocones of maps between K-injective complexes
  are K-injective (`CochainComplex.isKInjective_of_isZero`, `CochainComplex.isKInjective_zero`,
  `CochainComplex.isKInjective_mappingCone`, `CochainComplex.isKInjective_mappingCocone`);

* a product of K-injective complexes is K-injective (`CochainComplex.isKInjective_of_isLimit_fan`);
* in a degreewise split short exact sequence `0 → X₁ → X₂ → X₃ → 0` of cochain complexes with
  `X₂` and `X₃` K-injective, the complex `X₁` is K-injective
  (`CochainComplex.isKInjective_X₁_of_degreewiseSplit`).

The cone and degreewise split sequence statements hold because K-injective complexes form the
right orthogonal of the acyclic complexes in the homotopy category, a triangulated subcategory,
and a degreewise split short exact sequence gives a distinguished triangle there. Together these
properties show that the limit of a tower of K-injective complexes with degreewise split
surjective transitions is K-injective, which is the step of Spaltenstein's construction of
K-injective replacements of unbounded complexes.

K-injectivity is also equivalent to acyclicity of the Hom complex from every acyclic complex,
for both the additive and linear Hom complexes. This identifies Mathlib's null-homotopy
definition with the condition on mapping complexes used to compute derived Hom. These criteria
assume no boundedness, injectivity of individual terms, or existence of resolutions. Their proofs
use Mathlib's cohomology-class description of Hom-complex cohomology and its all-degree
coboundary criterion for K-injective targets.

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154,
  Definition 1.1.
* Stacks Project, *Derived Categories*, the section on K-injective complexes.
* Joël Riou's `CochainComplex.IsKInjective`, `IsKInjective.eq_δ_of_cocycle`,
  `HomComplex.homologyAddEquiv`, `CochainComplex.isKInjective_iff_rightOrthogonal`, and
  `HomotopyCategory.mappingCone_triangleh_distinguished` in Mathlib.
-/

public section

namespace CochainComplex

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- A contractible cochain complex, one whose identity is null-homotopic, is K-injective. -/
theorem isKInjective_of_homotopy_id_zero {L : CochainComplex C ℤ} (h : Homotopy (𝟙 L) 0) :
    L.IsKInjective where
  nonempty_homotopy_zero f _ :=
    ⟨(Homotopy.ofEq (Category.comp_id f).symm).trans ((h.compLeft f).trans (.ofEq (by simp)))⟩

/-- A zero complex is K-injective. -/
theorem isKInjective_of_isZero {L : CochainComplex C ℤ} (hL : IsZero L) : L.IsKInjective :=
  isKInjective_of_homotopy_id_zero (.ofEq (hL.eq_of_src _ _))

open ZeroObject in
/-- The chosen zero complex is K-injective. -/
instance isKInjective_zero : (0 : CochainComplex C ℤ).IsKInjective :=
  isKInjective_of_isZero (isZero_zero _)

/-- The mapping cone of a map between K-injective complexes is K-injective. -/
instance isKInjective_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [K.IsKInjective] [L.IsKInjective] : (mappingCone f).IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
    (IsKInjective.rightOrthogonal K) (IsKInjective.rightOrthogonal L)

/-- The mapping cocone of a map between K-injective complexes is K-injective. -/
instance isKInjective_mappingCocone {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [K.IsKInjective] [L.IsKInjective] : (mappingCocone f).IsKInjective :=
  -- Mathlib defines `mappingCocone f` as `(mappingCone f)⟦(-1 : ℤ)⟧`, and shifts preserve
  -- K-injectivity.
  inferInstanceAs ((mappingCone f)⟦(-1 : ℤ)⟧).IsKInjective

/-- **Products of K-injective complexes are K-injective.** If `c` is a product of a family of
K-injective cochain complexes, then its cone point is K-injective. -/
theorem isKInjective_of_isLimit_fan {J : Type*}
    {X : J → CochainComplex C ℤ} {c : Fan X} (hc : IsLimit c) [∀ j, (X j).IsKInjective] :
    c.pt.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    -- Each component `f ≫ c.proj j` is null-homotopic, and the homotopies are assembled degreewise
    -- using that every term of `c.pt` is the product of the corresponding terms of the `X j`.
    let h (j : J) : Homotopy (f ≫ c.proj j) 0 := IsKInjective.homotopyZero _ hK
    -- the evaluation functors preserve the limit, as each `eval q ⋙ coyoneda.obj (op Y)` is
    -- corepresentable and the coyoneda functors preserve limits
    let hc' (q : ℤ) : IsLimit ((HomologicalComplex.eval C _ q).mapCone c) :=
      coyonedaJointlyReflectsLimits _ _ fun ⟨Y⟩ ↦
        isLimitOfPreserves (HomologicalComplex.eval C _ q ⋙ coyoneda.obj ⟨Y⟩) hc
    let hom (p q : ℤ) : K.X p ⟶ c.pt.X q :=
      (hc' q).lift ⟨K.X p, Discrete.natTrans fun j ↦ (h j.as).hom p q⟩
    have hom_proj (p q : ℤ) (j : J) : hom p q ≫ (c.π.app ⟨j⟩).f q = (h j).hom p q :=
      (hc' q).fac _ ⟨j⟩
    refine ⟨{ hom := hom, zero := fun p q hpq ↦ ?_, comm := fun p ↦ ?_ }⟩
    · refine (hc' q).hom_ext fun ⟨j⟩ ↦ ?_
      simpa [hom_proj] using (h j).zero p q hpq
    · refine (hc' p).hom_ext fun ⟨j⟩ ↦ ?_
      have hj := (h j).comm p
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero] at hj
      have hfun : (fun a b ↦ hom a b ≫ (c.π.app ⟨j⟩).f b) = (h j).hom := by
        funext a b
        exact hom_proj a b j
      simp only [Functor.mapCone_π_app, HomologicalComplex.eval_map, HomologicalComplex.zero_f,
        add_zero, Preadditive.add_comp]
      rw [← dNext_comp_right, ← prevD_comp_right, hfun]
      exact hj

/-- **K-injectivity of the first term of a degreewise split sequence.** In a short complex
`X₁ → X₂ → X₃` of cochain complexes that is split short exact in every degree, if `X₂` and `X₃`
are K-injective, then so is `X₁`. -/
theorem isKInjective_X₁_of_degreewiseSplit (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C _ n)).Splitting)
    [S.X₂.IsKInjective] [S.X₃.IsKInjective] : S.X₁.IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ObjectProperty.ext_of_isTriangulatedClosed₁ _ _
    (trianglehOfDegreewiseSplit_distinguished S σ) (IsKInjective.rightOrthogonal S.X₂)
    (IsKInjective.rightOrthogonal S.X₃)

/-- **Right adjoints with exact left adjoints preserve K-injectivity**: if `G : C ⥤ D` is right
adjoint to a functor `L` preserving finite limits, then `G` applied termwise to a K-injective
complex gives a K-injective complex. A morphism `K ⟶ G(I)` from an acyclic complex corresponds
termwise to a morphism `L(K) ⟶ I`, and `L(K)` is acyclic because `L` is exact. -/
theorem isKInjective_map_of_adjunction {D : Type*} [Category* D] [Abelian D] {G : C ⥤ D}
    {L : D ⥤ C} (adj : L ⊣ G) [G.PreservesZeroMorphisms] [PreservesFiniteLimits L]
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsKInjective ((G.mapHomologicalComplex (.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} f hK := by
    have : L.Additive := L.additive_of_preserves_binary_products
    have := adj.rightAdjoint_preservesLimits
    have : G.Additive := G.additive_of_preserves_binary_products
    have : PreservesFiniteColimits L := by
      have := adj.leftAdjoint_preservesColimits
      exact PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} L
    have hLK : ((L.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := fun j ↦ by
      have h := hK j
      rw [HomologicalComplex.exactAt_iff' _ (j - 1) j (j + 1) (by simp) (by simp)] at h ⊢
      exact h.map L
    -- The transpose `L(K) ⟶ I` of `f` and the unit `K ⟶ G(L(K))` of the adjunction.
    let f' : (L.mapHomologicalComplex (.up ℤ)).obj K ⟶ I :=
      { f n := (adj.homEquiv _ _).symm (f.f n)
        comm' i j _ := by
          dsimp
          rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm,
            ← HomologicalComplex.Hom.comm]
          rfl }
    let u : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj ((L.mapHomologicalComplex (.up ℤ)).obj K) :=
      { f n := adj.unit.app (K.X n)
        comm' i j _ := by simp }
    have hf : f = u ≫ (G.mapHomologicalComplex (.up ℤ)).map f' := by
      ext n
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, u, f']
      rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
    exact ⟨(Homotopy.ofEq hf).trans ((((G.mapHomotopy (IsKInjective.homotopyZero f' hLK)).compLeft
      u)).trans (.ofEq (by simp)))⟩

end CochainComplex

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe v u w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ}

/-- The Hom complex from an acyclic complex to a K-injective complex is acyclic in every
integer degree. -/
theorem acyclic_homComplex_of_isKInjective [L.IsKInjective] (hK : K.Acyclic) :
    (HomComplex K L).Acyclic := by
  intro n
  rw [exactAt_homComplex_iff_subsingleton_cohomologyClass]
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨z, rfl⟩ := x.mk_surjective
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff z (n - 1) (by simp)]
  exact IsKInjective.eq_δ_of_cocycle z hK (n - 1) (by simp)

/-- K-injectivity can be tested by acyclicity of Hom complexes, not only by homotopy classes
of degree-zero maps. -/
theorem isKInjective_iff_acyclic_homComplex :
    L.IsKInjective ↔ ∀ K : CochainComplex C ℤ, K.Acyclic → (HomComplex K L).Acyclic := by
  refine ⟨fun _ K hK ↦ acyclic_homComplex_of_isKInjective hK,
    fun hL ↦ ⟨fun {K} f hK ↦ ?_⟩⟩
  have : Subsingleton (CohomologyClass K L 0) :=
    (exactAt_homComplex_iff_subsingleton_cohomologyClass 0).mp (hL K hK 0)
  have hz : CohomologyClass.mk (Cocycle.ofHom f) = 0 := Subsingleton.elim _ _
  rw [CohomologyClass.mk_eq_zero_iff,
    mem_coboundaries_iff (Cocycle.ofHom f) (-1) (by simp)] at hz
  obtain ⟨α, hα⟩ := hz
  exact ⟨(Cochain.equivHomotopy f 0).symm ⟨α, by simpa using hα.symm⟩⟩

variable (R : Type w) [Ring R] [Linear R C]

/-- The `R`-linear Hom complex from an acyclic complex to a K-injective complex is
acyclic, without any commutativity assumption on the scalar ring. -/
theorem acyclic_linearHomComplex_of_isKInjective [L.IsKInjective] (hK : K.Acyclic) :
    (CochainComplex.linearHomComplex R K L).Acyclic :=
  (acyclic_linearHomComplex_iff R).mpr (acyclic_homComplex_of_isKInjective hK)

/-- The linear Hom-complex criterion for K-injectivity agrees with Mathlib's
null-homotopy definition. -/
theorem isKInjective_iff_acyclic_linearHomComplex :
    L.IsKInjective ↔ ∀ K : CochainComplex C ℤ, K.Acyclic →
      (CochainComplex.linearHomComplex R K L).Acyclic := by
  simp only [acyclic_linearHomComplex_iff, isKInjective_iff_acyclic_homComplex]

end TauCeti
