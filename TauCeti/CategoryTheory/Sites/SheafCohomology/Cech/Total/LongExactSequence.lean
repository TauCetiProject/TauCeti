/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import TauCeti.Algebra.Homology.TotalComplex.ShortExact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit

/-!
# The long exact coefficient sequence of Čech hypercohomology

A sequence of presheaves of integer-graded complexes whose total Čech complexes are short exact
on every chosen family gives a long exact sequence of Čech hypercohomology, for any system of
families with exact colimits:
`⋯ ⟶ Hⁿ(P₂) ⟶ Hⁿ(P₃) ⟶ Hⁿ⁺¹(P₁) ⟶ Hⁿ⁺¹(P₂) ⟶ ⋯`, in every integer degree.

The connecting map `cechHypercohomologyδ` is induced by the native connecting maps of the
fixed-family total complexes. `cechHypercohomologyι_app_δ` identifies it on every structure map,
and `cechHypercohomologyδ_naturality` gives naturality in coefficient sequences. The three
exactness lemmas describe all positions in the long exact sequence.

The hypothesis is supplied by `shortExact_map_cechTotalComplexFunctor` for a sequence of presheaves
of complexes which is short exact at the finite products of members, when the coefficient category
has exact products of the Čech shapes and exact coproducts indexed by types in `Type`, as categories
of modules do. For an objectwise short exact sequence `hS : S.ShortExact`, use
`fun j ↦ shortExact_map_cechTotalComplexFunctor _ S fun _ _ ↦ hS.map_of_exact _` throughout the
API below. In particular this applies to the point-neighborhood cover system
`TauCeti.Topology.cechHypercohomology` and objectwise short exact sequences of presheaves of
complexes of modules on any topological space, such as the objectwise mapping-cone sequences
`0 ⟶ Q ⟶ cone(α) ⟶ P[1] ⟶ 0` and the sequences of stupid truncations, which are split in each
degree. A short exact sequence of complexes of sheaves need not be exact on sections.

The construction follows the ordinary long exact Čech sequence
`TauCeti.CategoryTheory.cechCohomologyδ`, with total complexes in place of Čech complexes. It uses
Mathlib's `HomologicalComplex.HomologySequence` and exactness of colimits; there is no choice of
cocycle lifts in the cover colimit.

## Main definitions

* `TauCeti.CategoryTheory.cechHypercohomologyδ`: the connecting map from degree `n₀`
  hypercohomology of `P₃` to degree `n₁` hypercohomology of `P₁`, for `n₀ + 1 = n₁`.
* `TauCeti.CategoryTheory.cokernelCechTotalComplexIso`: the total Čech complex of the cokernel of
  a monomorphism of presheaves of complexes is the cokernel of the total Čech complexes.

## Main results

* `TauCeti.CategoryTheory.shortExact_map_cechTotalComplexFunctor`: total Čech complexes of a
  sequence of presheaves of complexes which is short exact at the finite products of members.
* `TauCeti.CategoryTheory.shortExact_cokernelSequence_map_cechTotalComplexFunctor`: total Čech
  complexes of the cokernel sequence of a monomorphism of presheaves of complexes.
* `TauCeti.CategoryTheory.cechHypercohomology_exact₁`,
  `TauCeti.CategoryTheory.cechHypercohomology_exact₂` and
  `TauCeti.CategoryTheory.cechHypercohomology_exact₃`: exactness of the long exact sequence.
* `TauCeti.CategoryTheory.isIso_cechHypercohomology_map_g_of_isZero` and
  `TauCeti.CategoryTheory.isIso_cechHypercohomology_map_f_of_isZero`: a coefficient with zero
  hypercohomology in every degree does not change the hypercohomology of the other two.
* `TauCeti.CategoryTheory.isIso_cechHypercohomologyδ_of_isZero`: if the middle coefficient has zero
  hypercohomology in every degree, the connecting maps are isomorphisms.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25 (total Čech complexes of complexes of
  presheaves) and §20.15 (tag 09UY, the cover colimit).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v v' u u'

namespace TauCeti.CategoryTheory

section ShortExact

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A]
  [HasCoproducts.{0} A] [AB4OfSize.{0} A]
  {ι : Type w} (U : ι → C) [∀ n : ℕ, HasExactLimitsOfShape (Discrete (Fin (n + 1) → ι)) A]

/-- **Total Čech complexes of a coefficient sequence that is short exact on the members.** If a
sequence of presheaves of complexes becomes short exact after evaluation at every finite product
`U (a 0) × ⋯ × U (a n)` of members of the family `U`, then its sequence of total Čech complexes
for `U` is short exact. This needs exact products of the Čech shapes, for the Čech complexes of
each internal degree, and exact countable coproducts, for the antidiagonals of the totals. -/
theorem shortExact_map_cechTotalComplexFunctor (S : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ))
    (hS : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      (S.map ((evaluation Cᵒᵖ _).obj (op (∏ᶜ fun j ↦ U (a j))))).ShortExact) :
    (S.map (cechTotalComplexFunctor U)).ShortExact := by
  -- in internal degree `q`, the Čech complexes are those of the degree `q` terms
  have hrow (q : ℤ) : ((S.map (cechComplexFunctor U)).map
      ((HomologicalComplex.eval A (ComplexShape.up ℤ) q).mapHomologicalComplex _)).ShortExact :=
    ShortComplex.shortExact_of_iso
      (S.mapNatIso (cechComplexFunctorMapIso U (HomologicalComplex.eval A _ q))).symm
      (shortExact_map_cechComplexFunctor U
        (S.map ((Functor.whiskeringRight Cᵒᵖ _ _).obj (HomologicalComplex.eval A _ q)))
        fun n a ↦ (hS n a).map_of_exact (HomologicalComplex.eval A _ q))
  refine HomologicalComplex₂.totalShortComplex_shortExact_of_hasExactColimitsOfShape
    (ComplexShape.up ℤ)
    (S.map (cechComplexFunctor U ⋙ ComplexShape.embeddingUpNat.extendFunctor _)) fun p q ↦ ?_
  by_cases hp : ∃ m : ℕ, (m : ℤ) = p
  · obtain ⟨m, hm⟩ := hp
    -- a nonnegative Čech degree is a term of the Čech complex of the degree `q` terms
    exact ShortComplex.shortExact_of_iso
      (S.mapNatIso (Functor.isoWhiskerLeft (cechComplexFunctor U)
        (Functor.isoWhiskerRight
          (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso _ hm)
          (HomologicalComplex.eval A _ q)))).symm
      ((hrow q).map_of_exact (HomologicalComplex.eval A _ m))
  · -- a negative Čech degree carries the zero short complex
    have hzero (P : Cᵒᵖ ⥤ CochainComplex A ℤ) :
        IsZero (((((cechComplexFunctor U).obj P).extend ComplexShape.embeddingUpNat).X p).X q) :=
      (HomologicalComplex.eval A _ q).map_isZero
        (((cechComplexFunctor U).obj P).isZero_extend_X _ p fun m hm ↦ hp ⟨m, hm⟩)
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ (hzero S.X₂)
        mono_f := ⟨fun _ _ _ ↦ (hzero S.X₁).eq_of_tgt _ _⟩
        epi_g := ⟨fun _ _ _ ↦ (hzero S.X₃).eq_of_src _ _⟩ }

/-- The total Čech complexes of the cokernel sequence `P ⟶ Q ⟶ Q/P` of a monomorphism of
presheaves of complexes are short exact. -/
lemma shortExact_cokernelSequence_map_cechTotalComplexFunctor
    {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    ((ShortComplex.cokernelSequence α).map (cechTotalComplexFunctor U)).ShortExact :=
  shortExact_map_cechTotalComplexFunctor U _ fun _ _ ↦
    (TauCeti.cokernelSequence_shortExact α).map_of_exact _

/-- The total Čech complexes of the sequence `Q/P ⟶ R/P ⟶ R/Q` of a composable pair
`P ⟶ Q ⟶ R` of presheaves of complexes are short exact when `Q ⟶ R` is a monomorphism. For the
consecutive pieces of a filtration, this is the sequence of graded pieces whose connecting map is
the first differential of its spectral sequence. -/
lemma shortExact_cokernelCompSequence_map_cechTotalComplexFunctor
    {P Q R : Cᵒᵖ ⥤ CochainComplex A ℤ} (a : P ⟶ Q) (b : Q ⟶ R) [Mono b] :
    ((TauCeti.cokernelCompSequence a b).map (cechTotalComplexFunctor U)).ShortExact :=
  shortExact_map_cechTotalComplexFunctor U _ fun _ _ ↦
    (TauCeti.cokernelCompSequence_shortExact a b).map_of_exact _

/-- Total Čech complexes preserve monomorphisms of presheaves of complexes. -/
instance mono_cechTotalComplexFunctor_map {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    Mono ((cechTotalComplexFunctor U).map α) :=
  (shortExact_cokernelSequence_map_cechTotalComplexFunctor U α).mono_f

/-- The total Čech complex of the cokernel of a monomorphism of presheaves of complexes is the
cokernel of its total Čech complexes: the cokernel sequence stays short exact. -/
def cokernelCechTotalComplexIso {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    cokernel ((cechTotalComplexFunctor U).map α) ≅ (cechTotalComplexFunctor U).obj (cokernel α) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso
    (shortExact_cokernelSequence_map_cechTotalComplexFunctor U α).gIsCokernel

/-- The comparison `cokernelCechTotalComplexIso` is induced by the total Čech complex of the
projection onto the cokernel. -/
@[reassoc (attr := simp)]
lemma π_cokernelCechTotalComplexIso_hom {P Q : Cᵒᵖ ⥤ CochainComplex A ℤ} (α : P ⟶ Q) [Mono α] :
    cokernel.π _ ≫ (cokernelCechTotalComplexIso U α).hom =
      (cechTotalComplexFunctor U).map (cokernel.π α) :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one

variable {T : C} (hT : IsTerminal T)

/-- **Two out of three for total Čech augmentations: the middle term.** If a sequence of presheaves
of complexes is short exact at the terminal object and at every finite product of members of `U`,
and the augmentations of the total Čech complexes of its outer terms are quasi-isomorphisms, then
so is the augmentation for its middle term. -/
theorem quasiIso_cechTotalComplexAugmentation_X₂_of_shortExact
    (S : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ))
    (hST : (S.map ((evaluation Cᵒᵖ _).obj (op T))).ShortExact)
    (hSU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      (S.map ((evaluation Cᵒᵖ _).obj (op (∏ᶜ fun j ↦ U (a j))))).ShortExact)
    (h₁ : QuasiIso (cechTotalComplexAugmentation U hT S.X₁))
    (h₃ : QuasiIso (cechTotalComplexAugmentation U hT S.X₃)) :
    QuasiIso (cechTotalComplexAugmentation U hT S.X₂) := by
  have := HomologicalComplex.HomologySequence.quasiIso_τ₂
    (S.mapNatTrans (cechTotalComplexAugmentationNatTrans U hT)) hST
    (shortExact_map_cechTotalComplexFunctor U S hSU)
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₂,
    ShortComplex.mapNatTrans_τ₃, cechTotalComplexAugmentationNatTrans_app] at this
  exact this h₁ h₃

/-- **Two out of three for total Čech augmentations: the right term.** If a sequence of presheaves
of complexes is short exact at the terminal object and at every finite product of members of `U`,
and the augmentations of the total Čech complexes of its left and middle terms are
quasi-isomorphisms, then so is the augmentation for its right term. -/
theorem quasiIso_cechTotalComplexAugmentation_X₃_of_shortExact
    (S : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ))
    (hST : (S.map ((evaluation Cᵒᵖ _).obj (op T))).ShortExact)
    (hSU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      (S.map ((evaluation Cᵒᵖ _).obj (op (∏ᶜ fun j ↦ U (a j))))).ShortExact)
    (h₁ : QuasiIso (cechTotalComplexAugmentation U hT S.X₁))
    (h₂ : QuasiIso (cechTotalComplexAugmentation U hT S.X₂)) :
    QuasiIso (cechTotalComplexAugmentation U hT S.X₃) := by
  have := HomologicalComplex.HomologySequence.quasiIso_τ₃
    (S.mapNatTrans (cechTotalComplexAugmentationNatTrans U hT)) hST
    (shortExact_map_cechTotalComplexFunctor U S hSU)
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₂,
    ShortComplex.mapNatTrans_τ₃, cechTotalComplexAugmentationNatTrans_app] at this
  exact this h₁ h₂

end ShortExact

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A] [HasCoproducts.{0} A]
  {J : Type t} [Preorder J] (E : J → FormalCoproduct.{w} C)
  (hE : ∀ ⦃i j : J⦄, i ≤ j → Nonempty (E j ⟶ E i))
  {S : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ)}
  (hS : ∀ j, (S.map (cechTotalComplexFunctor (E j).obj)).ShortExact)

omit hE in
/-- A raw refinement maps the sequence of total Čech complexes of the coarser family to that of
the finer family. -/
private def cechTotalRefinementShortComplexHom {U V : FormalCoproduct.{w} C} (φ : V ⟶ U) :
    S.map (cechTotalComplexFunctor U.obj) ⟶ S.map (cechTotalComplexFunctor V.obj) where
  τ₁ := cechTotalComplexMap S.X₁ φ
  τ₂ := cechTotalComplexMap S.X₂ φ
  τ₃ := cechTotalComplexMap S.X₃ φ
  comm₁₂ := (cechTotalComplexMap_naturality S.X₁ S.f φ).symm
  comm₂₃ := (cechTotalComplexMap_naturality S.X₂ S.g φ).symm

/-- The fixed-family connecting maps form a morphism of diagrams on the refinement preorder. -/
private def cechHypercohomologyδDiagram (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (cechHypercohomologyDiagram A E hE n₀).flip.obj S.X₃ ⟶
      (cechHypercohomologyDiagram A E hE n₁).flip.obj S.X₁ where
  app j := (hS j).δ n₀ n₁ h
  naturality {i j} f := by
    dsimp only [Functor.flip_obj_map]
    rw [cechHypercohomologyDiagram_map A E hE n₀ f (hE (leOfHom f)).some,
      cechHypercohomologyDiagram_map A E hE n₁ f (hE (leOfHom f)).some,
      cechTotalComplexHomologyMap_app, cechTotalComplexHomologyMap_app]
    exact (HomologicalComplex.HomologySequence.δ_naturality
      (cechTotalRefinementShortComplexHom (hE (leOfHom f)).some)
      (hS i) (hS j) n₀ n₁ h).symm

/-- On the diagrams, the right map is followed by the fixed-family connecting maps with zero
composite. -/
private lemma cechHypercohomologyDiagram_map_g_comp_δDiagram (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (cechHypercohomologyDiagram A E hE n₀).flip.map S.g ≫
      cechHypercohomologyδDiagram E hE hS n₀ n₁ h = 0 := by
  ext j
  exact (hS j).comp_δ n₀ n₁ h

/-- On the diagrams, the fixed-family connecting maps are followed by the left map with zero
composite. -/
private lemma cechHypercohomologyδDiagram_comp_map_f (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    cechHypercohomologyδDiagram E hE hS n₀ n₁ h ≫
      (cechHypercohomologyDiagram A E hE n₁).flip.map S.f = 0 := by
  ext j
  exact (hS j).δ_comp n₀ n₁ h

variable [HasColimitsOfShape J A]

/-- The connecting map for a sequence of presheaves of complexes whose total Čech complexes on the
chosen families are short exact. On each family it is induced by the native connecting map of
complexes. -/
def cechHypercohomologyδ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (cechHypercohomology A E hE n₀).obj S.X₃ ⟶ (cechHypercohomology A E hE n₁).obj S.X₁ :=
  colim.map (cechHypercohomologyδDiagram E hE hS n₀ n₁ h)

/-- The connecting map agrees with the fixed-family connecting map on every structure map. -/
@[reassoc (attr := simp)]
theorem cechHypercohomologyι_app_δ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (j : J) :
    (cechHypercohomologyι E hE n₀ j).app S.X₃ ≫ cechHypercohomologyδ E hE hS n₀ n₁ h =
      (hS j).δ n₀ n₁ h ≫ (cechHypercohomologyι E hE n₁ j).app S.X₁ := by
  rw [cechHypercohomologyι_app, cechHypercohomologyι_app, cechHypercohomologyδ]
  exact colimit.ι_map (cechHypercohomologyδDiagram E hE hS n₀ n₁ h) j

/-- Connecting maps are natural in coefficient sequences whose total Čech complexes on the chosen
families are short exact. -/
@[reassoc]
theorem cechHypercohomologyδ_naturality {T : ShortComplex (Cᵒᵖ ⥤ CochainComplex A ℤ)}
    (hT : ∀ j, (T.map (cechTotalComplexFunctor (E j).obj)).ShortExact)
    (φ : S ⟶ T) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    cechHypercohomologyδ E hE hS n₀ n₁ h ≫ (cechHypercohomology A E hE n₁).map φ.τ₁ =
      (cechHypercohomology A E hE n₀).map φ.τ₃ ≫ cechHypercohomologyδ E hE hT n₀ n₁ h := by
  have hφ : cechHypercohomologyδDiagram E hE hS n₀ n₁ h ≫
      (cechHypercohomologyDiagram A E hE n₁).flip.map φ.τ₁ =
        (cechHypercohomologyDiagram A E hE n₀).flip.map φ.τ₃ ≫
          cechHypercohomologyδDiagram E hE hT n₀ n₁ h := by
    ext j
    exact HomologicalComplex.HomologySequence.δ_naturality
      ((cechTotalComplexFunctor (E j).obj).mapShortComplex.map φ) (hS j) (hT j) n₀ n₁ h
  rw [cechHypercohomology_map, cechHypercohomology_map, cechHypercohomologyδ,
    cechHypercohomologyδ]
  exact (colim.map_comp _ _).symm.trans ((congrArg colim.map hφ).trans (colim.map_comp _ _))

/-- Two successive arrows at the source of the connecting map compose to zero. -/
@[reassoc (attr := simp)]
theorem cechHypercohomology_comp_δ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (cechHypercohomology A E hE n₀).map S.g ≫ cechHypercohomologyδ E hE hS n₀ n₁ h = 0 := by
  rw [cechHypercohomology_map, cechHypercohomologyδ]
  exact (colim.map_comp _ _).symm.trans ((congrArg colim.map
    (cechHypercohomologyDiagram_map_g_comp_δDiagram E hE hS n₀ n₁ h)).trans (colim.map_zero _ _))

/-- Two successive arrows at the target of the connecting map compose to zero. -/
@[reassoc (attr := simp)]
theorem cechHypercohomologyδ_comp (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    cechHypercohomologyδ E hE hS n₀ n₁ h ≫ (cechHypercohomology A E hE n₁).map S.f = 0 := by
  rw [cechHypercohomology_map, cechHypercohomologyδ]
  exact (colim.map_comp _ _).symm.trans ((congrArg colim.map
    (cechHypercohomologyδDiagram_comp_map_f E hE hS n₀ n₁ h)).trans (colim.map_zero _ _))

variable [HasExactColimitsOfShape J A]

include hS in
/-- Exactness at the middle coefficient in every degree. -/
theorem cechHypercohomology_exact₂ (n : ℤ) : (S.map (cechHypercohomology A E hE n)).Exact := by
  have hD : (S.map (cechHypercohomologyDiagram A E hE n).flip).Exact :=
    ShortComplex.exact_of_forall_evaluation _ fun j ↦ (hS j).homology_exact₂ n
  -- `cechHypercohomology_obj` and `cechHypercohomology_map` hold by `rfl`, so applying `colim`
  -- to the short complex of diagrams gives this short complex definitionally
  exact hD.map colim

/-- Exactness at the right coefficient, immediately before the connecting map. -/
theorem cechHypercohomology_exact₃ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk ((cechHypercohomology A E hE n₀).map S.g)
      (cechHypercohomologyδ E hE hS n₀ n₁ h)
      (cechHypercohomology_comp_δ E hE hS n₀ n₁ h)).Exact := by
  let D : ShortComplex (J ⥤ A) := ShortComplex.mk
    ((cechHypercohomologyDiagram A E hE n₀).flip.map S.g)
    (cechHypercohomologyδDiagram E hE hS n₀ n₁ h)
    (cechHypercohomologyDiagram_map_g_comp_δDiagram E hE hS n₀ n₁ h)
  have hD : D.Exact :=
    ShortComplex.exact_of_forall_evaluation _ fun j ↦ (hS j).homology_exact₃ n₀ n₁ h
  -- `cechHypercohomology_obj` and `cechHypercohomology_map` hold by `rfl`, so applying `colim`
  -- to the short complex of diagrams gives this short complex definitionally
  exact hD.map colim

/-- Exactness at the left coefficient, immediately after the connecting map. -/
theorem cechHypercohomology_exact₁ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk (cechHypercohomologyδ E hE hS n₀ n₁ h)
      ((cechHypercohomology A E hE n₁).map S.f)
      (cechHypercohomologyδ_comp E hE hS n₀ n₁ h)).Exact := by
  let D : ShortComplex (J ⥤ A) := ShortComplex.mk
    (cechHypercohomologyδDiagram E hE hS n₀ n₁ h)
    ((cechHypercohomologyDiagram A E hE n₁).flip.map S.f)
    (cechHypercohomologyδDiagram_comp_map_f E hE hS n₀ n₁ h)
  have hD : D.Exact :=
    ShortComplex.exact_of_forall_evaluation _ fun j ↦ (hS j).homology_exact₁ n₀ n₁ h
  -- `cechHypercohomology_obj` and `cechHypercohomology_map` hold by `rfl`, so applying `colim`
  -- to the short complex of diagrams gives this short complex definitionally
  exact hD.map colim

include hS in
/-- If the left coefficient has zero hypercohomology in every degree, the right map of the
sequence induces isomorphisms on hypercohomology. -/
theorem isIso_cechHypercohomology_map_g_of_isZero
    (h₁ : ∀ n, IsZero ((cechHypercohomology A E hE n).obj S.X₁)) (n : ℤ) :
    IsIso ((cechHypercohomology A E hE n).map S.g) := by
  have : Mono ((cechHypercohomology A E hE n).map S.g) :=
    (ShortComplex.exact_iff_mono _ ((h₁ n).eq_zero_of_src _)).1
      (cechHypercohomology_exact₂ E hE hS n)
  have : Epi ((cechHypercohomology A E hE n).map S.g) :=
    (ShortComplex.exact_iff_epi _ ((h₁ (n + 1)).eq_zero_of_tgt _)).1
      (cechHypercohomology_exact₃ E hE hS n (n + 1) rfl)
  exact isIso_of_mono_of_epi _

include hS in
/-- If the right coefficient has zero hypercohomology in every degree, the left map of the
sequence induces isomorphisms on hypercohomology. -/
theorem isIso_cechHypercohomology_map_f_of_isZero
    (h₃ : ∀ n, IsZero ((cechHypercohomology A E hE n).obj S.X₃)) (n : ℤ) :
    IsIso ((cechHypercohomology A E hE n).map S.f) := by
  have : Epi ((cechHypercohomology A E hE n).map S.f) :=
    (ShortComplex.exact_iff_epi _ ((h₃ n).eq_zero_of_tgt _)).1
      (cechHypercohomology_exact₂ E hE hS n)
  have : Mono ((cechHypercohomology A E hE n).map S.f) :=
    (ShortComplex.exact_iff_mono _ ((h₃ (n - 1)).eq_zero_of_src _)).1
      (cechHypercohomology_exact₁ E hE hS (n - 1) n (by omega))
  exact isIso_of_mono_of_epi _

/-- If the middle coefficient has zero hypercohomology in every degree, the connecting maps are
isomorphisms. -/
theorem isIso_cechHypercohomologyδ_of_isZero
    (h₂ : ∀ n, IsZero ((cechHypercohomology A E hE n).obj S.X₂)) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    IsIso (cechHypercohomologyδ E hE hS n₀ n₁ h) := by
  have : Mono (cechHypercohomologyδ E hE hS n₀ n₁ h) :=
    (ShortComplex.exact_iff_mono _ ((h₂ n₀).eq_zero_of_src _)).1
      (cechHypercohomology_exact₃ E hE hS n₀ n₁ h)
  have : Epi (cechHypercohomologyδ E hE hS n₀ n₁ h) :=
    (ShortComplex.exact_iff_epi _ ((h₂ n₁).eq_zero_of_tgt _)).1
      (cechHypercohomology_exact₁ E hE hS n₀ n₁ h)
  exact isIso_of_mono_of_epi _

end TauCeti.CategoryTheory
