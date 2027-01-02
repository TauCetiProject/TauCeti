/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Colimit
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesHopf.Splitting.Map
public import TauCeti.AlgebraicTopology.Singular.Suspension
import TauCeti.AlgebraicTopology.JamesReducedProduct.Homology.Basic
import TauCeti.AlgebraicTopology.Singular.WedgeSum.Basic
import TauCeti.LinearAlgebra.DirectSum.Filtration

/-!
# The James splitting on homology

Let `X` be a space with a basepoint `x₀` such that a neighbourhood of `x₀` deforms into it and the
wedge point of `⋁ᵣ J_(r+1) X / J_r X` is the zero set of a continuous function `u` to `ℝ≥0`. Such a
`u` exists when `{x₀}` is the zero set of a continuous function on `X`
(`TauCeti.JamesReducedProduct.exists_filtrationWedge_eq_zero_iff`), and both conditions hold when
`x₀` is closed and has the homotopy extension property
(`TauCeti.JamesReducedProduct.exists_reducedSingularHomologyEquivDirectSum`). This file proves that
the splitting map

`Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)`

(`TauCeti.JamesReducedProduct.suspensionSplittingMap`) of the James reduced product `J X` induces
isomorphisms on singular homology in all degrees, with coefficients in every module
(`TauCeti.JamesReducedProduct.isIso_singularHomologyFunctor_map_suspensionSplittingMap`). Hence

`H~ₙ(J X; M) ≃ ⨁ᵣ H~ₙ(J_(r+1) X / J_r X; M)`

(`TauCeti.JamesReducedProduct.reducedSingularHomologyEquivDirectSum`), although in general no map
`J X → ⋁ᵣ J_(r+1) X / J_r X` induces this isomorphism. The space `X` need not be connected, and the
coefficients need not be flat. When `Xʳ⁺¹` is compactly generated, the quotient
`J_(r+1) X / J_r X` is the `(r + 1)`-fold smash power of `X`
(`TauCeti.JamesReducedProduct.filtrationQuotientHomeomorph`).

## Proof

By the suspension isomorphism and the homology of a wedge sum, the splitting map corresponds to a
homomorphism `f` from `H~ₙ(J X; M)` to the direct sum. The homotopies of `JamesHopf/Splitting/Map`
say that `f` is triangular for the filtration of `H~ₙ(J X; M)` by the images of the stages: on
`J_(r+1) X` its `r`-th component is induced by the collapse, and on `J_r X` it vanishes. So by
induction on `r` the homology of `J_r X` injects into that of `J X`. Hence the connecting morphisms
of the pairs `(J_(r+1) X, J_r X)` vanish and the collapses are surjective on homology. As every
class of `J X` comes from a stage, `f` is bijective by `DirectSum.injective_of_filtration` and
`DirectSum.surjective_of_filtration`.

## Main results

* `TauCeti.JamesReducedProduct.isIso_singularHomologyFunctor_map_suspensionSplittingMap`: the
  splitting map is an isomorphism on homology.
* `TauCeti.JamesReducedProduct.reducedSingularHomologyEquivDirectSum`: the splitting of the reduced
  homology of `J X`, with its components on the stages.
* `TauCeti.JamesReducedProduct.reducedSingularHomologyFunctor_map_subtypeVal_filtration_injective`:
  the reduced homology of each stage injects into that of `J X`.
* `TauCeti.JamesReducedProduct.exists_reducedSingularHomologyEquivDirectSum`: the splitting for a
  basepoint with the homotopy extension property, such as any point of a Hausdorff CW complex
  (`TauCeti.hasHomotopyExtensionProperty_singleton_of_cwComplex`).

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.I,
  Propositions 4I.1 and 4I.2.
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits Set Topology DirectSum
open scoped NNReal

namespace TauCeti

namespace JamesReducedProduct

open ReducedSuspension (reducedSingularHomologySuspension
  reducedSingularHomologySuspension_naturality
  isIso_reducedSingularHomologySuspension)

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {k : Type v} [Ring k] (M : ModuleCat.{u} k)

/-- The reduced homology functor in degree `n` with coefficients in `M`. -/
private abbrev H (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} k := reducedSingularHomologyFunctor M n

variable (X x₀) in
/-- The inclusion of a stage. -/
private abbrev stageIncl (r : ℕ) :
    TopCat.of (filtration X x₀ r) ⟶ TopCat.of (JamesReducedProduct X x₀) :=
  TopCat.ofHom (.subtypeVal (filtration X x₀ r))

variable (X x₀) in
/-- The inclusion of a stage in the next one. -/
private abbrev stageSucc (r : ℕ) :
    TopCat.of (filtration X x₀ r) ⟶ TopCat.of (filtration X x₀ (r + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion (filtration_monotone r.le_succ))

variable (X x₀) in
private theorem map_stageSucc_comp_map_stageIncl (r n : ℕ) :
    (H M n).map (stageSucc X x₀ r) ≫ (H M n).map (stageIncl X x₀ (r + 1)) =
      (H M n).map (stageIncl X x₀ r) := by
  rw [← Functor.map_comp]
  -- Both inclusions are restrictions of the identity of `J X`.
  rfl

variable (X x₀) in
/-- The stage `J_0 X` is a point. -/
private theorem isZero_stage_zero (n : ℕ) :
    IsZero ((H M n).obj (TopCat.of (filtration X x₀ 0))) :=
  isZero_reducedSingularHomologyFunctor_of_contractibleSpace M (TopCat.of (filtration X x₀ 0)) n

variable (X x₀) in
private theorem filtrationPair_map_eq (r : ℕ) :
    (filtrationPair X x₀ r).map = (filtrationPairSndIso X x₀ r).inv ≫ stageSucc X x₀ r :=
  (Iso.eq_inv_comp _).2 (filtrationPairSndIso_hom_comp_map r)

variable (X x₀) in
/-- The collapse of a stage onto the quotient by the previous one. -/
private abbrev collapse (r : ℕ) :
    TopCat.of (filtration X x₀ (r + 1)) ⟶ (filtrationPair X x₀ r).ordinaryPairQuotient :=
  (filtrationPair X x₀ r).ordinaryPairQuotientπ

/-! ### The homology of the filtration quotients -/

section Quotients

variable (h : IsClosed ({x₀} : Set X)) (N : NeighborhoodDeformation ({x₀} : Set X))

include h N in
/-- The homology of the pair of consecutive stages is the reduced homology of the quotient, through
the collapse. -/
private theorem exists_iso_collapse (r n : ℕ) :
    ∃ e : (filtrationPair X x₀ r).singularHomology M n ≅
        (H M n).obj (filtrationPair X x₀ r).ordinaryPairQuotient,
      (filtrationPair X x₀ r).reducedSingularHomologyπ M n ≫ e.hom =
        (H M n).map (collapse X x₀ r) :=
  ⟨TopPair.singularHomologyIsoOfIsQuotientMap M (collapse X x₀ r)
      (filtrationPair X x₀ r).isQuotientMap_ordinaryPairQuotientπ
      (fun _ ↦ filtrationPair_ordinaryPairQuotientπ_eq_basepoint_iff)
      (TopPair.bijOn_ordinaryPairQuotientπ_ofSubset _).injOn
      ((isClosed_filtration h r).preimage continuous_subtypeVal)
      ⟨filtrationNeighborhoodDeformation h N r⟩ n,
    TopPair.reducedSingularHomologyπ_comp_singularHomologyIsoOfIsQuotientMap_hom ..⟩

include h N in
/-- A class of `J_(r+1) X` that vanishes in `J_(r+1) X / J_r X` comes from `J_r X`. -/
private theorem exists_map_stageSucc_eq {r n : ℕ}
    (y : (H M n).obj (TopCat.of (filtration X x₀ (r + 1))))
    (hy : (H M n).map (collapse X x₀ r) y = 0) : ∃ z, (H M n).map (stageSucc X x₀ r) z = y := by
  obtain ⟨e, he⟩ := exists_iso_collapse M h N r n
  have hy' : (filtrationPair X x₀ r).reducedSingularHomologyπ M n y = 0 := by
    refine (ModuleCat.mono_iff_injective e.hom).1 inferInstance ?_
    rw [map_zero, ← ConcreteCategory.comp_apply, he, hy]
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((filtrationPair X x₀ r).reducedSingularHomology_exact_space M n) y hy'
  refine ⟨(H M n).map (filtrationPairSndIso X x₀ r).inv z, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← filtrationPair_map_eq]
  exact hz

end Quotients

/-! ### The splitting map on homology -/

section Homology

variable (u : C(FiltrationWedge X x₀, ℝ≥0)) (hu : ∀ z, u z = 0 ↔ z = filtrationWedgeBase X x₀)

/-- The suspension homomorphism of `J X` followed by the splitting map. -/
private abbrev suspensionSplitting (n : ℕ) :
    (H M n).obj (TopCat.of (JamesReducedProduct X x₀)) ⟶
      (H M (n + 1)).obj (TopCat.of (ReducedSuspension (FiltrationWedge X x₀)
        (filtrationWedgeBase X x₀))) :=
  reducedSingularHomologySuspension M (1 : JamesReducedProduct X x₀) n ≫
    (H M (n + 1)).map (TopCat.ofHom (suspensionSplittingMap u hu))

/-- On a stage, the splitting map followed by the projection to a summand is the suspension of any
map to whose suspension it is homotopic. -/
private theorem map_stageIncl_comp_suspensionSplitting {r s n : ℕ}
    (f : C(filtration X x₀ s, (filtrationPair X x₀ r).ordinaryPairQuotient))
    (hf : f ⟨1, one_mem_filtration s⟩ = (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint)
    (hs : (((ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)).comp
        (suspensionSplittingMap u hu)).comp
      (ReducedSuspension.map (x₀ := (⟨1, one_mem_filtration s⟩ : filtration X x₀ s))
        ⟨Subtype.val, continuous_subtypeVal⟩ rfl)).Homotopic (ReducedSuspension.map f hf)) :
    (H M n).map (stageIncl X x₀ s) ≫ suspensionSplitting M u hu n ≫
        (H M (n + 1)).map (TopCat.ofHom
          (ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r))) =
      (H M n).map (TopCat.ofHom f) ≫ reducedSingularHomologySuspension M
        (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint n := by
  have h₁ := reducedSingularHomologySuspension_naturality M
    (x₀ := (⟨1, one_mem_filtration s⟩ : filtration X x₀ s)) (y₀ := (1 : JamesReducedProduct X x₀))
    (.subtypeVal (filtration X x₀ s)) rfl n
  have h₂ := reducedSingularHomologySuspension_naturality M f hf n
  have h₃ := reducedSingularHomologyFunctor_map_eq_of_homotopy M
    (f := TopCat.ofHom _) (g := TopCat.ofHom _) hs.some (n + 1)
  rw [suspensionSplitting, Category.assoc, ← reassoc_of% h₁, ← h₂, ← h₃]
  -- The composite of continuous maps in `h₃` is by definition the composite in `TopCat`.
  simp_rw [← Functor.map_comp]
  rfl

/-- On `J_(r+1) X`, the `r`-th component of the splitting map is the suspended collapse. -/
private theorem map_stageIncl_succ_comp_suspensionSplitting (r n : ℕ) :
    (H M n).map (stageIncl X x₀ (r + 1)) ≫ suspensionSplitting M u hu n ≫
        (H M (n + 1)).map (TopCat.ofHom
          (ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r))) =
      (H M n).map (collapse X x₀ r) ≫ reducedSingularHomologySuspension M
        (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint n :=
  map_stageIncl_comp_suspensionSplitting M u hu (filtrationPair X x₀ r).ordinaryPairQuotientπ.hom _
    (reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_π
      u hu r).homotopic

/-- On `J_r X`, the `r`-th component of the splitting map vanishes. -/
private theorem map_stageIncl_comp_suspensionSplitting_eq_zero (r n : ℕ) :
    (H M n).map (stageIncl X x₀ r) ≫ suspensionSplitting M u hu n ≫
        (H M (n + 1)).map (TopCat.ofHom
          (ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r))) = 0 := by
  rw [map_stageIncl_comp_suspensionSplitting M u hu
    (.const _ (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint) rfl]
  · rw [reducedSingularHomologyFunctor_map_const_eq_zero, zero_comp]
  · convert
      (reducedSuspensionMap_proj_comp_suspensionSplittingMap_comp_subtypeVal_homotopicRel_const
        u hu r).homotopic
    exact ReducedSuspension.continuousMap_ext fun p ↦ (ReducedSuspension.map_mk _ _ p).trans
      (ReducedSuspension.mk_basepoint p.2)

variable (h : IsClosed ({x₀} : Set X))
  (hN : Nonempty (NeighborhoodDeformation ({x₀} : Set X)))

include h hN in
/-- The suspension homomorphism of a quotient of consecutive stages is injective. -/
private theorem injective_suspension_quotient (r n : ℕ) :
    Function.Injective (reducedSingularHomologySuspension M
      (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint n) :=
  have := isIso_reducedSingularHomologySuspension M
    (isClosed_singleton_filtrationPair_ordinaryPairQuotientBasepoint h r)
    (filtrationQuotientNeighborhoodDeformation h hN.some r) n
  (ModuleCat.mono_iff_injective _).1 inferInstance

include hu hN in
/-- **The reduced homology of each stage `J_r X` injects into that of `J X`**, if a neighbourhood of
the basepoint of `X` deforms into it and the wedge point of `⋁ᵣ J_(r+1) X / J_r X` is the zero set
of a continuous function `u`. -/
theorem reducedSingularHomologyFunctor_map_subtypeVal_filtration_injective (r n : ℕ) :
    Function.Injective ((reducedSingularHomologyFunctor M n).map
      (TopCat.ofHom (.subtypeVal (filtration X x₀ r)))) := by
  have h := isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu
  induction r generalizing n with
  | zero =>
    exact (ModuleCat.mono_iff_injective _).1
      ⟨fun _ _ _ ↦ (isZero_stage_zero X x₀ M n).eq_of_tgt _ _⟩
  | succ r ih =>
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hd := ConcreteCategory.congr_hom (map_stageIncl_succ_comp_suspensionSplitting M u hu r n) y
    rw [ConcreteCategory.comp_apply, hy, map_zero, ConcreteCategory.comp_apply] at hd
    obtain ⟨z, rfl⟩ := exists_map_stageSucc_eq M h hN.some y
      (injective_suspension_quotient M h hN r n (hd.symm.trans (map_zero _).symm))
    rw [← ConcreteCategory.comp_apply, map_stageSucc_comp_map_stageIncl] at hy
    rw [ih n (hy.trans (map_zero _).symm), map_zero]

include u hu hN in
/-- **The collapse `J_(r+1) X → J_(r+1) X / J_r X` is surjective on reduced homology**, if a
neighbourhood of the basepoint of `X` deforms into it and the wedge point of
`⋁ᵣ J_(r+1) X / J_r X` is the zero set of a continuous function `u`. -/
theorem reducedSingularHomologyFunctor_map_filtrationPair_ordinaryPairQuotientπ_surjective
    (r n : ℕ) : Function.Surjective
      ((reducedSingularHomologyFunctor M n).map (filtrationPair X x₀ r).ordinaryPairQuotientπ) := by
  obtain ⟨e, he⟩ := exists_iso_collapse M
    (isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu) hN.some r n
  rw [← ModuleCat.epi_iff_surjective, ← he]
  -- The homology of `J_r X` injects into that of `J_(r+1) X`, as it injects into that of `J X`.
  have := (filtrationPair X x₀ r).epi_reducedSingularHomologyπ M (k := n) fun m _ ↦ by
    have := (ModuleCat.mono_iff_injective _).2
      (reducedSingularHomologyFunctor_map_subtypeVal_filtration_injective M u hu hN r m)
    have := mono_of_mono_fac (map_stageSucc_comp_map_stageIncl X x₀ M r m)
    rw [filtrationPair_map_eq, Functor.map_comp]
    exact mono_comp _ _
  exact epi_comp _ _

include h hN in
/-- The suspension homomorphism of the wedge of the filtration quotients is an isomorphism. -/
private theorem isIso_suspension_wedge (n : ℕ) :
    IsIso (reducedSingularHomologySuspension M (filtrationWedgeBase X x₀) n) :=
  isIso_reducedSingularHomologySuspension M
    (WedgeSum.isClosed_singleton_base_iff.2
      (isClosed_singleton_filtrationPair_ordinaryPairQuotientBasepoint h))
    (WedgeSum.neighborhoodDeformation (filtrationQuotientNeighborhoodDeformation h hN.some)) n

/-- The map `H~ₙ(J X) → ⨁ᵣ H~ₙ(J_(r+1) X / J_r X)` whose suspension is induced by the splitting
map. -/
private def splittingComponents (n : ℕ) :
    (H M n).obj (TopCat.of (JamesReducedProduct X x₀)) →ₗ[k]
      ⨁ r, (H M n).obj (filtrationPair X x₀ r).ordinaryPairQuotient :=
  have h := isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu
  have := isIso_suspension_wedge M h hN n
  (WedgeSum.reducedSingularHomologyEquivDirectSum
      (fun r : ℕ ↦ (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint) M
      (isClosed_singleton_filtrationPair_ordinaryPairQuotientBasepoint h)
      (fun r ↦ ⟨filtrationQuotientNeighborhoodDeformation h hN.some r⟩) n).toLinearMap ∘ₗ
    (suspensionSplitting M u hu n ≫
      inv (reducedSingularHomologySuspension M (filtrationWedgeBase X x₀) n)).hom

/-- The suspension of a component is the projection of the splitting map. -/
private theorem suspension_splittingComponents_apply (n r : ℕ)
    (x : (H M n).obj (TopCat.of (JamesReducedProduct X x₀))) :
    reducedSingularHomologySuspension M (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint n
        (splittingComponents M u hu hN n x r) =
      (H M (n + 1)).map (TopCat.ofHom (ReducedSuspension.map (filtrationWedgeProj X x₀ r)
        (WedgeSum.proj_base r))) (suspensionSplitting M u hu n x) := by
  have h := isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu
  have := isIso_suspension_wedge M h hN n
  let σ := reducedSingularHomologySuspension M (filtrationWedgeBase X x₀) n
  have hσ : (H M n).map (TopCat.ofHom (filtrationWedgeProj X x₀ r)) ≫
      reducedSingularHomologySuspension M (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint n =
      σ ≫ (H M (n + 1)).map (TopCat.ofHom (ReducedSuspension.map (filtrationWedgeProj X x₀ r)
        (WedgeSum.proj_base r))) :=
    (reducedSingularHomologySuspension_naturality M _ (WedgeSum.proj_base r) n).symm
  -- The components are by definition those of the homology of the wedge, applied to the class whose
  -- suspension is the image of `x`.
  refine (congrArg _ (WedgeSum.reducedSingularHomologyEquivDirectSum_apply M _ _ n
    (inv σ (suspensionSplitting M u hu n x)) r)).trans ?_
  refine (ConcreteCategory.congr_hom hσ _).trans ?_
  exact congrArg _ (ConcreteCategory.congr_hom (IsIso.inv_hom_id σ) _)

private theorem splittingComponents_map_stageIncl_succ (n r : ℕ)
    (y : (H M n).obj (TopCat.of (filtration X x₀ (r + 1)))) :
    splittingComponents M u hu hN n ((H M n).map (stageIncl X x₀ (r + 1)) y) r =
      (H M n).map (collapse X x₀ r) y :=
  injective_suspension_quotient M (isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu) hN r n <|
    (suspension_splittingComponents_apply ..).trans (ConcreteCategory.congr_hom
      (map_stageIncl_succ_comp_suspensionSplitting M u hu r n) y)

private theorem map_stageIncl_succ_map_stageSucc (n r : ℕ)
    (z : (H M n).obj (TopCat.of (filtration X x₀ r))) :
    (H M n).map (stageIncl X x₀ (r + 1)) ((H M n).map (stageSucc X x₀ r) z) =
      (H M n).map (stageIncl X x₀ r) z :=
  ConcreteCategory.congr_hom (map_stageSucc_comp_map_stageIncl X x₀ M r n) z

variable (X x₀) in
/-- The image in the homology of `J X` of the homology of the stages. -/
private def stageRange (n r : ℕ) :
    Submodule k ((H M n).obj (TopCat.of (JamesReducedProduct X x₀))) :=
  LinearMap.range ((H M n).map (stageIncl X x₀ r)).hom

private theorem monotone_stageRange (n : ℕ) : Monotone (stageRange X x₀ M n) :=
  monotone_nat_of_le_succ fun r ↦ by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, map_stageIncl_succ_map_stageSucc M n r z⟩

private theorem splittingComponents_eq_zero (n : ℕ) {r s : ℕ} (hrs : r ≤ s)
    {x : (H M n).obj (TopCat.of (JamesReducedProduct X x₀))} (hx : x ∈ stageRange X x₀ M n r) :
    splittingComponents M u hu hN n x s = 0 := by
  obtain ⟨y, rfl⟩ := monotone_stageRange M n hrs hx
  have h := isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu
  exact injective_suspension_quotient M h hN s n <|
    (suspension_splittingComponents_apply ..).trans ((ConcreteCategory.congr_hom
      (map_stageIncl_comp_suspensionSplitting_eq_zero M u hu s n) y).trans (map_zero _).symm)

private theorem bijective_splittingComponents (n : ℕ) :
    Function.Bijective (splittingComponents M u hu hN n) := by
  refine ⟨DirectSum.injective_of_filtration (stageRange X x₀ M n) ?_ (fun c ↦ ?_) _ ?_,
    DirectSum.surjective_of_filtration (stageRange X x₀ M n) _
      (fun r x hx s hrs ↦ splittingComponents_eq_zero M u hu hN n hrs hx) fun r q ↦ ?_⟩
  · have := ModuleCat.subsingleton_of_isZero (isZero_stage_zero X x₀ M n)
    exact LinearMap.range_eq_bot.2 (LinearMap.ext fun z ↦ by
      rw [Subsingleton.elim z 0, map_zero, map_zero])
  · obtain ⟨r, y, rfl⟩ :=
      exists_reducedSingularHomologyFunctor_map_subtypeVal_filtration_eq M hN n c
    exact ⟨r, y, rfl⟩
  · rintro r _ ⟨y, rfl⟩ hy
    obtain ⟨z, rfl⟩ := exists_map_stageSucc_eq M
      (isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu) hN.some y
      ((splittingComponents_map_stageIncl_succ M u hu hN n r y).symm.trans hy)
    exact ⟨z, (map_stageIncl_succ_map_stageSucc M n r z).symm⟩
  · obtain ⟨y, rfl⟩ :=
      reducedSingularHomologyFunctor_map_filtrationPair_ordinaryPairQuotientπ_surjective
        M u hu hN r n q
    exact ⟨_, ⟨y, rfl⟩, splittingComponents_map_stageIncl_succ M u hu hN n r y⟩

/-! ### The splitting -/

/-- **The James splitting of the homology of `J X`**: if a neighbourhood of the basepoint of `X`
deforms into it and the wedge point of `⋁ᵣ J_(r+1) X / J_r X` is the zero set of a continuous
function `u`, the splitting map induces an isomorphism of the reduced homology of `J X` with the
direct sum of those of the quotients `J_(r+1) X / J_r X`, with coefficients in every module. The
space `X` need not be connected. Such a function `u` exists when `{x₀}` is the zero set of a
continuous function on `X` (`TauCeti.JamesReducedProduct.exists_filtrationWedge_eq_zero_iff`), for
instance when `x₀` is closed and has the homotopy extension property
(`TauCeti.JamesReducedProduct.exists_reducedSingularHomologyEquivDirectSum`). -/
def reducedSingularHomologyEquivDirectSum (n : ℕ) :
    (reducedSingularHomologyFunctor M n).obj (TopCat.of (JamesReducedProduct X x₀)) ≃ₗ[k]
      ⨁ r, (reducedSingularHomologyFunctor M n).obj (filtrationPair X x₀ r).ordinaryPairQuotient :=
  .ofBijective _ (bijective_splittingComponents M u hu hN n)

private theorem reducedSingularHomologyEquivDirectSum_eq (n : ℕ)
    (x : (H M n).obj (TopCat.of (JamesReducedProduct X x₀))) :
    reducedSingularHomologyEquivDirectSum M u hu hN n x = splittingComponents M u hu hN n x :=
  LinearEquiv.ofBijective_apply _ x

/-- **The splitting is induced by the splitting map**: the suspension of its `r`-th component is the
suspension homomorphism of `J X`, followed by the splitting map
`Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)` and the projection to the `r`-th summand. -/
theorem reducedSingularHomologySuspension_reducedSingularHomologyEquivDirectSum_apply (n r : ℕ)
    (x : (reducedSingularHomologyFunctor M n).obj (TopCat.of (JamesReducedProduct X x₀))) :
    reducedSingularHomologySuspension M (filtrationPair X x₀ r).ordinaryPairQuotientBasepoint n
        (reducedSingularHomologyEquivDirectSum M u hu hN n x r) =
      (reducedSingularHomologyFunctor M (n + 1)).map (TopCat.ofHom
          (ReducedSuspension.map (filtrationWedgeProj X x₀ r) (WedgeSum.proj_base r)))
        ((reducedSingularHomologyFunctor M (n + 1)).map (TopCat.ofHom (suspensionSplittingMap u hu))
          (reducedSingularHomologySuspension M (1 : JamesReducedProduct X x₀) n x)) := by
  rw [reducedSingularHomologyEquivDirectSum_eq, suspension_splittingComponents_apply,
    ConcreteCategory.comp_apply]

/-- On the homology of `J_(r+1) X`, the `r`-th component of the splitting is induced by the collapse
`J_(r+1) X → J_(r+1) X / J_r X`. -/
@[simp]
theorem reducedSingularHomologyEquivDirectSum_map_subtypeVal_succ (n r : ℕ)
    (y : (reducedSingularHomologyFunctor M n).obj (TopCat.of (filtration X x₀ (r + 1)))) :
    reducedSingularHomologyEquivDirectSum M u hu hN n ((reducedSingularHomologyFunctor M n).map
        (TopCat.ofHom (.subtypeVal (filtration X x₀ (r + 1)))) y) r =
      (reducedSingularHomologyFunctor M n).map (filtrationPair X x₀ r).ordinaryPairQuotientπ y := by
  rw [reducedSingularHomologyEquivDirectSum_eq]
  exact splittingComponents_map_stageIncl_succ M u hu hN n r y

/-- The splitting carries the homology of `J_r X` to the sum of the first `r` summands. -/
theorem reducedSingularHomologyEquivDirectSum_map_subtypeVal_apply_eq_zero_of_le (n : ℕ) {r s : ℕ}
    (hrs : r ≤ s)
    (y : (reducedSingularHomologyFunctor M n).obj (TopCat.of (filtration X x₀ r))) :
    reducedSingularHomologyEquivDirectSum M u hu hN n ((reducedSingularHomologyFunctor M n).map
        (TopCat.ofHom (.subtypeVal (filtration X x₀ r))) y) s = 0 := by
  rw [reducedSingularHomologyEquivDirectSum_eq]
  exact splittingComponents_eq_zero M u hu hN n hrs ⟨y, rfl⟩

include hN in
/-- **The stable James splitting on homology**: if a neighbourhood of the basepoint of `X` deforms
into it, the splitting map `Σ(J X) → Σ(⋁ᵣ J_(r+1) X / J_r X)`, defined by a continuous function `u`
whose zero set is the wedge point, induces isomorphisms on singular homology in every degree, with
coefficients in every module. -/
theorem isIso_singularHomologyFunctor_map_suspensionSplittingMap (n : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj M).map
      (TopCat.ofHom (suspensionSplittingMap u hu))) := by
  have h := isClosed_singleton_of_filtrationWedge_eq_zero_iff u hu
  cases n with
  | zero => exact isIso_singularHomologyMap_zero_of_pathConnectedSpace M _
  | succ n =>
    have := isIso_reducedSingularHomologySuspension M (x₀ := (1 : JamesReducedProduct X x₀))
      (by simpa using isClosed_filtration h 0) (oneNeighborhoodDeformation hN.some) n
    have := isIso_suspension_wedge M h hN n
    -- The components are a composite of the map in question and isomorphisms.
    have hb : Function.Bijective (suspensionSplitting M u hu n ≫
        inv (reducedSingularHomologySuspension M (filtrationWedgeBase X x₀) n)) :=
      ((WedgeSum.reducedSingularHomologyEquivDirectSum _ M _ _ n).bijective.of_comp_iff' _).1
        (bijective_splittingComponents M u hu hN n)
    have := (ConcreteCategory.isIso_iff_bijective _).2 hb
    have : IsIso (suspensionSplitting M u hu n) := IsIso.of_isIso_comp_right _
      (inv (reducedSingularHomologySuspension M (filtrationWedgeBase X x₀) n))
    have : IsIso ((H M (n + 1)).map (TopCat.ofHom (suspensionSplittingMap u hu))) :=
      IsIso.of_isIso_comp_left
        (reducedSingularHomologySuspension M (1 : JamesReducedProduct X x₀) n) _
    exact (NatIso.isIso_map_iff (reducedSingularHomologySuccIso M n) _).1 this

include h in
/-- **The James splitting of homology for a well-pointed space.** If the basepoint of `X` is closed
and has the homotopy extension property, for instance if `X` is a Hausdorff CW complex, the reduced
homology of `J X` is isomorphic to the direct sum of those of the quotients `J_(r+1) X / J_r X`, by
an isomorphism which on the homology of `J_(r+1) X` has the collapse as its `r`-th component and no
later components. -/
theorem exists_reducedSingularHomologyEquivDirectSum
    (hx₀ : HasHomotopyExtensionProperty ({x₀} : Set X)) (n : ℕ) :
    ∃ e : (reducedSingularHomologyFunctor M n).obj (TopCat.of (JamesReducedProduct X x₀)) ≃ₗ[k]
        ⨁ r, (reducedSingularHomologyFunctor M n).obj (filtrationPair X x₀ r).ordinaryPairQuotient,
      ∀ r (y : (reducedSingularHomologyFunctor M n).obj (TopCat.of (filtration X x₀ (r + 1)))),
        e ((reducedSingularHomologyFunctor M n).map
          (TopCat.ofHom (.subtypeVal (filtration X x₀ (r + 1)))) y) r =
            (reducedSingularHomologyFunctor M n).map
              (filtrationPair X x₀ r).ordinaryPairQuotientπ y ∧
        ∀ s, r < s → e ((reducedSingularHomologyFunctor M n).map
          (TopCat.ofHom (.subtypeVal (filtration X x₀ (r + 1)))) y) s = 0 := by
  obtain ⟨v, hv⟩ := hx₀.exists_continuousMap_nnreal_eq_zero_iff h
  obtain ⟨u, hu⟩ := exists_filtrationWedge_eq_zero_iff v hv
  have hN := hx₀.nonempty_neighborhoodDeformation
  exact ⟨reducedSingularHomologyEquivDirectSum M u hu hN n, fun r y ↦
    ⟨reducedSingularHomologyEquivDirectSum_map_subtypeVal_succ M u hu hN n r y, fun s hs ↦
      reducedSingularHomologyEquivDirectSum_map_subtypeVal_apply_eq_zero_of_le M u hu hN n hs y⟩⟩

end Homology

end JamesReducedProduct

end TauCeti
