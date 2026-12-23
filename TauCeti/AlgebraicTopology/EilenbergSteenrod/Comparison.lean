/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.EilenbergSteenrod
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Topology.Category.TopCat.Limits.Products
import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Category.TopPair.Excisive
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.CWComplex.Classical.OpenCells
import TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood

/-!
# Comparing homology pretheories on pairs, spheres, and finite-dimensional CW complexes

Let `f : H ⟶ K` be a morphism of homology pretheories valued in an abelian category, both with
exact pair sequences. The five lemma transfers isomorphisms between absolute and relative groups
in a pair `(X, A)` (`TopPair.HomologyPretheory.Hom.isIso_homₚ_app`,
`TopPair.HomologyPretheory.Hom.isIso_homₚ_app_of_forall`,
`TopPair.HomologyPretheory.Hom.isIso_hom_fst_app`,
`TopPair.HomologyPretheory.Hom.isIso_hom_fst_app_of_forall`), with no dimension axiom.

Adding homotopy invariance, excision, and additivity yields comparison along homotopy equivalences,
excisive maps, coproducts (including the empty space), and pairs of subsets whose interiors cover
the space (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_interior_union_eq_univ`). If the complex
shape assigns a predecessor degree to every index (as `ComplexShape.down ℤ` does) and `f` is an
isomorphism on a point in every degree, then `f` is an isomorphism on:

* every finite-dimensional Euclidean or normed sphere
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_sphere`), by induction on dimension using the
  open cover by the complements of two antipodal poles;
* every skeleton of a Hausdorff relative CW complex on whose base `f` is an isomorphism
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_skeletonObj`), by induction on dimension using
  the open cover by the open skeletal neighbourhood and the union of the open cells;
* every finite-dimensional Hausdorff relative CW complex over such a base
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_relCWComplex_finiteDimensional`), every
  finite-dimensional Hausdorff CW complex
  (`TopPair.HomologyPretheory.Hom.isIso_hom_app_of_cwComplex_finiteDimensional`), and every CW pair
  with finite-dimensional ambient complex
  (`TopPair.HomologyPretheory.Hom.isIso_homₚ_app_of_cwComplex_finiteDimensional`).

## References

* A. Hatcher, *Algebraic Topology*, Proposition 3.17, for the cohomological comparison
  theorem on CW complexes and pairs.
* Mathlib's five lemma, `CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono`.
-/

public section

open CategoryTheory ComposableArrows Limits Metric
open scoped ZeroObject

universe u

namespace TopPair.HomologyPretheory

/-! ### Five-lemma comparison on pairs -/

section PairComparison

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι} {H K : HomologyPretheory.{u} C c}
  [H.HasPairSequence] [K.HasPairSequence]

/-- For degrees `i` and `j` with `c.Rel i j`, a morphism of homology pretheories with exact
pair sequences in an abelian category induces an isomorphism on `Hᵢ(X, A)` if it induces
isomorphisms on `Hᵢ(X)` and `Hⱼ(A)`, an epimorphism on `Hᵢ(A)` and a monomorphism on `Hⱼ(X)`. -/
theorem Hom.isIso_homₚ_app (f : H ⟶ K) (P : TopPair.{u})
    (i j : ι) (hij : c.Rel i j)
    [h₀ : Epi ((f.hom i).app P.snd)] [h₁ : IsIso ((f.hom i).app P.fst)]
    [h₃ : IsIso ((f.hom j).app P.snd)] [h₄ : Mono ((f.hom j).app P.fst)] :
    IsIso ((f.homₚ i).app P) := by
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (H.exact_pair_sequence P i j hij) (K.exact_pair_sequence P i j hij)
    (homMk₄ ((f.hom i).app P.snd) ((f.hom i).app P.fst) ((f.homₚ i).app P)
      ((f.hom j).app P.snd) ((f.hom j).app P.fst)
      ((f.hom i).naturality P.map) (Hom.hFstToHₚ_comm H f i P)
      (f.w_app i j P) ((f.hom j).naturality P.map))
  simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
    homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
  exact h h₀ h₁ h₃ h₄

/-- If a morphism of homology pretheories with exact pair sequences induces isomorphisms on `P.fst`
and `P.snd` in every degree, then it induces an isomorphism on `P` in every degree. -/
theorem Hom.isIso_homₚ_app_of_forall (f : H ⟶ K) (P : TopPair.{u})
    (hX : ∀ i, IsIso ((f.hom i).app P.fst)) (hA : ∀ i, IsIso ((f.hom i).app P.snd)) (i : ι) :
    IsIso ((f.homₚ i).app P) := by
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    have := hA i; have := hX i; have := hA j; have := hX j
    exact f.isIso_homₚ_app P i j hij
  · push Not at hi
    have hEpiH := H.epi_hFstToHₚ_of_not_rel i hi P
    have hEpiK := K.epi_hFstToHₚ_of_not_rel i hi P
    have hEx (M : HomologyPretheory.{u} C c) [M.HasPairSequence]
        (hE : Epi (M.hFstToHₚ i P)) :
        (mk₄ ((M.H i).map P.map) (M.hFstToHₚ i P)
          (0 : (M.Hₚ i).obj P ⟶ 0) (0 : (0 : C) ⟶ 0)).Exact :=
      exact_of_δ₀ (M.exact_fst P i)
        (exact_of_δ₀
          (ShortComplex.Exact.exact_toComposableArrows
            (S := ShortComplex.mk (M.hFstToHₚ i P) (0 : (M.Hₚ i).obj P ⟶ 0) comp_zero)
            ((ShortComplex.exact_iff_epi _ rfl).2 hE))
          (ShortComplex.Exact.exact_toComposableArrows
            (S := ShortComplex.mk (0 : (M.Hₚ i).obj P ⟶ 0) (0 : (0 : C) ⟶ 0) comp_zero)
            (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C))))
    have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hEx H hEpiH) (hEx K hEpiK)
      (homMk₄ ((f.hom i).app P.snd) ((f.hom i).app P.fst) ((f.homₚ i).app P)
        (𝟙 (0 : C)) (𝟙 (0 : C)) ((f.hom i).naturality P.map) (Hom.hFstToHₚ_comm H f i P)
        (by simp) (by simp))
    simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
      homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
    have := hA i; have := hX i
    exact h inferInstance inferInstance inferInstance inferInstance

/-- For degrees `j, i, k` with `c.Rel j i` and `c.Rel i k`, a morphism of homology pretheories with
exact pair sequences in an abelian category induces an isomorphism on `Hᵢ(X)` if it induces
isomorphisms on `Hᵢ(A)` and `Hᵢ(X, A)`, an epimorphism on `Hⱼ(X, A)` and a monomorphism on
`Hₖ(A)`. -/
theorem Hom.isIso_hom_fst_app (f : H ⟶ K) (P : TopPair.{u})
    (j i k : ι) (hji : c.Rel j i) (hik : c.Rel i k)
    [h₀ : Epi ((f.homₚ j).app P)] [h₁ : IsIso ((f.hom i).app P.snd)]
    [h₃ : IsIso ((f.homₚ i).app P)] [h₄ : Mono ((f.hom k).app P.snd)] :
    IsIso ((f.hom i).app P.fst) := by
  have hEx (M : HomologyPretheory.{u} C c) [M.HasPairSequence] :
      (mk₄ ((M.δ j i).app P) ((M.H i).map P.map) (M.hFstToHₚ i P) ((M.δ i k).app P)).Exact :=
    exact_of_δ₀ (M.exact_snd P j i hji)
      (exact_of_δ₀ (M.exact_fst P i) (M.exact_pair P i k hik))
  have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hEx H) (hEx K)
    (homMk₄ ((f.homₚ j).app P) ((f.hom i).app P.snd) ((f.hom i).app P.fst)
      ((f.homₚ i).app P) ((f.hom k).app P.snd)
      (f.w_app j i P) ((f.hom i).naturality P.map)
      (Hom.hFstToHₚ_comm H f i P) (f.w_app i k P))
  simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
    homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
  exact h h₀ h₁ h₃ h₄

/-- If every degree has a predecessor in `c` and a morphism of homology pretheories with exact
pair sequences induces isomorphisms on `P.snd` and on `P` in every degree, then it induces an
isomorphism on `P.fst` in every degree. -/
theorem Hom.isIso_hom_fst_app_of_forall (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (P : TopPair.{u}) (hA : ∀ i, IsIso ((f.hom i).app P.snd))
    (hP : ∀ i, IsIso ((f.homₚ i).app P)) (i : ι) :
    IsIso ((f.hom i).app P.fst) := by
  obtain ⟨j, hji⟩ := hprev i
  by_cases hi : ∃ k, c.Rel i k
  · obtain ⟨k, hik⟩ := hi
    have := hP j; have := hA i; have := hP i; have := hA k
    exact f.isIso_hom_fst_app P j i k hji hik
  · push Not at hi
    have hEpiH := H.epi_hFstToHₚ_of_not_rel i hi P
    have hEpiK := K.epi_hFstToHₚ_of_not_rel i hi P
    have hEx (M : HomologyPretheory.{u} C c) [M.HasPairSequence]
        (hE : Epi (M.hFstToHₚ i P)) :
        (mk₄ ((M.δ j i).app P) ((M.H i).map P.map)
          (M.hFstToHₚ i P) (0 : (M.Hₚ i).obj P ⟶ 0)).Exact :=
      exact_of_δ₀ (M.exact_snd P j i hji)
        (exact_of_δ₀ (M.exact_fst P i)
          (ShortComplex.Exact.exact_toComposableArrows
            (S := ShortComplex.mk (M.hFstToHₚ i P) (0 : (M.Hₚ i).obj P ⟶ 0) comp_zero)
            ((ShortComplex.exact_iff_epi _ rfl).2 hE)))
    have h := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hEx H hEpiH) (hEx K hEpiK)
      (homMk₄ ((f.homₚ j).app P) ((f.hom i).app P.snd) ((f.hom i).app P.fst)
        ((f.homₚ i).app P) (𝟙 (0 : C)) (f.w_app j i P) ((f.hom i).naturality P.map)
        (Hom.hFstToHₚ_comm H f i P) (by simp))
    simp only [app', Fin.mk_zero, Fin.mk_one, homMk₄_app_zero, homMk₄_app_one,
      homMk₄_app_two, homMk₄_app_three, homMk₄_app_four] at h
    have := hP j; have := hA i; have := hP i
    exact h inferInstance inferInstance inferInstance inferInstance

end PairComparison

/-! ### Transport along homotopy equivalences, excision, coproducts, and open covers -/

section Axioms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {ι : Type*} {c : ComplexShape ι} {H K : HomologyPretheory.{u} C c}

/-- A morphism of homotopy-invariant homology pretheories is an isomorphism on the source of a
homotopy equivalence exactly when it is an isomorphism on the target. -/
lemma Hom.isIso_hom_app_iff_of_homotopyEquiv [H.IsHomotopyInvariant] [K.IsHomotopyInvariant]
    (f : H ⟶ K) {X Y : TopCat.{u}} (e : ContinuousMap.HomotopyEquiv X Y) (i : ι) :
    IsIso ((f.hom i).app X) ↔ IsIso ((f.hom i).app Y) := by
  have := H.isIso_H_map_of_homotopyEquiv e i
  have := K.isIso_H_map_of_homotopyEquiv e i
  have hnat := (f.hom i).naturality (TopCat.ofHom e.toFun)
  constructor <;> intro
  · rw [← isIso_comp_left_iff ((H.H i).map (TopCat.ofHom e.toFun)), hnat]
    infer_instance
  · rw [← isIso_comp_right_iff _ ((K.H i).map (TopCat.ofHom e.toFun)), ← hnat]
    infer_instance

/-- A morphism of homotopy-invariant homology pretheories that is an isomorphism on a point is an
isomorphism on every contractible space. -/
lemma Hom.isIso_hom_app_of_contractibleSpace [H.IsHomotopyInvariant] [K.IsHomotopyInvariant]
    (f : H ⟶ K) {X : TopCat.{u}} [ContractibleSpace X] (i : ι)
    (hpt : IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1}))) :
    IsIso ((f.hom i).app X) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact (f.isIso_hom_app_iff_of_homotopyEquiv
    (e.trans (Homeomorph.homeomorphOfUnique Unit PUnit.{u + 1}).toHomotopyEquiv) i).2 hpt

/-- A morphism of homology pretheories satisfying excision is an isomorphism on the source of an
excisive map exactly when it is an isomorphism on the target. -/
lemma Hom.isIso_homₚ_app_iff_of_isExcisive [H.HasExcisionIso] [K.HasExcisionIso]
    (f : H ⟶ K) {V X : TopPair.{u}} (g : V ⟶ X) [TopPair.IsExcisive g] (i : ι) :
    IsIso ((f.homₚ i).app V) ↔ IsIso ((f.homₚ i).app X) := by
  have := H.isIso_of_isExcisive g i
  have := K.isIso_of_isExcisive g i
  have hnat := (f.homₚ i).naturality g
  constructor <;> intro
  · rw [← isIso_comp_left_iff ((H.Hₚ i).map g), hnat]
    infer_instance
  · rw [← isIso_comp_right_iff _ ((K.Hₚ i).map g), ← hnat]
    infer_instance

/-- A morphism of additive homology pretheories that is an isomorphism on every summand of a
small coproduct of spaces is an isomorphism on the coproduct. -/
theorem Hom.isIso_hom_app_of_isColimit [H.IsAdditive] [K.IsAdditive]
    (f : H ⟶ K) {J : Type*} [Small.{u} J] {X : J → TopCat.{u}} {s : Cofan X}
    (hs : IsColimit s) (i : ι) (hf : ∀ j, IsIso ((f.hom i).app (X j))) :
    IsIso ((f.hom i).app s.pt) := by
  let hsH : IsColimit ((H.H i).mapCocone s) := isColimitOfPreserves (H.H i) hs
  let hsK : IsColimit ((K.H i).mapCocone s) := isColimitOfPreserves (K.H i) hs
  let t : Cocone (Discrete.functor X ⋙ K.H i) :=
    { pt := (H.H i).obj s.pt
      ι := Discrete.natTrans fun ⟨j⟩ ↦
        have := hf j
        inv ((f.hom i).app (X j)) ≫ (H.H i).map (s.inj j) }
  let g : (K.H i).obj s.pt ⟶ (H.H i).obj s.pt := hsK.desc t
  refine ⟨g, hsH.hom_ext fun ⟨j⟩ ↦ ?_, hsK.hom_ext fun ⟨j⟩ ↦ ?_⟩
  · have := hf j
    have hfac := hsK.fac t ⟨j⟩
    dsimp only [g, hsH, Functor.mapCocone_ι_app, Discrete.natTrans_app] at hfac ⊢
    rw [show s.ι.app { as := j } = s.inj j from rfl] at hfac ⊢
    rw [(f.hom i).naturality_assoc (s.inj j) (hsK.desc t), hfac]
    change (f.hom i).app (X j) ≫ inv ((f.hom i).app (X j)) ≫ (H.H i).map (s.inj j) = _
    rw [IsIso.hom_inv_id_assoc]
    simp
  · have := hf j
    have hfac := hsK.fac t ⟨j⟩
    dsimp only [g, hsK, Functor.mapCocone_ι_app, Discrete.natTrans_app] at hfac ⊢
    rw [show s.ι.app { as := j } = s.inj j from rfl] at hfac ⊢
    rw [← Category.assoc, hfac]
    change (inv ((f.hom i).app (X j)) ≫ (H.H i).map (s.inj j)) ≫ (f.hom i).app s.pt = _
    rw [Category.assoc, (f.hom i).naturality (s.inj j), IsIso.inv_hom_id_assoc]
    simp

/-- A morphism of additive homology pretheories that is an isomorphism on every space in a
`Type u`-indexed family is an isomorphism on their disjoint union. -/
theorem Hom.isIso_hom_app_sigma [H.IsAdditive] [K.IsAdditive]
    (f : H ⟶ K) {J : Type u} (X : J → TopCat.{u}) (i : ι)
    (hf : ∀ j, IsIso ((f.hom i).app (X j))) :
    IsIso ((f.hom i).app (TopCat.of (Σ j, X j))) :=
  f.isIso_hom_app_of_isColimit (TopCat.sigmaCofanIsColimit X) i hf

/-- A morphism of additive homology pretheories is an isomorphism on every empty space. -/
theorem Hom.isIso_hom_app_of_isEmpty [H.IsAdditive] [K.IsAdditive]
    (f : H ⟶ K) (X : TopCat.{u}) [IsEmpty X] (i : ι) :
    IsIso ((f.hom i).app X) := by
  let c₀ : Cofan (PEmpty.elim : PEmpty.{u + 1} → TopCat.{u}) := Cofan.mk X fun j ↦ j.elim
  have hc₀ : IsColimit c₀ :=
    { desc s := TopCat.ofHom ⟨isEmptyElim, continuous_of_discreteTopology⟩
      fac s j := j.as.elim
      uniq s m _ := by
        ext (x : X)
        exact isEmptyElim x }
  exact f.isIso_hom_app_of_isColimit hc₀ i fun j ↦ j.elim

end Axioms

/-- If the interiors of two subsets `U` and `V` cover `X`, and a morphism of homology pretheories
with excision and exact pair sequences is an isomorphism on `U`, on `V`, and on `U ∩ V` in every
degree, then it is an isomorphism on `X` in every degree. -/
theorem Hom.isIso_hom_app_of_interior_union_eq_univ {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι} (hprev : ∀ i, ∃ j, c.Rel j i)
    {H K : HomologyPretheory.{u} C c}
    [H.HasExcisionIso] [K.HasExcisionIso] [H.HasPairSequence] [K.HasPairSequence]
    (f : H ⟶ K) {X : TopCat.{u}} {U V : Set X}
    (hUV : interior U ∪ interior V = Set.univ)
    (hfU : ∀ i, IsIso ((f.hom i).app (TopCat.of U)))
    (hfV : ∀ i, IsIso ((f.hom i).app (TopCat.of V)))
    (hfUV : ∀ i, IsIso ((f.hom i).app (TopCat.of (U ∩ V : Set X)))) (i : ι) :
    IsIso ((f.hom i).app X) := by
  have h1 (k : ι) :
      IsIso ((f.homₚ k).app (TopPair.ofInclusion (X := X) (Set.inter_subset_left : U ∩ V ⊆ U))) :=
    f.isIso_homₚ_app_of_forall _ hfU hfUV k
  have := TopPair.isExcisive_interInclusion hUV
  have h2 (k : ι) : IsIso ((f.homₚ k).app (TopPair.ofSubset V)) :=
    (f.isIso_homₚ_app_iff_of_isExcisive (TopPair.interInclusion U V) k).1 (h1 k)
  exact f.isIso_hom_fst_app_of_forall hprev (TopPair.ofSubset V) hfV h2 i

/-! ### Comparison on spheres -/

section Spheres

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι}
  {H K : HomologyPretheory.{u} C c}
  [H.IsExtraordinaryEilenbergSteenrod] [K.IsExtraordinaryEilenbergSteenrod]

private def uliftSubtypeHomeomorph {α : Type*} [TopologicalSpace α] (S : Set α) :
    ({x : ULift.{u} α | x.down ∈ S} : Set (ULift.{u} α)) ≃ₜ S where
  toFun x := ⟨x.val.down, x.property⟩
  invFun y := ⟨⟨y.val⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_uliftDown.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp continuous_subtypeVal).subtype_mk _

private theorem isIso_hom_app_euclideanSphere (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1}))) :
    ∀ (n : ℕ) (i : ι),
      IsIso ((f.hom i).app (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))))
  | 0, i =>
    have : IsEmpty (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)) :=
      ⟨fun ⟨⟨x, hx⟩⟩ ↦ by
        rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx⟩
    f.isIso_hom_app_of_isEmpty _ i
  | n + 1, i => by
    let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let X : TopCat.{u} := TopCat.of (ULift.{u} S)
    let p : S := ⟨EuclideanSpace.single 0 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let U : Set X := {x | x.down ∈ ({p}ᶜ : Set S)}
    let V : Set X := {x | x.down ∈ ({-p}ᶜ : Set S)}
    have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_uliftDown
    have hV : IsOpen V := isOpen_compl_singleton.preimage continuous_uliftDown
    have hUV : U ∪ V = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      by_cases hx : x.down = p
      · exact Or.inr (show x.down ≠ -p from hx ▸ ne_neg_of_mem_unit_sphere ℝ p)
      · exact Or.inl hx
    have hfPole (q : S) (k : ι) :
        IsIso ((f.hom k).app (TopCat.of ({x : ULift.{u} S | x.down ∈ ({q}ᶜ : Set S)} : Set X))) :=
      have := TauCeti.contractibleSpace_sphere_compl_singleton q
      have := (uliftSubtypeHomeomorph ({q}ᶜ : Set S)).contractibleSpace
      Hom.isIso_hom_app_of_contractibleSpace f k (hpt k)
    have hfUV (k : ι) : IsIso ((f.hom k).app (TopCat.of (U ∩ V : Set X))) := by
      have hdim : Module.finrank ℝ (ℝ ∙ (p : EuclideanSpace ℝ (Fin (n + 1))))ᗮ =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        have hadd := Submodule.finrank_add_finrank_orthogonal
          (ℝ ∙ (p : EuclideanSpace ℝ (Fin (n + 1))))
        have hspan := finrank_span_singleton (K := ℝ) (ne_zero_of_mem_unit_sphere p)
        simp only [finrank_euclideanSpace_fin] at hadd ⊢; omega
      let e := (uliftSubtypeHomeomorph ({p}ᶜ ∩ {-p}ᶜ : Set S)).toHomotopyEquiv.trans <|
        (TauCeti.equatorHomotopyEquiv p).trans <|
          ((TauCeti.sphereHomeomorphOfFinrankEq hdim).trans
            (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm).toHomotopyEquiv
      exact (f.isIso_hom_app_iff_of_homotopyEquiv e k).2
        (isIso_hom_app_euclideanSphere hprev f hpt n k)
    exact f.isIso_hom_app_of_interior_union_eq_univ hprev
      (by rw [hU.interior_eq, hV.interior_eq]; exact hUV) (hfPole p) (hfPole (-p)) hfUV i

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point in every
degree is an isomorphism on every finite-dimensional real normed sphere. -/
theorem Hom.isIso_hom_app_sphere (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (i : ι) :
    IsIso ((f.hom i).app (TopCat.of (sphere (0 : E) 1))) := by
  have hdim : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
    simp
  let e : ContinuousMap.HomotopyEquiv
      (TopCat.of (sphere (0 : E) 1))
      (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1))) :=
    ((TauCeti.sphereHomeomorphOfFinrankEq hdim).trans
      (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm).toHomotopyEquiv
  exact (f.isIso_hom_app_iff_of_homotopyEquiv e i).2
    (isIso_hom_app_euclideanSphere hprev f hpt (Module.finrank ℝ E) i)

end Spheres

/-! ### Comparison on CW skeleta and finite-dimensional CW complexes -/

section CWHelpers

/-- Embedding of `Sⁿ⁻¹` into the open annulus `{y : Fin n → ℝ | 2⁻¹ < ‖y‖ < 1}` at radius `3/4`. -/
private noncomputable def sphereToOpenAnnulus (n : ℕ) :
    C(sphere (0 : Fin n → ℝ) 1,
      {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}) :=
  ⟨fun y ↦ ⟨⟨(3 / 4 : ℝ) • (y : Fin n → ℝ), by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 y.property]
      norm_num⟩, by
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 y.property]
      norm_num⟩,
    by fun_prop⟩

/-- Radial projection of the open annulus `{y : Fin n → ℝ | 2⁻¹ < ‖y‖ < 1}` onto `Sⁿ⁻¹`. -/
private noncomputable def openAnnulusToSphere (n : ℕ) :
    C({y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖},
      sphere (0 : Fin n → ℝ) 1) :=
  ⟨fun y ↦ ⟨‖(y.val : Fin n → ℝ)‖⁻¹ • (y.val : Fin n → ℝ), by
      have hpos : 0 < ‖(y.val : Fin n → ℝ)‖ := by linarith [y.property]
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']⟩,
    Continuous.subtype_mk (Continuous.smul
      ((continuous_norm.comp (continuous_subtypeVal.comp continuous_subtypeVal)).inv₀
        fun y ↦ ne_of_gt (by dsimp only [Function.comp_apply]; linarith [y.property]))
      (continuous_subtypeVal.comp continuous_subtypeVal)) _⟩

/-- Straight-line radial homotopy from the radius-`3/4` retraction to the identity on the open
annulus `{y : Fin n → ℝ | 2⁻¹ < ‖y‖ < 1}`. -/
private noncomputable def openAnnulusRetractHomotopy (n : ℕ) :
    ContinuousMap.Homotopy ((sphereToOpenAnnulus n).comp (openAnnulusToSphere n))
      (ContinuousMap.id {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}) where
  toFun := fun ⟨t, y⟩ ↦
    let c : ℝ := (1 - (t : ℝ)) * (3 / 4) / ‖(y.val : Fin n → ℝ)‖ + (t : ℝ)
    have hpos : 0 < ‖(y.val : Fin n → ℝ)‖ := by linarith [y.property]
    have hc : 0 < c := by
      have h1 : 0 ≤ (1 - (t : ℝ)) * (3 / 4) / ‖(y.val : Fin n → ℝ)‖ :=
        div_nonneg (mul_nonneg (sub_nonneg.2 t.property.2) (by norm_num)) hpos.le
      by_cases ht : (t : ℝ) = 0
      · simp only [c, ht, sub_zero, one_mul, add_zero]; exact div_pos (by norm_num) hpos
      · linarith [lt_of_le_of_ne t.property.1 (Ne.symm ht)]
    have hnorm : ‖c • (y.val : Fin n → ℝ)‖ =
        (1 - (t : ℝ)) * (3 / 4) + (t : ℝ) * ‖(y.val : Fin n → ℝ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, add_mul, div_mul_cancel₀ _ hpos.ne']
    ⟨⟨c • (y.val : Fin n → ℝ), by
        rw [mem_ball_zero_iff, hnorm]
        nlinarith [mem_ball_zero_iff.1 y.val.property, t.property.1, t.property.2]⟩, by
      rw [hnorm]
      have h34 : (2 : ℝ)⁻¹ < 3 / 4 := by norm_num
      by_cases ht : (t : ℝ) = 0
      · simp [ht, h34]
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
        have h1 : (1 - (t : ℝ)) * (2 : ℝ)⁻¹ ≤ (1 - (t : ℝ)) * (3 / 4) :=
          mul_le_mul_of_nonneg_left h34.le (sub_nonneg.2 t.property.2)
        have h2 : (t : ℝ) * (2 : ℝ)⁻¹ < (t : ℝ) * ‖(y.val : Fin n → ℝ)‖ :=
          mul_lt_mul_of_pos_left y.property htpos
        linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact Continuous.smul
      ((((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
        continuous_const).div
          (continuous_norm.comp
            (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)))
          (fun p ↦ ne_of_gt (by dsimp only [Function.comp_apply]; linarith [p.2.property]))).add
        (continuous_subtypeVal.comp continuous_fst))
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))
  map_zero_left := fun y ↦ Subtype.ext (Subtype.ext (by
    simp [sphereToOpenAnnulus, openAnnulusToSphere, smul_smul, div_eq_mul_inv]))
  map_one_left := fun y ↦ Subtype.ext (Subtype.ext (by simp))

/-- The unit sphere `Sⁿ⁻¹` is a strong deformation retract of the open annulus
`{y : Fin n → ℝ | 2⁻¹ < ‖y‖ < 1}`. -/
private noncomputable def openAnnulusHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (sphere (0 : Fin n → ℝ) 1)
      {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖} where
  toFun := sphereToOpenAnnulus n
  invFun := openAnnulusToSphere n
  left_inv := by
    have heq : (openAnnulusToSphere n).comp (sphereToOpenAnnulus n) =
        ContinuousMap.id (sphere (0 : Fin n → ℝ) 1) := by
      ext y i
      simp [openAnnulusToSphere, sphereToOpenAnnulus, norm_smul,
        mem_sphere_zero_iff_norm.1 y.property]
      ring
    exact heq.symm ▸ ContinuousMap.Homotopic.refl _
  right_inv := ⟨openAnnulusRetractHomotopy n⟩

/-- The `n`-skeleton `Xⁿ⁻¹` is a strong deformation retract of its open neighbourhood
`TauCeti.skeletonOpenNeighborhood S n` inside `Xⁿ`. -/
private noncomputable def skeletonOpenNeighborhoodHomotopyEquiv
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] (n : ℕ) :
    ContinuousMap.HomotopyEquiv (TauCeti.skeletonObj S n)
      (Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n :
        Set (TauCeti.skeletonObj S (n + 1))) where
  toFun :=
    ⟨fun x ↦ ⟨⟨x.val, Topology.RelCWComplex.skeletonLT_mono (mod_cast n.le_succ) x.property⟩,
      TauCeti.skeletonLT_subset_skeletonOpenNeighborhood n x.property⟩, by fun_prop⟩
  invFun :=
    ⟨fun y ↦ ⟨TauCeti.skeletonNeighborhoodEndpoint S n y.val,
      TauCeti.skeletonNeighborhoodEndpoint_mem y.val
        (TauCeti.skeletonOpenNeighborhood_subset_skeletonNeighborhood S n y.property)⟩,
      by fun_prop⟩
  left_inv := by
    let g : C((Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n :
        Set (TauCeti.skeletonObj S (n + 1))), TauCeti.skeletonObj S n) :=
      ⟨fun y ↦ ⟨TauCeti.skeletonNeighborhoodEndpoint S n y.val,
        TauCeti.skeletonNeighborhoodEndpoint_mem y.val
          (TauCeti.skeletonOpenNeighborhood_subset_skeletonNeighborhood S n y.property)⟩,
        by fun_prop⟩
    let h : C(TauCeti.skeletonObj S n,
        (Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n :
          Set (TauCeti.skeletonObj S (n + 1)))) :=
      ⟨fun x ↦ ⟨⟨x.val, Topology.RelCWComplex.skeletonLT_mono (mod_cast n.le_succ) x.property⟩,
        TauCeti.skeletonLT_subset_skeletonOpenNeighborhood n x.property⟩, by fun_prop⟩
    have heq : g.comp h = ContinuousMap.id _ := by
      ext x
      have hx := TauCeti.skeletonNeighborhoodEndpoint_apply_of_mem
        ⟨x.val, Topology.RelCWComplex.skeletonLT_mono (mod_cast n.le_succ) x.property⟩ x.property
      exact congrArg (Subtype.val : (Topology.RelCWComplex.skeletonLT S ((n + 1 : ℕ) : ℕ∞) :
        Set X) → X) hx
    exact heq.symm ▸ ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun ⟨t, y⟩ ↦
      ⟨TauCeti.skeletonNeighborhoodHomotopy S n (unitInterval.symm t, y.val),
        TauCeti.skeletonNeighborhoodHomotopy_mem_skeletonOpenNeighborhood _ _ y.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun y ↦ Subtype.ext (by
      simp [ContinuousMap.Homotopy.apply_one])
    map_one_left := fun y ↦ Subtype.ext (by
      simp [ContinuousMap.Homotopy.apply_zero]) }⟩

/-- The complement of the `(n - 1)`-skeleton in the `n`-skeleton is homeomorphic to the disjoint
union of the open unit balls, one for each `n`-cell (each lifted to `Type u`). -/
private noncomputable def openCellsHomeomorph
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] (n : ℕ) :
    ((Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) ≃ₜ
    Σ _ : Topology.RelCWComplex.cell S n, ULift.{u} (ball (0 : Fin n → ℝ) 1) :=
  ({ toFun y := ⟨y.val.val, y.val.property, y.property⟩
     invFun z := ⟨⟨z.val, z.property.1⟩, z.property.2⟩
     left_inv _ := rfl
     right_inv _ := rfl
     continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
     continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ } :
      _ ≃ₜ ((Topology.RelCWComplex.skeletonLT S ((n + 1 : ℕ) : ℕ∞) : Set X) \
        Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X)).trans <|
    (Homeomorph.setCongr (TauCeti.skeletonLT_succ_diff_skeletonLT (C := S) n)).trans <|
      (TauCeti.iUnionOpenCellHomeomorph (C := S) n).symm.trans <|
        Homeomorph.sigmaCongrRight fun _ ↦ (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm

/-- Distributing an open subset across a disjoint union of `ULift`-ed copies of a space. -/
private def sigmaULiftSubtypeHomeomorph {κ : Type u} {α : Type*} [TopologicalSpace α]
    {P : Set α} (hP : IsOpen P) :
    ({p : Σ _ : κ, ULift.{u} α | p.2.down ∈ P} : Set (Σ _ : κ, ULift.{u} α)) ≃ₜ
    Σ _ : κ, ULift.{u} P where
  toFun p := ⟨p.val.1, ⟨⟨p.val.2.down, p.property⟩⟩⟩
  invFun q := ⟨⟨q.1, ⟨q.2.down.val⟩⟩, q.2.down.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    let inv : (Σ _ : κ, ULift.{u} P) → Σ _ : κ, ULift.{u} α := fun q ↦ ⟨q.1, ⟨q.2.down.val⟩⟩
    have hopen : IsOpen (inv '' W) := isOpen_sigma_iff.2 fun j ↦ by
      have hj : IsOpen (Sigma.mk j ⁻¹' W) := isOpen_sigma_iff.1 hW j
      have hsub : IsOpen (Subtype.val '' (ULift.up ⁻¹'
          (Sigma.mk (β := fun _ : κ ↦ ULift.{u} P) j ⁻¹' W))) :=
        hP.isOpenEmbedding_subtypeVal.isOpenMap _ (hj.preimage continuous_uliftUp)
      have heq : Sigma.mk j ⁻¹' (inv '' W) =
          ULift.down ⁻¹' (Subtype.val '' (ULift.up ⁻¹'
            (Sigma.mk (β := fun _ : κ ↦ ULift.{u} P) j ⁻¹' W))) := by
        ext ⟨y⟩
        simp [inv]
      exact heq ▸ hsub.preimage continuous_uliftDown
    have hpre : (Subtype.val ⁻¹' (inv '' W)) =
        (fun p : ({p : Σ _ : κ, ULift.{u} α | p.2.down ∈ P} : Set _) ↦
          (⟨p.val.1, ⟨⟨p.val.2.down, p.property⟩⟩⟩ : Σ _ : κ, ULift.{u} P)) ⁻¹' W := by
      ext ⟨⟨j, ⟨y⟩⟩, hy⟩
      simp only [Set.mem_preimage, Set.mem_image, inv]
      constructor
      · rintro ⟨⟨j', ⟨⟨y', hy'⟩⟩⟩, hW, heq⟩
        cases heq
        exact hW
      · intro hW
        exact ⟨⟨j, ⟨⟨y, hy⟩⟩⟩, hW, rfl⟩
    exact hpre ▸ hopen.preimage continuous_subtypeVal
  continuous_invFun :=
    (continuous_sigma fun j ↦
      (continuous_sigmaMk (i := j)).comp
        (continuous_uliftUp.comp (continuous_subtypeVal.comp continuous_uliftDown))
    ).subtype_mk _

/-- The intersection of the open skeletal neighbourhood with the open `n`-cells is homeomorphic
to the disjoint union of the open annuli `2⁻¹ < ‖y‖ < 1`, one for each `n`-cell. -/
private noncomputable def openCellsAnnulusHomeomorph
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] (n : ℕ) :
    ((Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n ∩
        (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) : Type u) ≃ₜ
    Σ _ : Topology.RelCWComplex.cell S n,
      ULift.{u} {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖} := by
  let eV := openCellsHomeomorph S n
  let A : Set (ball (0 : Fin n → ℝ) 1) := {y | (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_norm.comp continuous_subtypeVal)
  let P : Set (Σ _ : Topology.RelCWComplex.cell S n, ULift.{u} (ball (0 : Fin n → ℝ) 1)) :=
    {p | p.2.down ∈ A}
  have heV_symm_val (p : Σ _ : Topology.RelCWComplex.cell S n,
      ULift.{u} (ball (0 : Fin n → ℝ) 1)) :
      ((eV.symm p).val : X) = Topology.RelCWComplex.map (C := S) n p.1 p.2.down := by
    simp only [eV, openCellsHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
      Homeomorph.sigmaCongrRight_symm, Homeomorph.sigmaCongrRight_apply, Homeomorph.setCongr,
      Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]
    exact TauCeti.iUnionOpenCellHomeomorph_apply (C := S) n ⟨p.1, p.2.down⟩
  have hmem (x : ((Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n ∩
      (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) : Type u)) : eV ⟨x.val, x.property.2⟩ ∈ P := by
    have hxU : (x.val : X) ∈ TauCeti.skeletonOpenNeighborhood S n := x.property.1
    have hmap : Topology.RelCWComplex.map (C := S) n (eV ⟨x.val, x.property.2⟩).1
        (eV ⟨x.val, x.property.2⟩).2.down = x.val := by
      rw [← heV_symm_val, eV.symm_apply_apply]
    rw [← hmap, TauCeti.map_mem_skeletonOpenNeighborhood_iff (C := S) _
      (mem_ball_zero_iff.1 (eV ⟨x.val, x.property.2⟩).2.down.property).le] at hxU
    exact hxU
  have hinv (p : P) : (eV.symm p.val).val ∈
      Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n := by
    rw [Set.mem_preimage, heV_symm_val, TauCeti.map_mem_skeletonOpenNeighborhood_iff (C := S)
      p.val.1 (mem_ball_zero_iff.1 p.val.2.down.property).le]
    exact p.property
  let e1 : ((Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n ∩
      (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ :
      Set (TauCeti.skeletonObj S (n + 1))) : Type u) ≃ₜ P :=
    { toFun x := ⟨eV ⟨x.val, x.property.2⟩, hmem x⟩
      invFun p := ⟨(eV.symm p.val).val, hinv p, (eV.symm p.val).property⟩
      left_inv x := Subtype.ext (by simp [eV])
      right_inv p := Subtype.ext (by simp [eV])
      continuous_toFun :=
        (eV.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.comp (eV.symm.continuous.comp continuous_subtypeVal)).subtype_mk _ }
  exact e1.trans (sigmaULiftSubtypeHomeomorph hA)

end CWHelpers

section CWComparison

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ComplexShape ι}
  {H K : HomologyPretheory.{u} C c}
  [H.IsExtraordinaryEilenbergSteenrod] [K.IsExtraordinaryEilenbergSteenrod]

private theorem isIso_hom_app_uliftOpenAnnulus (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1}))) (n : ℕ) (i : ι) :
    IsIso ((f.hom i).app (TopCat.of
      (ULift.{u} {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}))) := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  let eA : ContinuousMap.HomotopyEquiv
      (TopCat.of (ULift.{u} {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}))
      (TopCat.of (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
    (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).toHomotopyEquiv.trans <|
      (openAnnulusHomotopyEquiv n).symm.trans <|
        ((TauCeti.sphereHomeomorphOfFinrankEq hdim).trans
          (Homeomorph.ulift : ULift.{u} _ ≃ₜ _).symm).toHomotopyEquiv
  exact (f.isIso_hom_app_iff_of_homotopyEquiv eA i).2
    (isIso_hom_app_euclideanSphere hprev f hpt n i)

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point and on the
base `D` of a Hausdorff relative CW complex `S` in every degree is an isomorphism on every skeleton
`TauCeti.skeletonObj S n` in every degree. -/
theorem Hom.isIso_hom_app_skeletonObj (hprev : ∀ i, ∃ j, c.Rel j i) (f : H ⟶ K)
    (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D]
    (hD : ∀ i, IsIso ((f.hom i).app (TopCat.of D))) :
    ∀ (n : ℕ) (i : ι), IsIso ((f.hom i).app (TauCeti.skeletonObj S n))
  | 0, i => by
    have h0 : (Topology.RelCWComplex.skeletonLT S (0 : ℕ∞) : Set X) = D :=
      Topology.RelCWComplex.skeletonLT_zero_eq_base
    exact (f.isIso_hom_app_iff_of_homotopyEquiv
      (Homeomorph.setCongr (by simpa using h0)).toHomotopyEquiv i).2 (hD i)
  | n + 1, i => by
    let Y : TopCat.{u} := TauCeti.skeletonObj S (n + 1)
    let U : Set Y := Subtype.val ⁻¹' TauCeti.skeletonOpenNeighborhood S n
    let V : Set Y := (Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X))ᶜ
    have hU : IsOpen U := TauCeti.isOpen_preimage_val_skeletonOpenNeighborhood S n
    have hV : IsOpen V :=
      ((Topology.RelCWComplex.skeletonLT S (n : ℕ∞)).closed.preimage
        continuous_subtypeVal).isOpen_compl
    have hUV : U ∪ V = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_compl_iff, Set.mem_preimage]
      by_cases hy : (y : X) ∈ (Topology.RelCWComplex.skeletonLT S (n : ℕ∞) : Set X)
      · exact Or.inl (TauCeti.skeletonLT_subset_skeletonOpenNeighborhood n hy)
      · exact Or.inr hy
    have hfU (k : ι) : IsIso ((f.hom k).app (TopCat.of U)) :=
      (f.isIso_hom_app_iff_of_homotopyEquiv
        (skeletonOpenNeighborhoodHomotopyEquiv S n).symm k).2
        (isIso_hom_app_skeletonObj hprev f hpt S hD n k)
    have hfV (k : ι) : IsIso ((f.hom k).app (TopCat.of V)) := by
      refine (f.isIso_hom_app_iff_of_homotopyEquiv
        (openCellsHomeomorph S n).toHomotopyEquiv k).2
        (f.isIso_hom_app_sigma (fun _ : Topology.RelCWComplex.cell S n ↦
          TopCat.of (ULift.{u} (ball (0 : Fin n → ℝ) 1))) k fun _ ↦ ?_)
      have := (convex_ball (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      have := (Homeomorph.ulift : ULift.{u} (ball (0 : Fin n → ℝ) 1) ≃ₜ _).contractibleSpace
      exact Hom.isIso_hom_app_of_contractibleSpace f k (hpt k)
    let A := {y : ball (0 : Fin n → ℝ) 1 // (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}
    have hfUV (k : ι) : IsIso ((f.hom k).app (TopCat.of (U ∩ V : Set Y))) :=
      (f.isIso_hom_app_iff_of_homotopyEquiv
        (openCellsAnnulusHomeomorph S n).toHomotopyEquiv k).2
        (f.isIso_hom_app_sigma (fun _ : Topology.RelCWComplex.cell S n ↦ TopCat.of (ULift.{u} A))
          k fun _ ↦ isIso_hom_app_uliftOpenAnnulus hprev f hpt n k)
    exact f.isIso_hom_app_of_interior_union_eq_univ hprev
      (by rw [hU.interior_eq, hV.interior_eq]; exact hUV) hfU hfV hfUV i

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point and on the
base `D` in every degree is an isomorphism on every finite-dimensional Hausdorff relative CW
complex over `D`. -/
theorem Hom.isIso_hom_app_of_relCWComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (S : Set X)
    [Topology.RelCWComplex S D] [Topology.RelCWComplex.FiniteDimensional S]
    (hD : ∀ i, IsIso ((f.hom i).app (TopCat.of D))) (i : ι) :
    IsIso ((f.hom i).app (TopCat.of S)) := by
  obtain ⟨N, hN⟩ := TauCeti.exists_skeletonLT_eq_complex S
  exact (f.isIso_hom_app_iff_of_homotopyEquiv
    (Homeomorph.setCongr (hN N le_rfl).symm).toHomotopyEquiv i).2
    (f.isIso_hom_app_skeletonObj hprev hpt S hD N i)

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point in every
degree is an isomorphism on every finite-dimensional Hausdorff CW complex. -/
theorem Hom.isIso_hom_app_of_cwComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    (X : TopCat.{u}) [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.FiniteDimensional (Set.univ : Set X)] (i : ι) :
    IsIso ((f.hom i).app X) := by
  have hD (k : ι) : IsIso ((f.hom k).app (TopCat.of (∅ : Set X))) :=
    f.isIso_hom_app_of_isEmpty _ k
  exact (f.isIso_hom_app_iff_of_homotopyEquiv (Homeomorph.Set.univ X).symm.toHomotopyEquiv i).2
    (f.isIso_hom_app_of_relCWComplex_finiteDimensional hprev hpt (Set.univ : Set X) hD i)

/-- A morphism of extraordinary homology pretheories that is an isomorphism on a point in every
degree is an isomorphism on every CW pair `(X, A)` whose ambient CW complex `X` is Hausdorff and
finite-dimensional. -/
theorem Hom.isIso_homₚ_app_of_cwComplex_finiteDimensional (hprev : ∀ i, ∃ j, c.Rel j i)
    (f : H ⟶ K) (hpt : ∀ i, IsIso ((f.hom i).app (TopCat.of PUnit.{u + 1})))
    (X : TopCat.{u}) [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.FiniteDimensional (Set.univ : Set X)]
    (A : Topology.CWComplex.Subcomplex (Set.univ : Set X)) (i : ι) :
    IsIso ((f.homₚ i).app (TopPair.ofSubset (A : Set X))) := by
  have hX (k : ι) : IsIso ((f.hom k).app X) :=
    f.isIso_hom_app_of_cwComplex_finiteDimensional hprev hpt X k
  have hD (k : ι) : IsIso ((f.hom k).app (TopCat.of (∅ : Set X))) :=
    f.isIso_hom_app_of_isEmpty _ k
  have hA (k : ι) : IsIso ((f.hom k).app (TopCat.of (A : Set X))) :=
    f.isIso_hom_app_of_relCWComplex_finiteDimensional hprev hpt (A : Set X) hD k
  exact f.isIso_homₚ_app_of_forall (TopPair.ofSubset (A : Set X)) hX hA i

end CWComparison

end TopPair.HomologyPretheory
